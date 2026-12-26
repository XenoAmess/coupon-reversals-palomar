module
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.ContinuousMap.Weierstrass
@[expose] public section
namespace Coupon.LogSwitch
open Real Finset
noncomputable section
def F (u v : ℝ) (G : List ℕ) : ℝ :=
  (G.map fun l => u^l + v^l).prod
def A (j : ℕ) : List ℕ := [2*j, 2*j, 2*(2*(j+1))]
def B (j : ℕ) : List ℕ := [2*(2*j), 2*(j+1), 2*(j+1)]
def f (w : ℝ) : ℝ := 2 * log (1+w) - log (1+w^2)
variable {u v x : ℝ}
def Legal (h : ℕ) (G : List ℕ) : Prop := ∀ j ∈ G, 2*h ≤ j ∧ j % 2 = 0
def copies (G : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => copies G n ++ G
variable {σ : Type} [Fintype σ] [Nonempty σ] (a : σ → ℕ → ℤ)
def low (i : ℕ) : ℤ :=
  (univ.image fun s => a s i).min' (univ_nonempty.image _)
def high (i : ℕ) : ℤ :=
  (univ.image fun s => a s i).max' (univ_nonempty.image _)
def width (i : ℕ) := (high a i - low a i).toNat
def nA (s : σ) (i : ℕ) := (a s i - low a i).toNat
def nB (s : σ) (i : ℕ) := (high a i - a s i).toNat
def slots (K : ℕ) (s : σ) (i : ℕ) : List ℕ :=
  copies (A (K+i)) (nA a s i) ++ copies (B (K+i)) (nB a s i)
def graph (K : ℕ) (s : σ) : ℕ → List ℕ
  | 0 => []
  | m+1 => graph K s m ++ slots a K s m
def poly (s : σ) (m : ℕ) (x : ℝ) := ∑ i ∈ range m, (a s i : ℝ) * x^i
def distance (s l : σ) (m : ℕ) := ∑ i ∈ range m, |(a s i : ℝ) - a l i|
def U (y : ℝ) := (y + √(y^2 + 4*y))/2
def V (y : ℝ) := (y - √(y^2 + 4*y))/2
def X (y : ℝ) := (V y / U y)^2
def transfer (y : ℝ) : ℕ → Bool → Bool → ℝ
  | 0, b, c => if b = c then 1 else 0
  | n+1, b, c => y * transfer y n false c + (if b then 0 else 1) * transfer y n true c
def trace (y : ℝ) (n : ℕ) := transfer y n false false + transfer y n true true
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)
def valid (b c : Bool) : List Bool → Bool
  | [] => !(b && c)
  | d::w => !(b && d) && valid d c w
def cyclic : List Bool → Bool
  | [] => true
  | b :: w => valid b b w
def weight (y : ℝ) (b c : Bool) (w : List Bool) : ℝ :=
  if valid b c w then y^(w.count false) else 0
def interval (y : ℝ) (n : ℕ) (b c : Bool) : ℝ :=
  ((words n).map (weight y b c)).sum
def cycle (y : ℝ) : ℕ → ℝ
  | 0 => 2
  | n+1 => y * interval y n false false + interval y n true true
def cyclicWeight (y : ℝ) (w : List Bool) : ℝ :=
  if cyclic w then y^(w.count false) else 0
def coverProduct (y : ℝ) (G : List ℕ) : ℝ := (G.map (cycle y)).prod
def coeff (z : σ → List ℤ) (s : σ) (i : ℕ) := (z s)[i]?.getD 0
def columns (z : σ → List ℤ) := univ.sup fun s => (z s).length
def evalList (w : List ℤ) (x : ℝ) :=
  ∑ i ∈ range w.length, ((w[i]?.getD 0 : ℤ) : ℝ) * x^i
end
end Coupon.LogSwitch
namespace Coupon.SaddleReal
open Set Real
structure Data where
  m : ℕ
  r : ℕ
  a : ℕ → ℝ
  mpos : 0 < m
  a0 : 0 < a 0
  an : ∀ i ≤ r, 0 ≤ a i
noncomputable def mom (P : Data) (j : ℕ) (y : ℝ) :=
  ∑ i ∈ Finset.range (P.r+1), (i:ℝ)^j * P.a i * y^i
noncomputable def degreeMean (P : Data) (y : ℝ) :=
  (P.m:ℝ) + mom P 1 y / mom P 0 y
noncomputable def packet (t : ℝ) := t * exp t / (exp t - 1)
noncomputable def mean (P : Data) (t : ℝ) :=
  packet t * degreeMean P (exp t - 1)
noncomputable def Q (P : Data) (y : ℝ) := y^P.m * mom P 0 y
noncomputable def psi (P : Data) (z : ℝ) := log (Q P (exp (exp z) - 1))
variable (P : Data) {y t : ℝ}
end Coupon.SaddleReal
namespace Coupon.VarianceLower
open Real Coupon.SaddleReal
variable {t t₀ : ℝ}
noncomputable def factor (t : ℝ) := 1 - (1 + t) * exp (-t)
variable (P : Data)
end Coupon.VarianceLower
namespace Coupon.SaddleFamily
open Polynomial Real
noncomputable section
def pair : ℕ → Polynomial ℕ × Polynomial ℕ
  | 0 => (2,1)
  | j+1 => let e := X * (pair j).2 + (pair j).1
           (e,e+(pair j).2)
def ev (p : Polynomial ℕ) (y : ℝ) := p.eval₂ (Nat.castRingHom ℝ) y
def factors (g : List ℕ) := (g.map fun j => (pair (j/2)).1).prod
def even (g : List ℕ) := ∀ j ∈ g, j % 2 = 0 ∧ 2 ≤ j
def field (l : ℕ) (g : List ℕ) (z : ℝ) :=
  let y := exp (exp z)-1
  log (y^l * LogSwitch.coverProduct y g)
def remTerm (t : ℝ) := t+2*√(exp t-1)
end
end Coupon.SaddleFamily
namespace Coupon.WordSeries
open Finset Real
noncomputable section
def diff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, a => f a
  | k+1, f, a => diff k f (a+1) - diff k f a
def stirling : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _+1, 0 => 0
  | d+1, k+1 => (k+1) * stirling d (k+1) + stirling d k
def CountLaw (n r : ℕ) (m W : ℕ → ℕ) : Prop :=
  ∀ d, W d = ((List.range (r+1)).map
    (fun j => m j * (n-j).factorial * stirling d (n-j))).sum
def Q (n r : ℕ) (m : ℕ → ℕ) (y : ℝ) :=
  ∑ j ∈ range (r+1), (m j:ℝ) * y^(n-j)
def probability (n : ℕ) (W : ℕ → ℕ) (d : ℕ) := (W d:ℝ) / (n:ℝ)^d
variable {n r : ℕ} {m W : ℕ → ℕ}
def atom (p : ℝ) (A M : List ℕ) : ℝ :=
  (A.map fun i => if i ∈ M then 1-p else p).prod
def event (p : ℝ) (A : List ℕ) (L : List (List ℕ)) :=
  (L.map fun M => atom p A M).sum
def hist (L : List (List ℕ)) (j : ℕ) :=
  (L.filter fun M => decide (M.length = j)).length
end
end Coupon.WordSeries
namespace Coupon.MixtureMoments
open Finset Real SaddleReal Filter Set MeasureTheory
open scoped Topology NNReal
noncomputable section
def poisson (t : ℝ) (d : ℕ) : ℝ := exp (-t) * (t^d / d.factorial)
def positivePoisson (t : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 0 else (t^d / d.factorial) / (exp t - 1)
variable {t : ℝ}
def convolution (t : ℝ) : ℕ → ℕ → ℝ
  | 0, d => if d = 0 then 1 else 0
  | k+1, d => ∑ j ∈ range (d+1), convolution t k j * positivePoisson t (d-j)
variable (P : Data)
def B (t : ℝ) := Q P (exp t - 1)
def weight (t : ℝ) (i : ℕ) := P.a i * (exp t - 1)^(P.m+i) / B P t
def mass (t : ℝ) (d : ℕ) :=
  ∑ i ∈ range (P.r+1), weight P t i * convolution t (P.m+i) d
def coefficient (d : ℕ) : ℝ :=
  ∑ i ∈ range (P.r+1), P.a i * (((P.m+i).factorial : ℝ) *
    (WordSeries.stirling d (P.m+i) : ℝ) / d.factorial)
def G (t x : ℝ) := exp (psi P (log t+x) - psi P (log t))
def familyB (l : ℕ) (g : List ℕ) (x : ℝ) :=
  (exp x - 1)^l * LogSwitch.coverProduct (exp x - 1) g
def joint (t : ℝ) {k : ℕ} (v : Fin k → ℕ) :=
  ∏ i, positivePoisson t (v i)
def total {k : ℕ} (v : Fin k → ℕ) : ℕ := ∑ i, v i
def totalMass (t : ℝ) (k d : ℕ) :=
  ∑' v : ((@total k) ⁻¹' {d}), joint t v.val
def packetVariance (t : ℝ) := packet t * (1+t) - (packet t)^2
def degreeVariance (P : Data) (y : ℝ) :=
  mom P 2 y / mom P 0 y - (mom P 1 y / mom P 0 y)^2
end
end Coupon.MixtureMoments
namespace Coupon.PoissonTransfer
open Real Filter MixtureMoments
noncomputable section
variable {μ r a : ℝ} {p : ℕ → ℝ} {d : ℕ}
end
end Coupon.PoissonTransfer
namespace Coupon.PoissonCut
open Real Filter Finset MixtureMoments
noncomputable section
def window (d : ℕ) :=
  (range (3*d+1)).filter (fun k : ℕ => |(k:ℝ)-d| ≤ 2*√(d:ℝ))
end
end Coupon.PoissonCut
namespace Coupon.TailWindow
open Real Filter Finset
open scoped Topology
noncomputable section
def start (n : ℕ) (B : ℝ) := ⌈n*(log n+B)/2⌉₊
def cut (n : ℕ) := ⌈5*log n⌉₊
def rate (n N : ℕ) (B : ℝ) := ((start n B - 2*cut n - N : ℕ):ℝ)/N
end
end Coupon.TailWindow
namespace Coupon.ExactInterpolation
open Real Complex
noncomputable section
def coeff (P : ℂ → ℂ) (d : ℕ) : ℂ :=
  iteratedDeriv d P 0 / (d.factorial : ℂ)
def IB (B P : ℂ → ℂ) (n : ℕ) (α t : ℝ) : ℂ :=
  1 / (2 * (π : ℂ)) * ∫ θ : ℝ in -π..π,
    P ((t : ℂ) * Complex.exp ((θ : ℂ) * I)) / B t *
      Complex.exp (-(((n : ℝ) * α : ℝ) : ℂ) * ((θ : ℂ) * I))
def kernel (P : ℂ → ℂ) (d : ℕ) (t θ : ℝ) : ℂ :=
  deriv (circleMap 0 t) θ * (1 / (circleMap 0 t θ)^(d+1) * P (circleMap 0 t θ))
def psi (B : ℂ → ℂ) (z : ℝ) : ℝ := Real.log (B (Real.exp z)).re
def LB (B : ℂ → ℂ) (n : ℕ) (α z : ℝ) : ℝ :=
  psi B z - (n : ℝ) * α * z + Real.log (IB B B n α (Real.exp z)).re
end
end Coupon.ExactInterpolation
namespace Coupon.SeriesCoefficient
open ExactInterpolation
noncomputable section
variable {P Q : ℂ → ℂ} {W p q : ℕ → ℝ} {f : ℝ → ℝ} {n : ℕ}
structure Represents (P : ℂ → ℂ) (n : ℕ) (p : ℕ → ℝ) : Prop where
  entire : Differentiable ℂ P
  series : ∀ t : ℝ, HasSum (fun d : ℕ => (n:ℝ)^d * p d * t^d / d.factorial) (P t).re
  real : ∀ t : ℝ, (P t).im = 0
def scale (n d : ℕ) : ℝ := (n:ℝ)^d / d.factorial
end
end Coupon.SeriesCoefficient
namespace Coupon.RankBernstein
open Filter Finset Polynomial
open scoped unitInterval Topology
noncomputable section
def rounded {n : ℕ} (q : Fin (n+1) → ℚ) : Polynomial ℚ :=
  ∑ k : Fin (n+1), Polynomial.C (q k) * bernsteinPolynomial ℚ n k
end
end Coupon.RankBernstein
namespace Coupon.RankInteger
open Finset Polynomial
noncomputable section
variable {σ : Type} [Fintype σ]
def den (p : Polynomial ℚ) : ℕ := ∏ j ∈ p.support, (p.coeff j).den
def common (P : σ → Polynomial ℚ) : ℕ := ∏ i, den (P i)
theorem positive (P : σ → Polynomial ℚ) : 0 < common P := by sorry
theorem divides (P : σ → Polynomial ℚ) (i : σ) (j : ℕ) (h : j ∈ (P i).support) :
    ((P i).coeff j).den ∣ common P := by sorry
def adjusted (N : ℕ) (a : ℚ) : ℤ := (↑(N / a.den):ℤ)*a.num
theorem cast_adjusted {N : ℕ} {a : ℚ} (h : a.den ∣ N) :
    (adjusted N a:ℝ) = (N:ℝ)*(a:ℝ) := by sorry
def scaled (N : ℕ) (p : Polynomial ℚ) : Polynomial ℤ :=
  ∑ j ∈ p.support, Polynomial.monomial j (adjusted N (p.coeff j))
theorem clear (P : σ → Polynomial ℚ) (i : σ) (x : ℝ) :
    eval₂ (Int.castRingHom ℝ) x (scaled (common P) (P i)) =
      (common P:ℝ) * eval₂ (Rat.castHom ℝ) x (P i) := by sorry
theorem gap (P : σ → Polynomial ℚ) (i j : σ) (x a b : ℝ)
    (h : b+1 ≤ a) (hi : |eval₂ (Rat.castHom ℝ) x (P i) - a| < 1/4)
    (hj : |eval₂ (Rat.castHom ℝ) x (P j) - b| < 1/4) :
    (common P:ℝ)/2 < eval₂ (Int.castRingHom ℝ) x (scaled (common P) (P i)) -
      eval₂ (Int.castRingHom ℝ) x (scaled (common P) (P j)) := by sorry
end
end Coupon.RankInteger
namespace Coupon.RankLinear
open Finset
noncomputable section
variable {ι : Type} [Fintype ι]
variable (a b : ι → ℝ)
def ramp (i j : ι) (x : ℝ) :=
  if b i < a j then (a j-x)/(a j-b i)
  else if b j < a i then (x-b j)/(a i-b j)
  else 1
def hat (i : ι) (x : ℝ) :=
  max 0 (univ.inf' (show (univ : Finset ι).Nonempty from ⟨i,mem_univ i⟩) (fun j => ramp a b i j x))
def score (z : ι → ℝ) (x : ℝ) := ∑ i, hat a b i x * z i
theorem continuous (z : ι → ℝ) : Continuous (score a b z) := by sorry
theorem one (i : ι) (hi : a i ≤ b i) (x : ℝ)
    (h : ∀ j, b i < a j → x ≤ b i) (h' : ∀ j, b j < a i → a i ≤ x) :
    hat a b i x = 1 := by sorry
theorem zero (i j : ι) (hi : a i ≤ b i) (hj : a j ≤ b j) (x : ℝ)
    (h : (b i < a j ∧ a j ≤ x) ∨ (b j < a i ∧ x ≤ b j)) :
    hat a b i x = 0 := by sorry
theorem fixed (z : ι → ℝ) (h : ∀ i, a i ≤ b i)
    (sep : ∀ i j, i ≠ j → b i < a j ∨ b j < a i) (i : ι) (x : ℝ)
    (l : ∀ j, b j < a i → a i ≤ x) (u : ∀ j, b i < a j → x ≤ b i) :
    score a b z x = z i := by sorry
theorem min_eq (i j : ι) (x t : ℝ) (ht : 0 ≤ t)
    (eq : ramp a b i j x = t) (le : ∀ m, t ≤ ramp a b i m x) :
    hat a b i x = t := by sorry
theorem gap (z : ι → ℝ) (h : ∀ i, a i ≤ b i)
    (i j : ι) (ij : b i < a j)
    (adj : ∀ m, m ≠ i → m ≠ j → b m < a i ∨ b j < a m)
    (x : ℝ) (l : b i ≤ x) (u : x ≤ a j) :
    score a b z x = (a j-x)/(a j-b i)*z i + (x-b i)/(a j-b i)*z j := by sorry
theorem extension (z : ι → ℝ) (h : ∀ i, a i ≤ b i)
    (sep : ∀ i j, i ≠ j → Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j))) :
    Continuous (score a b z) ∧
    (∀ i, ∀ x ∈ Set.Icc (a i) (b i), score a b z x = z i) ∧
    (∀ i, (∀ j, a i ≤ a j) → ∀ x ≤ a i, score a b z x = z i) ∧
    (∀ i, (∀ j, b j ≤ b i) → ∀ x ≥ b i, score a b z x = z i) ∧
    (∀ i j, b i < a j → (∀ m, m ≠ i → m ≠ j → b m < a i ∨ b j < a m) →
      ∀ x ∈ Set.Icc (b i) (a j),
      score a b z x = (a j-x)/(a j-b i)*z i + (x-b i)/(a j-b i)*z j) := by sorry
open scoped unitInterval
open Polynomial RankInteger
theorem scores {τ : Type} [Fintype τ] (z : τ → ι → ℝ)
    (h : ∀ i, a i ≤ b i)
    (sep : ∀ i j, i ≠ j → Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j))) :
    ∃ D : ℕ, 0 < D ∧ ∃ P : τ → Polynomial ℤ,
      ∀ i, ∀ x : I, (x:ℝ) ∈ Set.Icc (a i) (b i) → ∀ u v,
        z v i + 1 ≤ z u i →
        (D:ℝ)/2 < eval₂ (Int.castRingHom ℝ) (x:ℝ) (P u) -
          eval₂ (Int.castRingHom ℝ) (x:ℝ) (P v) := by sorry
end
end Coupon.RankLinear
namespace Coupon
def Sign (s : Bool) (x : Int) : Prop := if s then 0 < x else x < 0
def Alt (f : Nat → Int) : Nat → Bool → Nat → Prop
  | 0, _, _ => True
  | r+1, s, lo => ∃ i, lo ≤ i ∧ Sign s (f i) ∧ Alt f r (!s) (i+1)
def Local (f g : Nat → Int) :=
  ∀ i s, Sign s (g i) → ∃ j, j ≤ i ∧ i ≤ j+1 ∧ Sign s (f j)
def step (b : Nat → Int) (i : Nat) : Int :=
  (i : Int) * b i + ((i+1 : Nat) : Int) * b (i+1)
def row (b : Nat → Int) : Nat → Nat → Int
  | 0 => b
  | d+1 => step (row b d)
def output (b : Nat → Int) (i : Nat) : Int := row b i 0
def frontier (b : Nat → Int) (d i : Nat) : Int :=
  if i < d then output b i else row b d (i-d)
def dot (a b : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => dot a b n + a n * b n
def advance (a : Nat → Int) (j : Nat) : Int :=
  (j : Int) * (a j + a (j-1))
def onto : Nat → Nat → Int
  | 0 => fun k => if k = 0 then 1 else 0
  | d+1 => advance (onto d)
end Coupon
namespace Coupon.Example
def G : List Nat := [4,4,10,10,12,12,12,12,20,32,36]
def H : List Nat := [6,6,6,6,8,16,16,18,18,24,40]
def plus : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y) :: plus xs ys
def times (p : List Nat) : List Nat → List Nat
  | [] => []
  | x::xs => plus (p.map (· * x)) (0 :: times p xs)
def ring : Nat → List Nat
  | 0 => [2]
  | 1 => [1]
  | n+2 => plus (ring (n+1)) (0 :: ring n)
def matching : List Nat → List Nat
  | [] => [1]
  | n::ns => times (ring n) (matching ns)
def sign (a b : Nat) : Int := if a < b then -1 else if b < a then 1 else 0
def update (i : Nat) : List Nat → List Nat
  | [] => []
  | [_] => []
  | a::b::xs => (i*a+(i+1)*b) :: update (i+1) (b::xs)
def draws : Nat → List Nat → List Nat
  | 0, _ => []
  | _+1, [] => []
  | d+1, a::xs => a :: draws d (update 0 (a::xs))
def counts (g : List Nat) :=
  draws 98 ((List.replicate 82 0 ++ (matching g).reverse).take 98)
end Coupon.Example
namespace Coupon.Example
open Coupon
def base (g : List Nat) := List.replicate 82 0 ++ (matching g).reverse
def atIndex (xs : List Nat) (i : Nat) : Int :=
  (xs[i]?.getD 0 : Nat)
def coeffDiff (i : Nat) := atIndex (base G) i - atIndex (base H) i
def pattern (i : Nat) (x : Int) :=
  (x < 0 → (i = 83 ∨ (86 ≤ i ∧ i ≤ 92))) ∧
  (0 < x → (84 ≤ i ∧ i ≤ 85) ∨ (93 ≤ i ∧ i ≤ 160))
instance (i : Nat) (x : Int) : Decidable (pattern i x) := by unfold pattern; infer_instance
end Coupon.Example
namespace Coupon.CycleCount
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)
def valid (l r : Bool) : List Bool → Bool
  | [] => !(l && r)
  | b :: w => !(l && b) && valid b r w
def cyclic : List Bool → Bool
  | [] => true
  | b :: w => valid b b w
def count (l r : Bool) (n k : Nat) : Nat :=
  (words n).countP fun w => valid l r w && (w.count true == k)
def coeff (n k : Nat) : Nat :=
  (words n).countP fun w => cyclic w && (w.count true == k)
def matchings (n k : Nat) : List (List Bool) :=
  (words n).filter fun w => cyclic w && (w.count true == k)
def path (n k : Nat) := count false false n k
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n (k+1) + binom n k
def entry (p : List Nat) (i : Nat) := p[i]?.getD 0
end Coupon.CycleCount
namespace Coupon.Words
def words (A : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | d+1 => A.flatMap (fun x => (words A d).map (x :: ·))
def seen (w : List Nat) : Nat → Prop := fun x => x ∈ w
def total {α : Type} (L : List α) (f : α → Int) : Int := (L.map f).sum
noncomputable def flag (P : Prop) : Int := by
  classical
  exact if P then 1 else 0
noncomputable def count {α : Type} (L : List α) (p : α → Prop) : Nat := by
  classical
  exact (L.filter (fun x => decide (p x))).length
def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: A => subsets A ++ (subsets A).map (x :: ·)
def picked (A w : List Nat) := A.filter (fun x => decide (x ∈ w))
noncomputable def successes (A : List Nat) (ok : (Nat → Prop) → Prop) (d : Nat) : Nat :=
  count (words A d) (fun w => ok (seen w))
noncomputable def feasible (A : List Nat) (ok : (Nat → Prop) → Prop) (k : Nat) : Nat :=
  count (subsets A) (fun S => S.length = k ∧ ok (seen S))
def complement (A S : List Nat) := A.filter (fun x => decide (x ∉ S))
def covered {V : Type} (a b : V → Nat) (P : Nat → Prop) : Prop :=
  ∀ v, P (a v) ∨ P (b v)
def matching {V : Type} (a b : V → Nat) (M : List Nat) : Prop :=
  ∀ v, ¬(a v ∈ M ∧ b v ∈ M)
noncomputable def matchings {V : Type} (A : List Nat) (a b : V → Nat) (j : Nat) : Nat :=
  count (subsets A) (fun M => M.length = j ∧ matching a b M)
end Coupon.Words
namespace Coupon.Words
def mask (A S : List Nat) : List Bool := A.map fun x => decide (x ∈ S)
end Coupon.Words
namespace Coupon.Unions
open CycleCount
def ok : List Nat → List Bool → Prop
  | [], w => w = []
  | n :: g, w => n ≤ w.length ∧ cyclic (w.take n) = true ∧ ok g (w.drop n)
def block (P Q : List (List Bool)) :=
  P.flatMap (fun u => Q.map (u ++ ·))
def split (n : Nat) (R : Nat → List (List Bool)) (j : Nat) : Nat → List (List Bool)
  | 0 => block (matchings n 0) (R j)
  | k+1 => block (matchings n (k+1)) (R j) ++ split n R (j+1) k
def masks : List Nat → Nat → List (List Bool)
  | [], 0 => [[]]
  | [], _+1 => []
  | n::g, k => split n (masks g) 0 k
def admissible (g : List Nat) : Prop := ∀ n ∈ g, n % 2 = 0 ∧ 4 ≤ n
def supports (g : List Nat) : List Nat :=
  List.replicate (g.sum/2) 0 ++ (Example.matching g).reverse
def following : List Nat → Nat → Nat
  | [], i => i
  | n::g, i => if i < n then (i+1) % n else n + following g (i-n)
theorem following_lt (g : List Nat) (i : Nat) (hi : i < g.sum) : following g i < g.sum := by sorry
def left (g : List Nat) (v : Fin g.sum) : Nat := v.val
def right (g : List Nat) (v : Fin g.sum) : Nat := following g v.val
noncomputable def successes (g : List Nat) (d : Nat) : Nat :=
  Words.successes (List.range g.sum) (Words.covered (left g) (right g)) d
def incident (g : List Nat) (x : Nat) (v : Fin g.sum) : Prop :=
  left g v = x ∨ right g v = x
end Coupon.Unions
namespace Coupon.DrawExample
open Example Unions
def alphabet := List.range 164
noncomputable def diff (d : Nat) : Int := (successes G d : Int) - successes H d
def lower (b : Nat → Int) (m : Int) (i : Nat) : Int :=
  m * b i - (if i = 83 then 1 else 0)
end Coupon.DrawExample
namespace Coupon.GraphVariation
open Unions
noncomputable def m (g : List Nat) (j : Nat) : Nat :=
  Words.matchings (List.range g.sum) (left g) (right g) j
noncomputable def matchDiff (g h : List Nat) (j : Nat) : Int := (m g j : Int) - m h j
noncomputable def drawDiff (g h : List Nat) (d : Nat) : Int :=
  (successes g d : Int) - successes h d
def factorial : Nat → Nat
  | 0 => 1
  | i+1 => (i+1) * factorial i
def stirling : Nat → Nat → Nat
  | 0, i => if i = 0 then 1 else 0
  | _+1, 0 => 0
  | d+1, i+1 => (i+1) * stirling d (i+1) + stirling d i
def reversedDiff (g h : List Nat) (i : Nat) : Int :=
  ((supports g)[i]?.getD 0 : Int) - (supports h)[i]?.getD 0
def denominator (g : List Nat) (d : Nat) : Nat := (Words.words (List.range g.sum) d).length
noncomputable def cross (g h : List Nat) (d : Nat) : Int :=
  ((successes g d * denominator h d : Nat) : Int) -
  ((successes h d * denominator g d : Nat) : Int)
def atLeast (f : Nat → Int) (r : Nat) : Prop := r = 0 ∨ ∃ s, Alt f (r+1) s 0
def changeCount (f : Nat → Int) (r : Nat) : Prop :=
  atLeast f r ∧ ∀ q, atLeast f q → q ≤ r
end Coupon.GraphVariation
namespace Coupon.Deletion
variable {α : Type}
def block (heads : List α) (tails : List (List α)) : List (List α) :=
  heads.flatMap fun a => tails.map (List.cons a)
def words (A : List α) : Nat → List (List α)
  | 0 => [[]]
  | s+1 => block A (words A s)
def count (A : List α) (ok : List α → Bool) (s : Nat) : Nat :=
  (words A s).countP ok
def SupportOnly (ok : List α → Bool) : Prop :=
  ∀ u v : List α, (∀ a, a ∈ u ↔ a ∈ v) → ok u = ok v
def cuts : List α → List (List α)
  | [] => []
  | a :: w => w :: (cuts w).map (List.cons a)
def sameSupport [DecidableEq α] (w v : List α) : Bool :=
  w.all (fun a => v.contains a) && v.all (fun a => w.contains a)
def covers [DecidableEq α] (clauses : List (List α)) (w : List α) : Bool :=
  clauses.all fun C => C.any fun a => w.contains a
def falling (d : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => d * falling (d-1) k
def sumTo (L : Nat) (f : Nat → Nat) : Nat :=
  match L with
  | 0 => 0
  | i+1 => sumTo i f + f (i+1)
def scaledTerm (L N z i : Nat) : Nat :=
  falling L (L-i) * N^(L-i) * z^i
def insertTerm (L d : Nat) (D : Nat → Nat) (a b : Nat) : Nat :=
  falling L (L-a) * falling L (L-b) * falling d (a+b) * D (d-(a+b))
def extend (A : List α) : List (Option α) := none :: A.map some
def multiplicity : List (Option α) → Nat
  | [] => 0
  | none :: w => multiplicity w + 1
  | some _ :: w => multiplicity w
def strip : List (Option α) → List α
  | [] => []
  | none :: w => strip w
  | some a :: w => a :: strip w
def exactly (i : Nat) (ok : List α → Bool) (w : List (Option α)) : Bool :=
  (multiplicity w == i) && ok (strip w)
def required (ok : List α → Bool) (w : List (Option α)) : Bool :=
  decide (0 < multiplicity w) && ok (strip w)
def fac (i : Nat) := falling i i
end Coupon.Deletion
namespace Coupon.WordBridgeTest
open WordSeries Unions Real
noncomputable section
def good (g : List ℕ) : List (List ℕ) := by
  classical
  let A := List.range g.sum
  exact (Words.subsets A).filter (fun M =>
    decide (Words.covered (left g) (right g) (Words.seen (Words.complement A M))))
def wt (g : List ℕ) (y : ℝ) (w : List Bool) : ℝ := by
  classical
  exact if ok g w then y^(w.count false) else 0
open scoped Classical in
end
end Coupon.WordBridgeTest
namespace Coupon.SmallProbability
open Real LogSwitch Unions
noncomputable section
def prob (g : List ℕ) (d : ℕ) : ℝ := (successes g d:ℝ) / GraphVariation.denominator g d
end
end Coupon.SmallProbability
namespace Coupon.ProbabilityBridge
open Real Unions SeriesCoefficient
noncomputable section
def probability (g : List ℕ) (d : ℕ) :=
  (successes g d:ℝ) / GraphVariation.denominator g d
def coefficient (g : List ℕ) (d : ℕ) :=
  iteratedDeriv d (fun t : ℝ => LogSwitch.coverProduct (exp t-1) g) 0 / (d.factorial:ℝ)
end
end Coupon.ProbabilityBridge
namespace Coupon.TailCounts
open Deletion TailWindow Real Filter Finset
noncomputable section
variable {α : Type} [DecidableEq α]
end
end Coupon.TailCounts
namespace Coupon.TailOnto
open Deletion TailWindow Real Filter
noncomputable section
variable {α : Type}
def codeLetter (f : α → ℕ) : Option α → ℕ
  | none => 0
  | some a => f a + 1
def singletons (A : List ℕ) := A.map fun i => [i]
def weight (d k : ℕ) : ℝ := (k.factorial : ℝ) * WordSeries.stirling d k
end
end Coupon.TailOnto
namespace Coupon.Occupancy
open Finset Real MixtureMoments
noncomputable section
variable {n : ℕ}
def occ (w : List (Fin n)) (i : Fin n) := w.count i
def total (c : Fin n → ℕ) := ∑ i, c i
def fac (c : Fin n → ℕ) := ∏ i, (c i).factorial
def drop (c : Fin n → ℕ) (i j : Fin n) := if j=i then c i-1 else c j
def sample (n d : ℕ) := Deletion.words (List.finRange n) d
def num (c : Fin n → ℕ) (d : ℕ) :=
  (sample n d).countP (fun w => decide (occ w = c))
theorem to_words (n d : ℕ) :
    (sample n d).map (List.map Fin.val) = Words.words (List.range n) d := by sorry
theorem cardinal (n d : ℕ) : (sample n d).length = n^d := by sorry
theorem total_occ (w : List (Fin n)) : total (occ w) = w.length := by sorry
theorem uncons (c : Fin n → ℕ) (i : Fin n) (w : List (Fin n)) :
    occ (i::w) = c ↔ 0 < c i ∧ occ w = drop c i := by sorry
theorem total_drop (c : Fin n → ℕ) (i : Fin n) (p : 0 < c i) :
    total (drop c i)+1 = total c := by sorry
theorem fac_drop (c : Fin n → ℕ) (i : Fin n) (p : 0 < c i) :
    fac c = fac (drop c i) * c i := by sorry
theorem step (c : Fin n → ℕ) (d : ℕ) :
    num c (d+1) = ∑ i, if 0 < c i then num (drop c i) d else 0 := by sorry
theorem multinomial (c : Fin n → ℕ) (d : ℕ) (hc : total c = d) :
    num c d * fac c = d.factorial := by sorry
def joint (t : ℝ) (c : Fin n → ℕ) := ∏ i, poisson t (c i)
theorem product (t : ℝ) (c : Fin n → ℕ) :
    joint t c = exp (-(n*t)) * t^(total c)/(fac c:ℝ) := by sorry
theorem atom (t : ℝ) (hn : 0 < n) (d : ℕ) (c : Fin n → ℕ) (hc : total c = d) :
    joint t c = poisson (n*t) d * ((num c d : ℝ) / (n:ℝ)^d) := by sorry
theorem num_zero (c : Fin n → ℕ) (d : ℕ) (h : total c ≠ d) : num c d = 0 := by sorry
theorem occurrences (W : List (List (Fin n))) :
    HasSum (fun c => ((W.countP fun w => decide (occ w=c) : ℕ) : ℝ)) (W.length:ℝ) := by sorry
theorem total_mass (t : ℝ) (hn : 0 < n) (d : ℕ) :
    HasSum (fun c : Fin n → ℕ => if total c = d then joint t c else 0)
      (poisson (n*t) d) := by sorry
theorem conditional (t : ℝ) (ht : 0 < t) (hn : 0 < n) (d : ℕ) (c : Fin n → ℕ) :
    (if total c = d then joint t c else 0) /
      (∑' a : Fin n → ℕ, if total a = d then joint t a else 0) =
      (num c d : ℝ) / (sample n d).length := by sorry
end
end Coupon.Occupancy
namespace Coupon.Alternating
open Filter Real Finset Occupancy
open MixtureMoments (poisson)
noncomputable section
theorem joint_mass (t : ℝ) (n : ℕ) : HasSum (joint (n:=n) t) 1 := by sorry
def pair (t : ℝ) (p : ℕ × ℕ) :=
  if 0 < p.1+p.2 then poisson t p.1 * poisson t p.2 else 0
theorem pair_pos {t : ℝ} (ht : 0 < t) : 0 ≤ pair t := by sorry
theorem pair_sum {t : ℝ} (ht : 0 < t) : HasSum (pair t) (1-exp (-2*t)) := by sorry
def hit {n : ℕ} (c : Fin n → ℕ) := ∀ i : ℕ, ∀ l : 2*i < n, ∀ h : 2*i+1 < n,
  0 < c ⟨2*i,l⟩ + c ⟨2*i+1,h⟩
theorem shift {n : ℕ} (u v : ℕ) (c : Fin n → ℕ) :
    hit (Fin.cons u (Fin.cons v c)) ↔ 0 < u+v ∧ hit c := by sorry
open scoped Classical in
def mass (t : ℝ) {n : ℕ} (c : Fin n → ℕ) := if hit c then joint t c else 0
theorem two_more (t : ℝ) {n : ℕ} (x : ℕ × ℕ) (c : Fin n → ℕ) :
    mass t (Fin.cons x.1 (Fin.cons x.2 c)) = pair t x * mass t c := by sorry
theorem probability {t : ℝ} (ht : 0 < t) (n : ℕ) (he : n%2 = 0) :
    HasSum (mass (n:=n) t) ((1-exp (-2*t))^(n/2)) := by sorry
open Unions
theorem successor (g : List ℕ) (hg : admissible g) (i : ℕ)
    (hi : i < g.sum) (he : i%2 = 0) : following g i = i+1 := by sorry
def selected (g : List ℕ) (c : Fin g.sum → ℕ) :=
  ∀ v : Fin g.sum, v.val%2=0 →
    0 < c v + c ⟨following g v.val,following_lt g v.val v.isLt⟩
theorem iff_hit (g : List ℕ) (hg : admissible g) (c : Fin g.sum → ℕ) :
    selected g c ↔ hit c := by sorry
theorem partition (g : List ℕ) (hg : admissible g) (i : Fin g.sum) :
    ∃! v : Fin g.sum, v.val%2=0 ∧ (left g v = i.val ∨ right g v = i.val) := by sorry
open scoped Classical
theorem selected_mass (g : List ℕ) (hg : admissible g) (t : ℝ) (ht : 0 < t) :
    HasSum (fun c : Fin g.sum → ℕ => if selected g c then joint t c else 0)
      ((1-exp (-2*t))^(g.sum/2)) := by sorry
def full (g : List ℕ) (c : Fin g.sum → ℕ) :=
  ∀ v : Fin g.sum, 0 < c v + c ⟨following g v.val,following_lt g v.val v.isLt⟩
theorem full_occ (g : List ℕ) (w : List (Fin g.sum)) :
    Words.covered (left g) (right g) (Words.seen (w.map Fin.val)) ↔ full g (occ w) := by sorry
theorem success_sum (g : List ℕ) (d : ℕ) :
    HasSum (fun c : Fin g.sum → ℕ => if full g c then (num c d:ℝ) else 0)
      (successes g d:ℝ) := by sorry
theorem conditioned_cap (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum)
    (d : ℕ) (hd : 0 < d) :
    poisson d d * ProbabilityBridge.probability g d ≤ (1-exp (-2*d/(g.sum:ℝ)))^(g.sum/2) := by sorry
theorem mode_lower (d : ℕ) (hd : 0 < d) :
    (3:ℝ)/20 / √(d:ℝ) ≤ poisson d d := by sorry
end
end Coupon.Alternating
