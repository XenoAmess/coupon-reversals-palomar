module
public import Mathlib.Algebra.Polynomial.Roots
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
namespace Coupon
open Lean.Grind
variable {R : Type} [Lean.Grind.CommRing R]
def cycle (y : R) : Nat → R
  | 0 => 2
  | 1 => y
  | r+2 => y*(cycle y (r+1) + cycle y r)
def pairs : List Nat → List (Nat × Nat)
  | [] => [(0,0)]
  | r::rs => (pairs rs).map (fun (i,j) => (r+i,j)) ++
      (pairs rs).map (fun (i,j) => (i,r+j))
def termSum (w : Nat × Nat → R) : List (Nat × Nat) → R
  | [] => 0
  | p::ps => w p + termSum w ps
def coverProduct (y : R) : List Nat → R
  | [] => 1
  | r::rs => cycle y r * coverProduct y rs
end Coupon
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
namespace Coupon.TailTrace
open TailWindow TailOnto Real Filter
noncomputable section
def tr (W : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => W j + W j
  | 1, j => W (j+1)
  | r+2, j => tr W (r+1) (j+1) + tr W r (j+1)
def prod (W : ℕ → ℝ) : List ℕ → ℕ → ℝ
  | [] => W
  | r :: g => tr (prod W g) r
def rest (g : List ℕ) (r : ℕ) := if r = 0 then g else r :: g
def K (g : List ℕ) (j r d : ℕ) := prod (weight d) (rest g r) j
end
end Coupon.TailTrace
namespace Coupon.TailKernel
open TailTrace TailWindow TailOnto Real Filter
noncomputable section
def egf (W : ℕ → ℝ) (t v : ℝ) :=
  HasSum (fun d : ℕ => W d * t^d / d.factorial) v
def Bfun (g : List ℕ) (j r : ℕ) (t : ℝ) :=
  let y := exp t - 1
  coverProduct y g * y^j * (if r = 0 then 1 else Coupon.cycle y r)
def kernel (g : List ℕ) (j r d : ℕ) :=
  (d.factorial : ℝ) * (iteratedDeriv d (Bfun g j r) 0 / d.factorial)
end
end Coupon.TailKernel
namespace Coupon.TailWords
open TailKernel WordSeries WordBridgeTest Unions Real
noncomputable section
def blocks (g : List ℕ) (j r : ℕ) := List.replicate j 1 ++ TailTrace.rest g r
def clauses (g : List ℕ) :=
  (List.finRange g.sum).map fun v => [left g v, right g v]
def hits (g : List ℕ) (P : ℕ → Prop) := Words.covered (left g) (right g) P
open TailOnto
def renumber := codeLetter (codeLetter (id : ℕ → ℕ))
end
end Coupon.TailWords
namespace Coupon.TailSign
open Finset Real Filter TailKernel TailWindow
noncomputable section
def sequence (g : List ℕ) (m k d i : ℕ) :=
  kernel g (k+2*i) (m-2*(k+2*i)) d
end
end Coupon.TailSign
namespace Coupon.TailSubsets
open Finset Filter
noncomputable section
def choices (g : List ℕ) (j : ℕ) :=
  (pairs g).countP (fun p => decide (p.2 = j))
def diff (l r : List ℕ) (j : ℕ) := (choices l j:ℝ) - choices r j
end
end Coupon.TailSubsets
namespace Coupon.TailPair
open Finset TailSubsets
noncomputable section
def fold (m : ℕ) (F : ℕ → ℂ) (j : ℕ) :=
  (if 2*j ≤ m then F j else 0) + (if 2*j < m then F (m-j) else 0)
def part (l r : List ℕ) (u v : ℂ) (i : ℕ) :=
  (diff l r i:ℂ) * (u^(l.sum-i)*v^i)
end
end Coupon.TailPair
namespace Coupon.TailDifference
open TailKernel TailSubsets TailPair Finset Unions Real Filter
noncomputable section
def good (g : List ℕ) (k : ℕ) := ∀ i ∈ g, k ≤ i ∧ i%2 = 0
def sum (g l r : List ℕ) (k d : ℕ) :=
  ∑ i ∈ Finset.range ((l.sum-2*k)/4+1),
    diff l r (k+2*i) * TailSign.sequence g l.sum k d i
def value (g l r : List ℕ) (t : ℝ) :=
  let y := exp t-1
  Coupon.coverProduct y g * (Coupon.coverProduct y l - Coupon.coverProduct y r)
end
end Coupon.TailDifference
namespace Coupon
def coeff : Nat → Nat → Nat
  | 0, k => if k = 0 then 2 else 0
  | 1, k => if k = 1 then 1 else 0
  | _+2, 0 => 0
  | r+2, k+1 => coeff (r+1) k + coeff r k
def trimmed (r k : Nat) : Nat :=
  if r = 0 then (if k = 0 then 1 else 0) else coeff r k
end Coupon
namespace Coupon.PolyKernel
open Polynomial
noncomputable section
def cover (g : List ℕ) : ℝ[X] := Coupon.coverProduct X g
def core (r : ℕ) : ℝ[X] := if r=0 then 1 else Coupon.cycle X r
def line (g : List ℕ) (j r : ℕ) : ℝ[X] := X^j * (cover g * core r)
def width (g : List ℕ) (j r : ℕ) := j + g.sum + r + 1
end
end Coupon.PolyKernel
namespace Coupon.BasisChange
open Polynomial
noncomputable section
def cover (g : List ℕ) := Coupon.coverProduct (X:ℤ[X]) g
def shifted (g : List ℕ) := Coupon.coverProduct (X-1:ℤ[X]) g
def signals (g : List ℕ) (d : ℕ) :=
  ∑ j ∈ Finset.range (g.sum+1), (shifted g).coeff j * (j:ℤ)^d
end
end Coupon.BasisChange
namespace Coupon.PackCode
open Polynomial
noncomputable section
def square (y : ℕ) (p : ℕ × ℕ) :=
  let w := y * p.1 * p.1
  (w + 2 * p.1 * p.2, w + p.2 * p.2)
def power (y : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,1)
  | i+1, r =>
    if r = 0 then (0,1) else
    let p := square y (power y i (r/2))
    if r % 2 = 0 then p else (y*p.1+p.2,y*p.1)
def trace (y r : ℕ) :=
  let p := power y r r
  y*p.1+2*p.2
def atNat (y : ℕ) : List ℕ → ℕ
  | [] => 1
  | r :: g => trace y r * atNat y g
def unpack (k : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, v => [v]
  | i+1, n, v =>
    if n ≤ 1 then [v] else
    let s := k*(n/2)
    unpack k i (n/2) (v &&& ((1 <<< s)-1)) ++ unpack k i (n-n/2) (v >>> s)
def bias (k n : ℕ) :=
  ((1 <<< (k*n))-1) / ((1 <<< k)-1) * (1 <<< (k-1))
def packed (g h : List ℕ) (shift : ℕ) :=
  let n := g.sum+1
  let k := 2*n+3
  let y := (1 <<< k) - shift
  let v := atNat y g + bias k n - atNat y h
  unpack k n n v
def sumPow (a d : ℕ) : ℕ → List ℕ → ℤ
  | _, [] => 0
  | j, x::l => ((x:ℤ) - a)*(j^d:ℕ) + sumPow a d (j+1) l
def signal (g h : List ℕ) (d : ℕ) :=
  sumPow (1 <<< (2*(g.sum+1)+2)) d 0 (packed g h 1)
def walk (y : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | n+1 => let p := walk y n; (y*p.1+p.2,y*p.1)
end
end Coupon.PackCode
namespace Coupon.PackDigits
open PackCode Finset
noncomputable section
def block (b n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * b^i
end
end Coupon.PackDigits
namespace Coupon.PackBounds
open PackCode PackDigits Polynomial GraphVariation
noncomputable section
def poly (g : List ℕ) (s : ℕ) := Coupon.coverProduct (X+C (-(s:ℤ))) g
def delta (g h : List ℕ) (s i : ℕ) : ℤ :=
  (poly g s).coeff i - (poly h s).coeff i
end
end Coupon.PackBounds
namespace Coupon.PackSigns
open PackCode PackBounds GraphVariation Unions
noncomputable section
def profile (n a b i : ℕ) (x : ℤ) : Prop :=
  if i < n/2 ∨ n < i+4 then x = 0 else
    if i < a then 0 < x else if i < b then x < 0 else 0 < x
def compareAt (n a b i : ℕ) (x : ℤ) : Bool :=
  if i < n/2 ∨ n < i+4 then decide (x=0) else
    if i < a then decide (0 < x) else if i < b then decide (x < 0) else decide (0 < x)
def scans (n a b : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, u::l =>
    compareAt n a b i ((u:ℤ) - ((1 <<< (2*(n+1)+2):ℕ):ℤ)) && scans n a b (i+1) l
def test (g h : List ℕ) (a b : ℕ) := scans g.sum a b 0 (packed g h 0)
def centerG (n : ℕ) := [4,n-4]
def centerH (n : ℕ) := List.replicate (n/6) 6
def complete (n : ℕ) (l : List ℕ) := l ++ [n-l.sum]
def squareG (n : ℕ) := complete n (4 :: List.replicate (n/16) 8)
def squareH (n v : ℕ) := complete n (List.replicate (5*v/8) 6)
def central (n b d : ℕ) : Prop :=
  let g := centerG n
  let h := centerH n
  test g h (n/2) b = true ∧ signal g h (n/2) < 0 ∧
    signal g h (d-1) < 0 ∧ 0 < signal g h d
def squareCheck (n v a b d e : ℕ) : Prop :=
  let g := squareG n
  let h := squareH n v
  test g h a b = true ∧ 0 < signal g h (n/2) ∧
    0 < signal g h (d-1) ∧ signal g h d < 0 ∧
    signal g h (e-1) < 0 ∧ 0 < signal g h e
end
end Coupon.PackSigns
namespace Coupon.PackedCenters
open PackSigns
noncomputable section
end
end Coupon.PackedCenters
namespace Coupon.PackedSquares
open PackSigns
noncomputable section
end
end Coupon.PackedSquares
namespace Coupon.StrictInterval
open PackSigns DrawExample
noncomputable section
theorem no_peak (f : ℕ → ℤ) (n a b : ℕ) (p : ∀ i, profile n a b i (f i))
    (x y z : ℕ) (xy : x < y) (yz : y < z)
    (l : output f x < 0) (m : 0 < output f y) (r : output f z < 0) : False := by sorry
def adjust (f : ℕ → ℤ) (k : ℕ) (m t : ℤ) (i : ℕ) :=
  m*f i - (if i=k then t else 0)
theorem keep (f : ℕ → ℤ) (n a b : ℕ) (p : ∀ i, profile n a b i (f i))
    (hn : n/2+4 ≤ n) (m t : ℤ) (hm : 2 ≤ m) (ht : -1 ≤ t ∧ t ≤ 1) (i : ℕ) :
    profile n a b i (adjust f (n/2) m t i) := by sorry
theorem effect (f : ℕ → ℤ) (k : ℕ) (m t : ℤ) (d : ℕ) (h : k ≤ d) :
    output (adjust f k m t) d = m*output f d - onto d k*t := by sorry
theorem negative_between (f : ℕ → ℤ) (n a b : ℕ) (p : ∀ i, profile n a b i (f i))
    (nk : 0 < n/2) (hn : n/2+4 ≤ n) (x y z : ℕ) (start : n/2 ≤ x) (xy : x ≤ y)
    (yz : y ≤ z) (l : output f x < 0) (r : output f z < 0) : output f y < 0 := by sorry
theorem positive_outside (f : ℕ → ℤ) (n a b : ℕ) (p : ∀ i, profile n a b i (f i))
    (nk : 0 < n/2) (hn : n/2+4 ≤ n) (x y z : ℕ) (start : n/2 ≤ x) (xy : x < y)
    (yz : y < z) (l : output f x ≤ 0) (m : 0 < output f y)
    (r : output f z ≤ 0) : False := by sorry
theorem silent (f : ℕ → ℤ) (n a b : ℕ) (p : ∀ i, profile n a b i (f i))
    (d : ℕ) (hd : d < n/2) : output f d = 0 := by sorry
def bands (k d e t : ℕ) (v : ℤ) : Prop :=
  if t < k then v = 0 else if t < d then 0 < v else if t < e then v < 0 else 0 < v
theorem all_draws (f : ℕ → ℤ) (n a b : ℕ) (p : ∀ i, profile n a b i (f i))
    (nk : 0 < n/2) (hn : n/2+4 ≤ n) (d e : ℕ)
    (hd : n/2 ≤ d) (de : d < e)
    (lo : n/2 < d → 0 < output f (d-1)) (l : output f d < 0)
    (r : output f (e-1) < 0) (hi : 0 < output f e) (t : ℕ) :
    bands (n/2) d e t (output f t) := by sorry
end
end Coupon.StrictInterval
namespace Coupon.ExactRuns
open PackSigns GraphVariation Unions StrictInterval
noncomputable section
theorem cap (f : ℕ → ℤ) (n a b : ℕ) (p : ∀ i, profile n a b i (f i))
    (r : ℕ) (s : Bool) (h : Alt f (r+1) s 0) :
    r ≤ if a=n/2 then 1 else 2 := by sorry
theorem bound (g h : List ℕ) (hg : admissible g) (hh : admissible h)
    (e : g.sum = h.sum) (a b : ℕ) (p : ∀ i, profile g.sum a b i (reversedDiff g h i))
    (r : ℕ) (v : atLeast (matchDiff g h) r) :
    r ≤ if a=g.sum/2 then 1 else 2 := by sorry
theorem counts (g h : List ℕ) (hg : admissible g) (hh : admissible h)
    (e : g.sum = h.sum) (a b : ℕ) (p : ∀ i, profile g.sum a b i (reversedDiff g h i))
    (r : ℕ) (hr : r = if a=g.sum/2 then 1 else 2)
    (v : atLeast (drawDiff g h) r) :
    changeCount (drawDiff g h) r ∧ changeCount (matchDiff g h) r := by sorry
def Exact (g h : List ℕ) (n a b d e r : ℕ) : Prop :=
  admissible g ∧ admissible h ∧ g.sum = n ∧ h.sum = n ∧
  (∀ i, profile n a b i (reversedDiff g h i)) ∧
  (∀ t, bands (n/2) d e t (drawDiff g h t)) ∧
  changeCount (drawDiff g h) r ∧ changeCount (matchDiff g h) r
theorem certify (g h : List ℕ) (n a b d e r : ℕ)
    (hg : admissible g) (hh : admissible h) (gn : g.sum=n) (hn : h.sum=n)
    (nk : 0 < n/2) (nn : n/2+4 ≤ n) (hd : n/2 ≤ d) (de : d < e)
    (hr : r = if a=n/2 then 1 else 2) (ha : a=n/2 ↔ d=n/2)
    (ok : test g h a b = true)
    (low : n/2 < d → 0 < PackCode.signal g h (d-1))
    (left : PackCode.signal g h d < 0)
    (right : PackCode.signal g h (e-1) < 0) (high : 0 < PackCode.signal g h e) :
    Exact g h n a b d e r := by sorry
end
end Coupon.ExactRuns
namespace Coupon.NumericRows
open PackSigns GraphVariation Unions StrictInterval ExactRuns
noncomputable section
def valid (g : List ℕ) := g.all (fun i => decide (i % 2 = 0 ∧ 4 ≤ i))
theorem ok (g : List ℕ) (v : valid g = true) : admissible g := by sorry
theorem boundary (g h : List ℕ) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (d i : ℕ) (hi : g.sum < i) :
    row (reversedDiff g h) d i = 0 := by sorry
theorem check_power (g h : List ℕ) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (d : ℕ) :
    row (reversedDiff g h) d 0 = ∑ j ∈ Finset.range (g.sum+1),
      ((BasisChange.shifted g).coeff j - (BasisChange.shifted h).coeff j) * (j:ℤ)^d := by sorry
def Center (n b d : ℕ) :=
  Exact (centerG n) (centerH n) n (n/2) b (n/2) d 1
theorem center (n b d : ℕ) (h : central n b d)
    (p : valid (centerG n) = true ∧ valid (centerH n) = true ∧
      (centerG n).sum=n ∧ (centerH n).sum=n ∧ 0<n/2 ∧ n/2+4≤n ∧ n/2<d) :
    Center n b d := by sorry
def Square (n v a b d e : ℕ) :=
  v*v=n ∧ v%8=0 ∧ 8 < n-(4 :: List.replicate (n/16) 8).sum ∧
  8 < n-(List.replicate (5*v/8) 6).sum ∧
  Exact (squareG n) (squareH n v) n a b d e 2
theorem square (n v a b d e : ℕ) (h : squareCheck n v a b d e)
    (p : valid (squareG n) = true ∧ valid (squareH n v) = true ∧
      (squareG n).sum=n ∧ (squareH n v).sum=n ∧ 0<n/2 ∧ n/2+4≤n ∧ n/2<d ∧ d<e ∧
      n/2<a ∧ v*v=n ∧ v%8=0 ∧ 8 < n-(4 :: List.replicate (n/16) 8).sum ∧
      8 < n-(List.replicate (5*v/8) 6).sum) : Square n v a b d e := by sorry
theorem case60 : Center 60 44 66 := by sorry
theorem case120 : Center 120 96 170 := by sorry
theorem case240 : Center 240 204 424 := by sorry
theorem case480 : Center 480 429 1019 := by sorry
theorem case256 : Square 256 16 149 188 158 271 := by sorry
theorem case576 : Square 576 24 363 445 414 708 := by sorry
theorem case1024 : Square 1024 32 680 817 827 1392 := by sorry
end
end Coupon.NumericRows
