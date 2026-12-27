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
noncomputable section
namespace Coupon.LogSwitch
open Real Finset
def F (u v : ℝ) (G : List ℕ) : ℝ := (G.map fun l => u^l + v^l).prod
def A (j : ℕ) : List ℕ := [2*j, 2*j, 2*(2*(j+1))]
def B (j : ℕ) : List ℕ := [2*(2*j), 2*(j+1), 2*(j+1)]
def f (w : ℝ) : ℝ := 2 * log (1+w) - log (1+w^2)
variable {u v x : ℝ}
def Legal (h : ℕ) (G : List ℕ) : Prop := ∀ j ∈ G, 2*h ≤ j ∧ j % 2 = 0
def copies (G : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => copies G n ++ G
variable {σ : Type} [Fintype σ] [Nonempty σ] (a : σ → ℕ → ℤ)
def low (i : ℕ) : ℤ := (univ.image fun s => a s i).min' (univ_nonempty.image _)
def high (i : ℕ) : ℤ := (univ.image fun s => a s i).max' (univ_nonempty.image _)
def width (i : ℕ) := (high a i - low a i).toNat
def nA (s : σ) (i : ℕ) := (a s i - low a i).toNat
def nB (s : σ) (i : ℕ) := (high a i - a s i).toNat
def slots (K : ℕ) (s : σ) (i : ℕ) : List ℕ := copies (A (K+i)) (nA a s i) ++ copies (B (K+i)) (nB a s i)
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
def weight (y : ℝ) (b c : Bool) (w : List Bool) : ℝ := if valid b c w then y^(w.count false) else 0
def interval (y : ℝ) (n : ℕ) (b c : Bool) : ℝ := ((words n).map (weight y b c)).sum
def cycle (y : ℝ) : ℕ → ℝ
  | 0 => 2
  | n+1 => y * interval y n false false + interval y n true true
def cyclicWeight (y : ℝ) (w : List Bool) : ℝ := if cyclic w then y^(w.count false) else 0
def coverProduct (y : ℝ) (G : List ℕ) : ℝ := (G.map (cycle y)).prod
def coeff (z : σ → List ℤ) (s : σ) (i : ℕ) := (z s)[i]?.getD 0
def columns (z : σ → List ℤ) := univ.sup fun s => (z s).length
def evalList (w : List ℤ) (x : ℝ) := ∑ i ∈ range w.length, ((w[i]?.getD 0 : ℤ) : ℝ) * x^i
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
noncomputable def mom (P : Data) (j : ℕ) (y : ℝ) := ∑ i ∈ Finset.range (P.r+1), (i:ℝ)^j * P.a i * y^i
noncomputable def degreeMean (P : Data) (y : ℝ) := (P.m:ℝ) + mom P 1 y / mom P 0 y
noncomputable def packet (t : ℝ) := t * exp t / (exp t - 1)
noncomputable def mean (P : Data) (t : ℝ) := packet t * degreeMean P (exp t - 1)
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
end Coupon.SaddleFamily
namespace Coupon.WordSeries
open Finset Real
def diff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, a => f a
  | k+1, f, a => diff k f (a+1) - diff k f a
def stirling : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _+1, 0 => 0
  | d+1, k+1 => (k+1) * stirling d (k+1) + stirling d k
def CountLaw (n r : ℕ) (m W : ℕ → ℕ) : Prop := ∀ d, W d = ((List.range (r+1)).map (fun j => m j * (n-j).factorial * stirling d (n-j))).sum
def Q (n r : ℕ) (m : ℕ → ℕ) (y : ℝ) := ∑ j ∈ range (r+1), (m j:ℝ) * y^(n-j)
def probability (n : ℕ) (W : ℕ → ℕ) (d : ℕ) := (W d:ℝ) / (n:ℝ)^d
variable {n r : ℕ} {m W : ℕ → ℕ}
def atom (p : ℝ) (A M : List ℕ) : ℝ := (A.map fun i => if i ∈ M then 1-p else p).prod
def event (p : ℝ) (A : List ℕ) (L : List (List ℕ)) := (L.map fun M => atom p A M).sum
def hist (L : List (List ℕ)) (j : ℕ) := (L.filter fun M => decide (M.length = j)).length
end Coupon.WordSeries
namespace Coupon.MixtureMoments
open Finset Real SaddleReal Filter Set MeasureTheory
open scoped Topology NNReal
def poisson (t : ℝ) (d : ℕ) : ℝ := exp (-t) * (t^d / d.factorial)
def positivePoisson (t : ℝ) (d : ℕ) : ℝ := if d = 0 then 0 else (t^d / d.factorial) / (exp t - 1)
variable {t : ℝ}
def convolution (t : ℝ) : ℕ → ℕ → ℝ
  | 0, d => if d = 0 then 1 else 0
  | k+1, d => ∑ j ∈ range (d+1), convolution t k j * positivePoisson t (d-j)
variable (P : Data)
def B (t : ℝ) := Q P (exp t - 1)
def weight (t : ℝ) (i : ℕ) := P.a i * (exp t - 1)^(P.m+i) / B P t
def mass (t : ℝ) (d : ℕ) := ∑ i ∈ range (P.r+1), weight P t i * convolution t (P.m+i) d
def coefficient (d : ℕ) : ℝ := ∑ i ∈ range (P.r+1), P.a i * (((P.m+i).factorial : ℝ) * (WordSeries.stirling d (P.m+i) : ℝ) / d.factorial)
def G (t x : ℝ) := exp (psi P (log t+x) - psi P (log t))
def familyB (l : ℕ) (g : List ℕ) (x : ℝ) := (exp x - 1)^l * LogSwitch.coverProduct (exp x - 1) g
def joint (t : ℝ) {k : ℕ} (v : Fin k → ℕ) := ∏ i, positivePoisson t (v i)
def total {k : ℕ} (v : Fin k → ℕ) : ℕ := ∑ i, v i
def totalMass (t : ℝ) (k d : ℕ) := ∑' v : ((@total k) ⁻¹' {d}), joint t v.val
def packetVariance (t : ℝ) := packet t * (1+t) - (packet t)^2
def degreeVariance (P : Data) (y : ℝ) := mom P 2 y / mom P 0 y - (mom P 1 y / mom P 0 y)^2
end Coupon.MixtureMoments
namespace Coupon.PoissonTransfer
open Real Filter MixtureMoments
variable {μ r a : ℝ} {p : ℕ → ℝ} {d : ℕ}
end Coupon.PoissonTransfer
namespace Coupon.PoissonCut
open Real Filter Finset MixtureMoments
def window (d : ℕ) := (range (3*d+1)).filter (fun k : ℕ => |(k:ℝ)-d| ≤ 2*√(d:ℝ))
end Coupon.PoissonCut
namespace Coupon.TailWindow
open Real Filter Finset
open scoped Topology
def start (n : ℕ) (B : ℝ) := ⌈n*(log n+B)/2⌉₊
def cut (n : ℕ) := ⌈5*log n⌉₊
def rate (n N : ℕ) (B : ℝ) := ((start n B - 2*cut n - N : ℕ):ℝ)/N
end Coupon.TailWindow
namespace Coupon.ExactInterpolation
open Real Complex
def coeff (P : ℂ → ℂ) (d : ℕ) : ℂ := iteratedDeriv d P 0 / (d.factorial : ℂ)
def IB (B P : ℂ → ℂ) (n : ℕ) (α t : ℝ) : ℂ := 1 / (2 * (π : ℂ)) * ∫ θ : ℝ in -π..π, P ((t : ℂ) * Complex.exp ((θ : ℂ) * I)) / B t * Complex.exp (-(((n : ℝ) * α : ℝ) : ℂ) * ((θ : ℂ) * I))
def kernel (P : ℂ → ℂ) (d : ℕ) (t θ : ℝ) : ℂ := deriv (circleMap 0 t) θ * (1 / (circleMap 0 t θ)^(d+1) * P (circleMap 0 t θ))
def psi (B : ℂ → ℂ) (z : ℝ) : ℝ := Real.log (B (Real.exp z)).re
def LB (B : ℂ → ℂ) (n : ℕ) (α z : ℝ) : ℝ := psi B z - (n : ℝ) * α * z + Real.log (IB B B n α (Real.exp z)).re
end Coupon.ExactInterpolation
namespace Coupon.SeriesCoefficient
open ExactInterpolation
variable {P Q : ℂ → ℂ} {W p q : ℕ → ℝ} {f : ℝ → ℝ} {n : ℕ}
structure Represents (P : ℂ → ℂ) (n : ℕ) (p : ℕ → ℝ) : Prop where
  entire : Differentiable ℂ P
  series : ∀ t : ℝ, HasSum (fun d : ℕ => (n:ℝ)^d * p d * t^d / d.factorial) (P t).re
  real : ∀ t : ℝ, (P t).im = 0
def scale (n d : ℕ) : ℝ := (n:ℝ)^d / d.factorial
end Coupon.SeriesCoefficient
namespace Coupon
def Sign (s : Bool) (x : Int) : Prop := if s then 0 < x else x < 0
def Alt (f : Nat → Int) : Nat → Bool → Nat → Prop
  | 0, _, _ => True
  | r+1, s, lo => ∃ i, lo ≤ i ∧ Sign s (f i) ∧ Alt f r (!s) (i+1)
def Local (f g : Nat → Int) := ∀ i s, Sign s (g i) → ∃ j, j ≤ i ∧ i ≤ j+1 ∧ Sign s (f j)
def step (b : Nat → Int) (i : Nat) : Int := (i : Int) * b i + ((i+1 : Nat) : Int) * b (i+1)
def row (b : Nat → Int) : Nat → Nat → Int
  | 0 => b
  | d+1 => step (row b d)
def output (b : Nat → Int) (i : Nat) : Int := row b i 0
def frontier (b : Nat → Int) (d i : Nat) : Int := if i < d then output b i else row b d (i-d)
def dot (a b : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => dot a b n + a n * b n
def advance (a : Nat → Int) (j : Nat) : Int := (j : Int) * (a j + a (j-1))
def onto : Nat → Nat → Int
  | 0 => fun k => if k = 0 then 1 else 0
  | d+1 => advance (onto d)
end Coupon
namespace Coupon.Words
def words (A : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | d+1 => A.flatMap (fun x => (words A d).map (x :: ·))
def seen (w : List Nat) : Nat → Prop := fun x => x ∈ w
def total {α : Type} (L : List α) (f : α → Int) : Int := (L.map f).sum
noncomputable def flag (P : Prop) : Int := by classical exact if P then 1 else 0
noncomputable def count {α : Type} (L : List α) (p : α → Prop) : Nat := by classical exact (L.filter (fun x => decide (p x))).length
def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: A => subsets A ++ (subsets A).map (x :: ·)
def picked (A w : List Nat) := A.filter (fun x => decide (x ∈ w))
noncomputable def successes (A : List Nat) (ok : (Nat → Prop) → Prop) (d : Nat) : Nat := count (words A d) (fun w => ok (seen w))
noncomputable def feasible (A : List Nat) (ok : (Nat → Prop) → Prop) (k : Nat) : Nat := count (subsets A) (fun S => S.length = k ∧ ok (seen S))
def complement (A S : List Nat) := A.filter (fun x => decide (x ∉ S))
def covered {V : Type} (a b : V → Nat) (P : Nat → Prop) : Prop := ∀ v, P (a v) ∨ P (b v)
def matching {V : Type} (a b : V → Nat) (M : List Nat) : Prop := ∀ v, ¬(a v ∈ M ∧ b v ∈ M)
noncomputable def matchings {V : Type} (A : List Nat) (a b : V → Nat) (j : Nat) : Nat := count (subsets A) (fun M => M.length = j ∧ matching a b M)
end Coupon.Words
namespace Coupon.Deletion
variable {α : Type}
def block (heads : List α) (tails : List (List α)) : List (List α) := heads.flatMap fun a => tails.map (List.cons a)
def words (A : List α) : Nat → List (List α)
  | 0 => [[]]
  | s+1 => block A (words A s)
def count (A : List α) (ok : List α → Bool) (s : Nat) : Nat := (words A s).countP ok
def SupportOnly (ok : List α → Bool) : Prop := ∀ u v : List α, (∀ a, a ∈ u ↔ a ∈ v) → ok u = ok v
def cuts : List α → List (List α)
  | [] => []
  | a :: w => w :: (cuts w).map (List.cons a)
def sameSupport [DecidableEq α] (w v : List α) : Bool := w.all (fun a => v.contains a) && v.all (fun a => w.contains a)
def covers [DecidableEq α] (clauses : List (List α)) (w : List α) : Bool := clauses.all fun C => C.any fun a => w.contains a
def falling (d : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => d * falling (d-1) k
def sumTo (L : Nat) (f : Nat → Nat) : Nat :=
  match L with
  | 0 => 0
  | i+1 => sumTo i f + f (i+1)
def scaledTerm (L N z i : Nat) : Nat := falling L (L-i) * N^(L-i) * z^i
def insertTerm (L d : Nat) (D : Nat → Nat) (a b : Nat) : Nat := falling L (L-a) * falling L (L-b) * falling d (a+b) * D (d-(a+b))
def extend (A : List α) : List (Option α) := none :: A.map some
def multiplicity : List (Option α) → Nat
  | [] => 0
  | none :: w => multiplicity w + 1
  | some _ :: w => multiplicity w
def strip : List (Option α) → List α
  | [] => []
  | none :: w => strip w
  | some a :: w => a :: strip w
def exactly (i : Nat) (ok : List α → Bool) (w : List (Option α)) : Bool := (multiplicity w == i) && ok (strip w)
def required (ok : List α → Bool) (w : List (Option α)) : Bool := decide (0 < multiplicity w) && ok (strip w)
def fac (i : Nat) := falling i i
end Coupon.Deletion
namespace Coupon.Late
def delta (g h : List Nat) (j : Nat) : Int := (g.count j : Int) - h.count j
def blocks (k : Nat) (side : Bool) : List Int → List Nat
  | [] => []
  | c :: cs => List.replicate (if side then c.toNat else (-c).toNat) k ++
      blocks (k+2) side cs
def valid (n : Nat) (xs : List Nat) := xs.sum = n ∧ ∀ j ∈ xs, 4 ≤ j ∧ j%2 = 0
def fill (n : Nat) (xs : List Nat) := (n-xs.sum) :: xs
end Coupon.Late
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
variable {α : Type} [DecidableEq α]
end Coupon.TailCounts
namespace Coupon.TailOnto
open Deletion TailWindow Real Filter
variable {α : Type}
def codeLetter (f : α → ℕ) : Option α → ℕ
  | none => 0
  | some a => f a + 1
def singletons (A : List ℕ) := A.map fun i => [i]
def weight (d k : ℕ) : ℝ := (k.factorial : ℝ) * WordSeries.stirling d k
end Coupon.TailOnto
namespace Coupon.TailTrace
open TailWindow TailOnto Real Filter
def tr (W : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => W j + W j
  | 1, j => W (j+1)
  | r+2, j => tr W (r+1) (j+1) + tr W r (j+1)
def prod (W : ℕ → ℝ) : List ℕ → ℕ → ℝ
  | [] => W
  | r :: g => tr (prod W g) r
def rest (g : List ℕ) (r : ℕ) := if r = 0 then g else r :: g
def K (g : List ℕ) (j r d : ℕ) := prod (weight d) (rest g r) j
end Coupon.TailTrace
namespace Coupon.TailKernel
open TailTrace TailWindow TailOnto Real Filter
def egf (W : ℕ → ℝ) (t v : ℝ) := HasSum (fun d : ℕ => W d * t^d / d.factorial) v
def Bfun (g : List ℕ) (j r : ℕ) (t : ℝ) :=
  let y := exp t - 1
  coverProduct y g * y^j * (if r = 0 then 1 else Coupon.cycle y r)
def kernel (g : List ℕ) (j r d : ℕ) := (d.factorial : ℝ) * (iteratedDeriv d (Bfun g j r) 0 / d.factorial)
end Coupon.TailKernel
namespace Coupon.TailSign
open Finset Real Filter TailKernel TailWindow
def sequence (g : List ℕ) (m k d i : ℕ) := kernel g (k+2*i) (m-2*(k+2*i)) d
end Coupon.TailSign
namespace Coupon.TailSubsets
open Finset Filter
def choices (g : List ℕ) (j : ℕ) := (pairs g).countP (fun p => decide (p.2 = j))
def diff (l r : List ℕ) (j : ℕ) := (choices l j:ℝ) - choices r j
end Coupon.TailSubsets
namespace Coupon.SubsetMass
open Finset Real TailSubsets
def partialSum (g : List ℕ) (w : ℝ) (q : ℕ) := ∑ j ∈ range q, (choices g j:ℝ) * w^j
end Coupon.SubsetMass
namespace Coupon.LateMass
open Finset Real TailSubsets
theorem below_twice {g : List ℕ} {k j : ℕ} (hg : ∀ i ∈ g, k ≤ i) (hk : 0 < k) (hj : 0 < j) (hu : j < 2*k) : choices g j = g.count j := by sorry
theorem index {r k i : ℕ} (h : 4*r+4 ≤ k) (hi : r < i) : (r+1) * (1+2*i/k) ≤ i := by sorry
theorem single {g : List ℕ} {r k n i : ℕ} (h : 4*r+4 ≤ k) (hi : r < i) (hg : ∀ j ∈ g, k ≤ j) (hu : g.sum ≤ n) (hn : 0 < n) {u : ℝ} (hp : 1 ≤ u) (he : u^(r+1) = n) : (choices g (k+2*i):ℝ) ≤ u^i := by sorry
theorem geometric {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) (m n : ℕ) : (∑ i ∈ Ico m n, x^i) ≤ 2 * x^m := by sorry
theorem tail {g l : List ℕ} {r k n : ℕ} (h : 4*r+4 ≤ k) (hg : ∀ j ∈ g, k ≤ j) (hl : ∀ j ∈ l, k ≤ j) (eg : g.sum ≤ n) (el : l.sum ≤ n) (hn : 0 < n) {u Q : ℝ} (hp : 1 ≤ u) (he : u^(r+1) = n) (hq : u * Q^2 ≤ 1/2) (p : ℕ) : (∑ i ∈ Ico (r+1) p, |diff g l (k+2*i)| * Q^(2*i)) ≤ 2 * (n:ℝ) * Q^(2*r+2) := by sorry
open Filter
open scoped Topology
theorem vanish (a : ℝ) {d : ℝ} (hd : 0 < d) : Tendsto (fun n : ℕ => exp (a-log n/d)) atTop (𝓝 0) := by sorry
theorem weight {n r : ℕ} {C Q : ℝ} (hn : 0 < n) (hr : 0 < r) (hp : 0 ≤ Q) (hq : Q ≤ exp (C-log n/(2*r))) : exp (log n/(r+1:ℝ))*Q^2 ≤ exp (2*C-log n/((r:ℝ)*(r+1))) ∧ (n:ℝ)*Q^(2*r+2) ≤ exp ((2*r+2:ℝ)*C-log n/r) := by sorry
theorem uniform (C : ℝ) {r : ℕ} (hr : 0 < r) : ∀ᶠ n : ℕ in atTop, ∀ (g l : List ℕ) (k p : ℕ) (Q : ℝ), 4*r+4 ≤ k → (∀ j ∈ g, k ≤ j) → (∀ j ∈ l, k ≤ j) → g.sum ≤ n → l.sum ≤ n → 0 ≤ Q → Q ≤ exp (C-log n/(2*r)) → (∑ i ∈ Ico (r+1) p, |diff g l (k+2*i)| * Q^(2*i)) ≤ 2 * exp ((2*r+2:ℝ)*C-log n/r) := by sorry
end Coupon.LateMass
namespace Coupon.LateOmit
open Finset Late TailSubsets LateMass
def count (g h : List ℕ) (k i : ℕ) := (delta g h (k+2*i):ℂ)
def length (g : List ℕ) (k : ℕ) := (g.sum-2*k)/4+1
def omittedTerm (g h : List ℕ) (k i : ℕ) (w : ℂ) := if i < length g k then 0 else count g h k i * w^(2*i)
def restSum (g h : List ℕ) (k r : ℕ) (w : ℂ) (F : ℕ → ℂ) := (∑ i ∈ Ico (r+1) (length g k), (diff g h (k+2*i):ℂ) * F i) - ∑ i ∈ range (r+1), omittedTerm g h k i w
variable {r k i n : ℕ} {w : ℂ} {Q D : ℝ} {g h : List ℕ} {F : ℕ → ℂ}
theorem cancel (A B : List ℕ) (k i : ℕ) : count (A.diff B) (B.diff A) k i = count A B k i := by sorry
theorem first (hk : 4*r+4 ≤ k) (hi : i ≤ r) (hg : ∀ j ∈ g, k ≤ j) (hh : ∀ j ∈ h, k ≤ j) : (diff g h (k+2*i) : ℂ) = count g h k i := by sorry
theorem drop (e : h.sum = g.sum) (hs : 2*k ≤ g.sum) (hw : ‖w‖ ≤ Q) (hq : Q ≤ 1) (i : ℕ) : ‖omittedTerm g h k i w‖ ≤ Q^2 := by sorry
theorem small (hk : 4*r+4 ≤ k) (hg : ∀ j ∈ g, k ≤ j) (hh : ∀ j ∈ h, k ≤ j) (e : h.sum=g.sum) (hs : 2*k ≤ g.sum) (eg : g.sum ≤ n) (hn : 0 < n) {u : ℝ} (hp : 1 ≤ u) (he : u^(r+1)=n) (hq : u*Q^2 ≤ 1/2) (hw : ‖w‖ ≤ Q) (hu : Q ≤ 1) (hd : 0 ≤ D) (b : ∀ i ∈ Ico (r+1) (length g k), ‖F i‖ ≤ D * Q^(2*i)) : ‖restSum g h k r w F‖ ≤ 2*n*Q^(2*r+2)*D + (r+1:ℝ)*Q^2 := by sorry
def part (g : List ℕ) (k i : ℕ) (w : ℂ) (F : ℕ → ℂ) := if i < length g k then F i/w^(2*i) - 1 else 0
def shift (g h : List ℕ) (k r i : ℕ) (w : ℂ) (F : ℕ → ℂ) := part g k i w F + if i=0 then restSum g h k r w F/count g h k 0 else 0
theorem term (hk : 4*r+4 ≤ k) (hg : ∀ j ∈ g, k ≤ j) (hh : ∀ j ∈ h, k ≤ j) (hw : w ≠ 0) (hi : i ≤ r) : count g h k i * w^(2*i) * (1 + part g k i w F) = (if i < length g k then (diff g h (k+2*i):ℂ) * F i else 0) + omittedTerm g h k i w := by sorry
theorem split {p q : ℕ} (f : ℕ → ℂ) : (∑ i ∈ range q, (if i < p then f i else 0)) + (∑ i ∈ Ico q p, f i) = ∑ i ∈ range p, f i := by sorry
theorem assemble (hk : 4*r+4 ≤ k) (hg : ∀ j ∈ g, k ≤ j) (hh : ∀ j ∈ h, k ≤ j) (hw : w ≠ 0) (hp : count g h k 0 ≠ 0) : (∑ i ∈ range (r+1), count g h k i * w^(2*i) * (1 + shift g h k r i w F)) = ∑ i ∈ range (length g k), (diff g h (k+2*i):ℂ) * F i := by sorry
open Filter Real
open scoped Topology
def error (r : ℕ) (C D : ℝ) (n : ℕ) := 2*exp ((2*r+2:ℝ)*C-log n/r)*D + (r+1:ℝ)*exp (C-log n/(2*r))^2
theorem tendsto (hr : 0 < r) (C D : ℝ) : Tendsto (error r C D) atTop (𝓝 0) := by sorry
theorem uniform_rest (hr : 0 < r) (C D : ℝ) (hd : 0 ≤ D) : ∀ᶠ n : ℕ in atTop, ∀ (g h : List ℕ) (k : ℕ) (w : ℂ) (F : ℕ → ℂ) (Q : ℝ), 4*r+4 ≤ k → (∀ j ∈ g, k ≤ j) → (∀ j ∈ h, k ≤ j) → h.sum=g.sum → 2*k ≤ g.sum → g.sum ≤ n → ‖w‖ ≤ Q → Q ≤ exp (C-log n/(2*r)) → (∀ i ∈ Ico (r+1) (length g k), ‖F i‖ ≤ D * Q^(2*i)) → ‖restSum g h k r w F‖ ≤ error r C D n := by sorry
theorem shift_zero (hp : h.count k < g.count k) (hf : F 0 = 1) : ‖shift g h k r 0 w F‖ ≤ ‖restSum g h k r w F‖ := by sorry
end Coupon.LateOmit
end
