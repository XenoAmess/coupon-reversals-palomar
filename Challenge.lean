module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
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
namespace Coupon.CauchyGrid
open Finset Metric
open scoped Real
noncomputable section
def weight (s : Finset ℕ) (x : ℕ → ℂ) (i : ℕ) : ℂ :=
  ∏ j ∈ s.erase i, (-x j) / (x i - x j)
theorem partial_fraction {x : ℕ → ℂ} (hx : Function.Injective x) (s : Finset ℕ)
    (z : ℂ) (hz : ∀ i ∈ s, z ≠ x i) :
    (∏ j ∈ s, (-x j) / (z - x j)) =
      1 - ∑ i ∈ s, weight s x i * (z / (z - x i)) := by sorry
theorem circle_sum (s : Finset ℕ) (g : ℕ → ℂ → ℂ)
    (hg : ∀ i ∈ s, ContinuousOn (g i) (sphere 0 (1/2))) :
    ContinuousOn (fun z => ∑ i ∈ s, g i z) (sphere 0 (1/2)) ∧
    (∮ z in C(0, 1/2), ∑ i ∈ s, g i z) = ∑ i ∈ s, ∮ z in C(0, 1/2), g i z := by sorry
theorem integral_error {x : ℕ → ℂ} (hx : Function.Injective x) (s : Finset ℕ)
    (hs : ∀ i ∈ s, ‖x i‖ ≤ 1/16) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (closedBall 0 (1/2))) :
    (∮ z in C(0, 1/2), (∏ j ∈ s, -x j / (z - x j)) * (z⁻¹ * f z)) =
      (2 * (π : ℂ) * Complex.I) * (f 0 - ∑ i ∈ s, weight s x i * f (x i)) := by sorry
theorem remainder {x : ℕ → ℂ} (hx : Function.Injective x) (s : Finset ℕ)
    (hs : ∀ i ∈ s, ‖x i‖ ≤ 1/16) {f : ℂ → ℂ} {M : ℝ}
    (hd : DifferentiableOn ℂ f (closedBall 0 (1/2)))
    (hb : ∀ z ∈ sphere (0 : ℂ) (1/2), ‖f z‖ ≤ M) :
    ‖f 0 - ∑ i ∈ s, weight s x i * f (x i)‖ ≤ M / 7 ^ s.card := by sorry
end
end Coupon.CauchyGrid
namespace Coupon.GridWeights
open Finset CauchyGrid
noncomputable section
def point (m i : ℕ) : ℝ := ((m : ℝ) + i) / (32 * m)
def node (m i : ℕ) : ℂ := point m i
theorem node_inj {m : ℕ} (hm : 0 < m) : Function.Injective (node m) := by sorry
theorem point_bounds {m i : ℕ} (hm : 0 < m) (hi : i ∈ range (m+1)) :
    1/32 ≤ point m i ∧ point m i ≤ 1/16 := by sorry
theorem distance_prod {m i : ℕ} (hi : i ≤ m) :
    (∏ j ∈ (range (m+1)).erase i, |(i : ℝ) - j|) = i.factorial * ((m-i).factorial : ℝ) := by sorry
theorem weight_bound {m i : ℕ} (hm : 0 < m) (hi : i ∈ range (m+1)) :
    ‖weight (range (m+1)) (node m) i‖ ≤
      (2 * (m:ℝ))^m / m.factorial * m.choose i := by sorry
theorem total {m : ℕ} (hm : 0 < m) :
    (∑ i ∈ range (m+1), ‖weight (range (m+1)) (node m) i‖) ≤
      (4 * Real.exp 1)^m := by sorry
theorem at_origin {m : ℕ} (hm : 0 < m) {f : ℂ → ℂ} {M δ : ℝ}
    (hd : DifferentiableOn ℂ f (Metric.closedBall 0 (1/2)))
    (hb : ∀ z ∈ Metric.sphere (0 : ℂ) (1/2), ‖f z‖ ≤ M)
    (hδ : 0 ≤ δ) (small : ∀ i ∈ range (m+1), ‖f (node m i)‖ ≤ δ) :
    ‖f 0‖ ≤ M / 7^(m+1) + (4 * Real.exp 1)^m * δ := by sorry
theorem degree_bounds {n : ℝ} (hn : 8 ≤ n) :
    ∃ m : ℕ, 0 < m ∧ m+1 = ⌈3 * Real.log n⌉₊ ∧
    n^3 ≤ (7:ℝ)^(m+1) ∧ (4 * Real.exp 1)^m ≤ n^9 := by sorry
theorem detect {n : ℝ} (hn : 8 ≤ n) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (Metric.closedBall 0 (1/2)))
    (hb : ∀ z ∈ Metric.sphere (0 : ℂ) (1/2), ‖f z‖ ≤ 4*n)
    (h0 : 1 ≤ ‖f 0‖) :
    ∃ r : ℝ, 1/32 ≤ r ∧ r ≤ 1/16 ∧ 1/n^10 ≤ ‖f (r:ℂ)‖ := by sorry
end
end Coupon.GridWeights
namespace Coupon.LogContrast
open Metric
noncomputable section
def quotient := dslope (fun z : ℂ => Complex.log (1+z)) 0
theorem derivative (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (1/2)) :
    HasDerivAt (fun w : ℂ => Complex.log (1+w)) (1/(1+z)) z := by sorry
theorem at_zero : quotient 0 = 1 := by sorry
theorem regular : DifferentiableOn ℂ quotient (closedBall 0 (1/2)) := by sorry
theorem cancel (z : ℂ) : z * quotient z = Complex.log (1+z) := by sorry
theorem bound (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (1/2)) : ‖quotient z‖ ≤ 2 := by sorry
def series (k : ℕ) (l : List ℕ) (z : ℂ) :=
  (l.map fun i => z^(i-k) * quotient (z^i)).sum
theorem inside {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (1/2)) {i : ℕ} (hi : 0 < i) :
    z^i ∈ closedBall (0 : ℂ) (1/2) := by sorry
theorem series_regular (k : ℕ) (l : List ℕ) (hl : ∀ i ∈ l, 0 < i) :
    DifferentiableOn ℂ (series k l) (closedBall 0 (1/2)) := by sorry
theorem series_norm (k : ℕ) (l : List ℕ) (hl : ∀ i ∈ l, 0 < i)
    (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (1/2)) : ‖series k l z‖ ≤ 2 * l.length := by sorry
theorem series_zero {k : ℕ} (hk : 0 < k) (l : List ℕ) (hl : ∀ i ∈ l, k ≤ i) :
    series k l 0 = l.count k := by sorry
def factors (l : List ℕ) (r : ℝ) := (l.map fun j => 1 + r^j).prod
theorem factors_one (l : List ℕ) {r : ℝ} (hr : 0 ≤ r) : 1 ≤ factors l r := by sorry
theorem series_real (k : ℕ) (l : List ℕ) (hl : ∀ i ∈ l, k ≤ i)
    {r : ℝ} (hr : 0 < r) :
    (r:ℂ)^k * series k l (r:ℂ) = (Real.log (factors l r) : ℂ) := by sorry
theorem counts {a b : ℕ} (hne : a ≠ b) : 1 ≤ ‖(a:ℂ) - b‖ := by sorry
theorem detect {k n : ℕ} (hk : 0 < k) (hn : 8 ≤ n)
    (l r : List ℕ) (hl : ∀ i ∈ l, k ≤ i) (hr : ∀ i ∈ r, k ≤ i)
    (hl' : l.length ≤ n) (hr' : r.length ≤ n) (hne : l.count k ≠ r.count k) :
    ∃ w : ℝ, 1/32 ≤ w ∧ w ≤ 1/16 ∧
      w^k * (1/(n:ℝ)^10) ≤ |Real.log (factors l w) - Real.log (factors r w)| := by sorry
end
end Coupon.LogContrast
namespace Coupon.ContrastField
open LogContrast LogSwitch Real
noncomputable section
def tilt (w : ℝ) := log (1+(1-w)^2 / w)
theorem roots {w : ℝ} (hl : 1/32 ≤ w) (hh : w ≤ 1/16) :
    log 13 ≤ tilt w ∧ tilt w ≤ log 33 ∧ 0 < exp (tilt w)-1 ∧
    V (exp (tilt w)-1) = -w * U (exp (tilt w)-1) ∧
    exp (tilt w)-1 = U (exp (tilt w)-1)^2 * w := by sorry
theorem factor (u v w : ℝ) (h : v = -w*u) (l : List ℕ)
    (hl : ∀ i ∈ l, i%2 = 0) : F u v l = u^l.sum * factors l w := by sorry
theorem log_gap {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : |log a - log b| ≤ |a-b| := by sorry
def base (g : List ℕ) (k q : ℕ) (y : ℝ) :=
  coverProduct y g * y^k * (if q = 0 then 1 else cycle y q)
def extra (w : ℝ) (q : ℕ) := if q = 0 then 1 else 1+w^q
theorem base_eq (g : List ℕ) (m k : ℕ) (hs : 2*k ≤ m) (he : m%2 = 0)
    {w y : ℝ} (hy : 0 < y) (hv : V y = -w * U y) (hu : y = U y^2*w) :
    base g k (m-2*k) y = (coverProduct y g * U y^m) * w^k * extra w (m-2*k) := by sorry
theorem scale {w y : ℝ} (hy : 0 < y) (hw : 0 ≤ w) (hv : V y = -w * U y)
    (g : List ℕ) (hg : ∀ i ∈ g, i%2 = 0) (m : ℕ) :
    0 < coverProduct y g * U y^m := by sorry
theorem decompose {w y : ℝ} (hy : 0 < y) (hv : V y = -w * U y)
    (A g l : List ℕ) (pa : A.Perm (g++l)) (hl : ∀ i ∈ l, i%2 = 0) :
    coverProduct y A = (coverProduct y g * U y^l.sum) * factors l w := by sorry
theorem both {n k : ℕ} (hn : 8 ≤ n) (hk : 0 < k)
    (A B g l r : List ℕ) (pa : A.Perm (g++l)) (pb : B.Perm (g++r))
    (hg : ∀ i ∈ g, i%2 = 0) (hl : ∀ i ∈ l, k ≤ i ∧ i%2 = 0)
    (hr : ∀ i ∈ r, k ≤ i ∧ i%2 = 0) (hl' : l.length ≤ n) (hr' : r.length ≤ n)
    (hcount : l.count k ≠ r.count k) (he : r.sum = l.sum) (hs : 2*k ≤ l.sum)
    (hm : l.sum%2 = 0) :
    ∃ t : ℝ, log 13 ≤ t ∧ t ≤ log 33 ∧
      let y := exp t-1
      let C := base g k (l.sum-2*k) y
      let a := coverProduct y A
      let b := coverProduct y B
      0 < C ∧ 0 < a ∧ 0 < b ∧
      (1/32)^k * (1/(n:ℝ)^10) ≤ |log (a/b)| ∧
      1/(2*(n:ℝ)^10) ≤ |a-b|/C := by sorry
end
end Coupon.ContrastField
namespace Coupon.ContrastLists
open ContrastField LogSwitch Real
noncomputable section
def common (A B : List ℕ) := A.diff (A.diff B)
theorem split (A B : List ℕ) :
    A.Perm (common A B ++ A.diff B) ∧ B.Perm (common A B ++ B.diff A) := by sorry
theorem rest (A B : List ℕ) (k : ℕ) (ha : ∀ i ∈ A, i%2=0)
    (h : ∀ i < k, A.count i = B.count i) : ∀ i ∈ A.diff B, k ≤ i ∧ i%2=0 := by sorry
theorem length_bound (l : List ℕ) (k : ℕ) (hl : ∀ i ∈ l, k ≤ i ∧ i%2=0) :
    k*l.length ≤ l.sum ∧ l.sum%2=0 := by sorry
theorem size (l : List ℕ) (k : ℕ) (hl : ∀ i ∈ l, k ≤ i ∧ i%2=0)
    (h : l.sum < 2*k) : l = [] ∨ l = [l.sum] := by sorry
theorem detect {n k : ℕ} (hn : 8 ≤ n) (hk : 0 < k)
    (A B : List ℕ) (ha : ∀ i ∈ A, i%2=0) (hb : ∀ i ∈ B, i%2=0)
    (ea : A.sum = n) (eb : B.sum = n)
    (hc : ∀ i < k, A.count i = B.count i) (hne : A.count k ≠ B.count k) :
    ∃ t : ℝ, log 13 ≤ t ∧ t ≤ log 33 ∧
      let y := exp t-1
      let C := base (common A B) k ((A.diff B).sum-2*k) y
      let a := coverProduct y A
      let b := coverProduct y B
      0 < C ∧ 0 < a ∧ 0 < b ∧
      (1/32)^k * (1/(n:ℝ)^10) ≤ |log (a/b)| ∧
      1/(2*(n:ℝ)^10) ≤ |a-b|/C := by sorry
theorem short_scale {n : ℝ} (hn : 0 < n) (K : ℝ) {k : ℕ} (hk : k ≤ K * log n) :
    n ^ (-(10 + K * log 32)) ≤ (1/32)^k * (1/n^10) := by sorry
end
end Coupon.ContrastLists
