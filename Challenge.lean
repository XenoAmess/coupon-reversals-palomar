module
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.ContinuousMap.Weierstrass
@[expose] public section
namespace Coupon.DiskEstimates
open Complex Set Metric
open scoped ContDiff
noncomputable section
end
end Coupon.DiskEstimates
namespace Coupon.AtomStrip
noncomputable section
def atom (a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp z + Complex.log (1 + (a : ℂ) * Complex.exp (-Complex.exp z))
end
end Coupon.AtomStrip
namespace Coupon.LogConjugate
open scoped ComplexConjugate
noncomputable def F (A : List ℝ) (z : ℂ) : ℂ :=
  (A.map (fun a => AtomStrip.atom a z)).sum
end Coupon.LogConjugate
namespace Coupon.FamilyLog
open Metric DiskEstimates LogConjugate
noncomputable section
def floorD (u : ℝ) := min (1-Real.exp (-(u/4))) (1/2)
def amplitude (u : ℝ) := Real.exp 1 + (floorD u)⁻¹*3/u
def radius (u : ℝ) := min (u/32) (Real.exp 1)⁻¹
end
end Coupon.FamilyLog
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
namespace Coupon.CycleFactors
open Polynomial Real SaddleFamily
noncomputable def E (j : ℕ) : Polynomial ℝ :=
  (pair j).1.map (Nat.castRingHom ℝ)
noncomputable def angle (j k : ℕ) : ℝ := ((k:ℝ) * π + π/2) / (j:ℝ)
noncomputable def node (j k : ℕ) : ℝ := 2 * cos (angle j k) - 2
noncomputable def nodes (j : ℕ) := (Finset.range j).image (node j)
end Coupon.CycleFactors
namespace Coupon.FamilyFactors
open Real
end Coupon.FamilyFactors
namespace Coupon.QuantInverse
open Metric Filter Set
open scoped NNReal Topology
noncomputable section
def Controlled (f : ℂ → ℂ) (z₀ a : ℂ) (r : ℝ) : Prop :=
  ∀ z ∈ ball z₀ r, DifferentiableAt ℂ f z ∧ ‖deriv f z - a‖ ≤ ‖a‖ / 2
def linear (a : ℂ) : ℂ →L[ℂ] ℂ := a • ContinuousLinearMap.id ℂ ℂ
variable {f : ℂ → ℂ} {z₀ a : ℂ} {r : ℝ}
def rightInverse (ha : a ≠ 0) : (linear a).NonlinearRightInverse where
  toFun w := a⁻¹ * w
  nnNorm := ‖a⁻¹‖₊
  bound' w := (norm_mul a⁻¹ w).le
  right_inv' w := by
    change a * (a⁻¹ * w) = w
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
def halfNorm (a : ℂ) : ℝ≥0 := ⟨‖a‖ / 2, by positivity⟩
open scoped ComplexConjugate
def Branch (f g : ℂ → ℂ) (n x b R ρ : ℝ) : Prop :=
  AnalyticOnNhd ℂ g (ball (b:ℂ) ρ) ∧
  (∀ z ∈ ball (x:ℂ) R, f (conj z) = conj (f z)) ∧
  ∀ α ∈ ball (b:ℂ) ρ, g α ∈ ball (x:ℂ) R ∧ f (g α) = (n:ℂ)*α ∧
    ∀ z ∈ ball (x:ℂ) R, f z = (n:ℂ)*α → z = g α
def tube {ι : Type*} (b : ι → ℝ) (ε : ℝ) : Set ℂ := ⋃ i, ball (b i:ℂ) ε
end
end Coupon.QuantInverse
namespace Coupon.UniformSaddle
open Metric Set SaddleFamily DiskEstimates LogConjugate FamilyLog QuantInverse
open scoped ComplexConjugate
noncomputable section
def centers (a : ℝ) (i : Ici a) : ℝ := i.val
def size (a : ℝ) (i : Ici a) : ℝ := 1+i.val
def coef (u : ℝ) (j : ℕ) := (j.factorial:ℝ) * amplitude u * 2 / (1/32 : ℝ)^j
def Estimates (a u c δ : ℝ) (n : ℕ) (A : List ℝ) (x : Ici a → ℝ) (Z : ℂ → ℂ) :=
  AnalyticOnNhd ℂ Z (tube (centers a) (δ*c/2)) ∧
  ∀ i : Ici a, 1 ≤ size a i ∧ u ≤ Real.exp (x i) ∧ Real.exp (x i) ≤ 2*size a i ∧
    Z (centers a i) = (x i:ℂ) ∧
    ∀ α ∈ ball (centers a i:ℂ) (δ*c/2),
      Z α ∈ ball (x i:ℂ) (δ/size a i) ∧ deriv (F A) (Z α) = (n:ℂ)*α ∧
      (∀ z ∈ ball (x i:ℂ) (δ/size a i), deriv (F A) z = (n:ℂ)*α → z = Z α) ∧
      ‖Z α - (x i:ℂ)‖ ≤ 2*‖α-(centers a i:ℂ)‖ / (c*size a i) ∧
      |(Z α).im| ≤ 2*‖α-(centers a i:ℂ)‖ / (c*size a i) ∧
      HasDerivAt Z ((n:ℂ) / deriv (deriv (F A)) (Z α)) α ∧
      c*n*size a i/2 ≤ (deriv (deriv (F A)) (Z α)).re ∧
      ‖deriv (deriv (F A)) (Z α)‖ ≤ coef u 2*n*size a i
end
end Coupon.UniformSaddle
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
namespace Coupon.ConvexFamily
open Metric Set DiskEstimates LogConjugate FamilyLog QuantInverse UniformSaddle
open scoped ComplexConjugate
noncomputable section
def blend (w : ℝ) (A B : List ℝ) (z : ℂ) :=
  ((1-w : ℝ) : ℂ) * F A z + (w : ℂ) * F B z
def weightedN (w : ℝ) (A B : List ℝ) : ℝ :=
  (1-w) * A.length + w * B.length
def errorCoef (u : ℝ) (j : ℕ) :=
  (j.factorial * ((floorD u)⁻¹ * 3 * Real.exp 1) / radius u ^ j)
variable {w u x H : ℝ} {A B : List ℝ} {z : ℂ} {n : ℕ}
theorem mix_mono (hw : w ∈ Icc (0:ℝ) 1) {a b c d : ℝ} (ha : a ≤ c) (hb : b ≤ d) :
    (1-w)*a + w*b ≤ (1-w)*c + w*d := by sorry
theorem mix_lower (hw : w ∈ Icc (0:ℝ) 1) {a b c : ℝ} (ha : c ≤ a) (hb : c ≤ b) :
    c ≤ (1-w)*a + w*b := by sorry
theorem mix_upper (hw : w ∈ Icc (0:ℝ) 1) {a b c : ℝ} (ha : a ≤ c) (hb : b ≤ c) :
    (1-w)*a + w*b ≤ c := by sorry
theorem mix_norm (hw : w ∈ Icc (0:ℝ) 1) {a b : ℂ} {c d : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ d) :
    ‖((1-w:ℝ):ℂ)*a + (w:ℂ)*b‖ ≤ (1-w)*c + w*d := by sorry
theorem hol (w : ℝ) (ha : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) (hb : ∀ j ∈ B, -1 ≤ j ∧ j ≤ 3)
    (x : ℝ) : DifferentiableOn ℂ (blend w A B) (ball (x:ℂ) (1/16)) := by sorry
theorem mix_deriv (w : ℝ) (ha : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) (hb : ∀ j ∈ B, -1 ≤ j ∧ j ≤ 3)
    (hz : ‖z-x‖ < 1/16) (j : ℕ) :
    iteratedDeriv j (blend w A B) z =
      ((1-w:ℝ):ℂ) * iteratedDeriv j (F A) z + (w:ℂ) * iteratedDeriv j (F B) z := by sorry
theorem first (w : ℝ) (ha : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) (hb : ∀ j ∈ B, -1 ≤ j ∧ j ≤ 3)
    (hz : ‖z-x‖ < 1/16) :
    deriv (blend w A B) z =
      ((1-w:ℝ):ℂ) * deriv (F A) z + (w:ℂ) * deriv (F B) z := by sorry
theorem symmetry (w : ℝ) (ha : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3)
    (hb : ∀ j ∈ B, -1 ≤ j ∧ j ≤ 3) (hz : ‖z-x‖ < 1/16) :
    deriv (blend w A B) (conj z) = conj (deriv (blend w A B) z) := by sorry
theorem residual (hw : w ∈ Icc (0:ℝ) 1) {a b : ℂ} {K : ℝ}
    (ha : ‖a - (A.length:ℂ) * Complex.exp z‖ ≤ A.length * K)
    (hb : ‖b - (B.length:ℂ) * Complex.exp z‖ ≤ B.length * K) :
    ‖((1-w:ℝ):ℂ)*a + (w:ℂ)*b - (weightedN w A B:ℂ)*Complex.exp z‖ ≤ weightedN w A B * K := by sorry
theorem remainder (hw : w ∈ Icc (0:ℝ) 1) (hu : 0 < u) (hx : u ≤ Real.exp x)
    (ha : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) (hb : ∀ j ∈ B, -1 ≤ j ∧ j ≤ 3)
    (hz : ‖z-x‖ < 1/16) :
    ‖blend w A B z - (weightedN w A B:ℂ)*Complex.exp z‖ ≤
      weightedN w A B * (floorD u)⁻¹ * 3 * Real.exp (-(Complex.exp z).re) := by sorry
theorem asymptotic (hw : w ∈ Icc (0:ℝ) 1) (hu : 0 < u) (hx : u ≤ Real.exp x)
    (ha : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) (hb : ∀ j ∈ B, -1 ≤ j ∧ j ≤ 3)
    (hz : ‖z-x‖ < 1/32) (j : ℕ) :
    ‖iteratedDeriv j (blend w A B) z - (weightedN w A B:ℂ)*Complex.exp z‖ ≤
      errorCoef u j * weightedN w A B * Real.exp x ^ j * Real.exp (-(Complex.exp z).re) := by sorry
theorem majorant (hw : w ∈ Icc (0:ℝ) 1) (hu : 0 < u) (hx : u ≤ Real.exp x)
    (hx' : Real.exp x ≤ 2*H) (ha : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3)
    (hb : ∀ j ∈ B, -1 ≤ j ∧ j ≤ 3) (hla : A.length ≤ n) (hlb : B.length ≤ n)
    (hz : ‖z-x‖ < 1/32) (j : ℕ) :
    ‖iteratedDeriv j (blend w A B) z‖ ≤ coef u j * n * H := by sorry
structure Model (n : ℕ) where
  l : ℕ
  g : List ℕ
  even : SaddleFamily.even g
  size_eq : 2*l + g.sum = n
def params (P : Model n) := Classical.epsilon fun A : List ℝ =>
  A.length = P.l + P.g.sum ∧ (∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) ∧
  ∀ y : ℝ, y^P.l * LogSwitch.coverProduct y P.g = (A.map (fun a => y+1+a)).prod
def logReal (P : Model n) := SaddleFamily.field P.l P.g
def realBlend (w : ℝ) (P Q : Model n) (t : ℝ) :=
  (1-w) * logReal P t + w * logReal Q t
def mean (w : ℝ) (P Q : Model n) (t : ℝ) :=
  (1-w) * deriv (logReal P) t + w * deriv (logReal Q) t
theorem params_length (P : Model n) : (params P).length = n-P.l := by sorry
theorem params_bounds (P : Model n) : ∀ j ∈ params P, -1 ≤ j ∧ j ≤ 3 := by sorry
theorem params_product (P : Model n) (y : ℝ) :
    y^P.l * LogSwitch.coverProduct y P.g = ((params P).map (fun a => y+1+a)).prod := by sorry
theorem weighted_size (P Q : Model n) (w : ℝ) :
    weightedN w (params P) (params Q) =
      (1-w) * ((n:ℝ)-P.l) + w * ((n:ℝ)-Q.l) := by sorry
theorem weighted_bounds (P Q : Model n) (hw : w ∈ Icc (0:ℝ) 1) :
    (n:ℝ)/2 ≤ weightedN w (params P) (params Q) ∧ weightedN w (params P) (params Q) ≤ n := by sorry
theorem real_value (P : Model n) (t : ℝ) : F (params P) t = (logReal P t:ℂ) := by sorry
theorem blend_real (P Q : Model n) (w t : ℝ) :
    blend w (params P) (params Q) t = (realBlend w P Q t:ℂ) := by sorry
theorem log_deriv (P : Model n) (t : ℝ) :
    deriv (F (params P)) (t:ℂ) = ((deriv (logReal P) t:ℝ):ℂ) := by sorry
theorem log_second (P : Model n) (t : ℝ) :
    deriv (deriv (F (params P))) (t:ℂ) = ((deriv (deriv (logReal P)) t:ℝ):ℂ) := by sorry
theorem blend_deriv (P Q : Model n) (w t : ℝ) :
    deriv (blend w (params P) (params Q)) (t:ℂ) = (mean w P Q t:ℂ) := by sorry
theorem blend_second (P Q : Model n) (w t : ℝ) :
    (deriv (deriv (blend w (params P) (params Q))) (t:ℂ)).re =
      (1-w) * deriv (deriv (logReal P)) t + w * deriv (deriv (logReal Q)) t := by sorry
theorem real_deriv (P Q : Model n) (w : ℝ) : deriv (realBlend w P Q) = mean w P Q := by sorry
theorem mean_cont (P Q : Model n) (w : ℝ) : Continuous (mean w P Q) := by sorry
theorem model_strict (P : Model n) (hn : 0 < n) : StrictMono (deriv (logReal P)) := by sorry
theorem mean_strict (P Q : Model n) (hn : 0 < n) (hw : w ∈ Icc (0:ℝ) 1) :
    StrictMono (mean w P Q) := by sorry
theorem real_inj (P Q : Model n) (hn : 0 < n) (hw : w ∈ Icc (0:ℝ) 1) :
    InjOn (deriv (blend w (params P) (params Q))) {z | z.im = 0} := by sorry
theorem bracket (P Q : Model n) (hn : 0 < n) (hw : w ∈ Icc (0:ℝ) 1)
    {s t β : ℝ} (hs : deriv (logReal P) s = β) (ht : deriv (logReal Q) t = β) :
    ∃ y ∈ Icc (min s t) (max s t), mean w P Q y = β := by sorry
theorem model_curvature (P : Model n) (hn : 0 < n) (hu : 0 < u) (hx : u ≤ Real.exp x) :
    (n:ℝ)/2 * Real.exp x * VarianceLower.factor u ≤ deriv (deriv (logReal P)) x := by sorry
theorem curvature (P Q : Model n) (hn : 0 < n) (hw : w ∈ Icc (0:ℝ) 1)
    (hu : 0 < u) (hx : u ≤ Real.exp x) :
    (n:ℝ)/2 * Real.exp x * VarianceLower.factor u ≤
      (deriv (deriv (blend w (params P) (params Q))) (x:ℂ)).re := by sorry
theorem real_uniform {a : ℝ} (ha : 1/2 < a) :
    ∃ u c : ℝ, 0 < u ∧ 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ (P Q : Model n),
      ∀ w ∈ Icc (0:ℝ) 1, ∀ α : ℝ, a ≤ α →
      (∃! x, mean w P Q x = n * α) ∧
      ∀ x : ℝ, mean w P Q x = n * α →
        u * (1+α) ≤ Real.exp x ∧ Real.exp x ≤ 2*α ∧
        c*n*(1+α) ≤ (deriv (deriv (blend w (params P) (params Q))) (x:ℂ)).re := by sorry
theorem saddle_shift (hw : w ∈ Icc (0:ℝ) 1) (hu : 0 < u) (hx : u ≤ Real.exp x)
    (ha : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) (hb : ∀ j ∈ B, -1 ≤ j ∧ j ≤ 3)
    (hN : 0 < weightedN w A B) (hz : ‖z-x‖ < 1/32) {α : ℂ}
    (eq : deriv (blend w A B) z = (n:ℂ)*α) :
    ‖Complex.exp z - (n:ℂ)*α/(weightedN w A B:ℂ)‖ ≤
      errorCoef u 1 * Real.exp x * Real.exp (-(Complex.exp z).re) := by sorry
def Estimates (a u c δ w : ℝ) (P Q : Model n) (x : Ici a → ℝ) (Z : ℂ → ℂ) :=
  let L := blend w (params P) (params Q)
  let N := weightedN w (params P) (params Q)
  AnalyticOnNhd ℂ Z (tube (centers a) (δ*c/2)) ∧
  ∀ i : Ici a, 1 ≤ size a i ∧ u*size a i ≤ Real.exp (x i) ∧
    Real.exp (x i) ≤ 2*centers a i ∧
    mean w P Q (x i) = n * centers a i ∧ Z (centers a i) = (x i:ℂ) ∧
    ∀ α ∈ ball (centers a i:ℂ) (δ*c/2),
      Z α ∈ ball (x i:ℂ) (δ/size a i) ∧ deriv L (Z α) = (n:ℂ)*α ∧
      (∀ z ∈ ball (x i:ℂ) (δ/size a i), deriv L z = (n:ℂ)*α → z = Z α) ∧
      ‖Z α - (x i:ℂ)‖ ≤ 2*‖α-(centers a i:ℂ)‖ / (c*size a i) ∧
      |(Z α).im| ≤ 2*‖α-(centers a i:ℂ)‖ / (c*size a i) ∧
      HasDerivAt Z ((n:ℂ) / deriv (deriv L) (Z α)) α ∧
      c*n*size a i/2 ≤ (deriv (deriv L) (Z α)).re ∧
      ‖Complex.exp (Z α) - (n:ℂ)*α/(N:ℂ)‖ ≤
        errorCoef u 1 * Real.exp (x i) * Real.exp (-(Complex.exp (Z α)).re) ∧
      ∀ j : ℕ, ‖iteratedDeriv j L (Z α)‖ ≤ coef u j * n * size a i ∧
        ‖iteratedDeriv j L (Z α) - (N:ℂ)*Complex.exp (Z α)‖ ≤
          errorCoef u j * N * Real.exp (x i)^j * Real.exp (-(Complex.exp (Z α)).re)
theorem estimates {a c δ : ℝ} (hu : 0 < u) (hc : 0 < c) (hd : 0 < δ)
    (hr : δ ≤ 1/64) (hs : 2*coef u 3*δ ≤ c)
    (P Q : Model n) (hn : 0 < n) (hw : w ∈ Icc (0:ℝ) 1)
    (X : Ici a → ℝ) (sz : ∀ i, 1 ≤ size a i)
    (ht : ∀ i, u*size a i ≤ Real.exp (X i) ∧ Real.exp (X i) ≤ 2*centers a i)
    (eq : ∀ i, mean w P Q (X i) = n * centers a i)
    (lo : ∀ i, c*n*size a i ≤
      (deriv (deriv (blend w (params P) (params Q))) (X i)).re) :
    ∃ Z, Estimates a u c δ w P Q X Z := by sorry
theorem uniform {a : ℝ} (ha : 1/2 < a) :
    ∃ u c δ : ℝ, 0 < u ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1/64 ∧ 2 * coef u 3 * δ ≤ c ∧
      ∀ n : ℕ, 0 < n → ∀ P Q : Model n, ∀ w ∈ Icc (0:ℝ) 1,
      ∃ (X : Ici a → ℝ) (Z : ℂ → ℂ), Estimates a u c δ w P Q X Z := by sorry
theorem real_second (P Q : Model n) (w t : ℝ) :
    deriv (deriv (realBlend w P Q)) t =
      (deriv (deriv (blend w (params P) (params Q))) (t:ℂ)).re := by sorry
theorem errorCoef_pos (hu : 0 < u) (j : ℕ) : 0 < errorCoef u j := by sorry
theorem decay (hz : ‖z-x‖ < 1/32) :
    Real.exp x * Real.exp (-(Complex.exp z).re) ≤ 2 * Real.exp (-(Real.exp x)/4) := by sorry
theorem uniform_shift {a c δ ε : ℝ} (hu : 0 < u) (hd : 0 < δ) (hr : δ ≤ 1/64)
    (he : 0 < ε) :
    ∃ R : ℝ, ∀ (n : ℕ) (P Q : Model n) (w : ℝ) (X : Ici a → ℝ) (Z : ℂ → ℂ),
      Estimates a u c δ w P Q X Z →
      ∀ α ∈ tube (centers a) (δ*c/2), R ≤ α.re →
        ‖Complex.exp (Z α) - (n:ℂ)*α/(weightedN w (params P) (params Q):ℂ)‖ < ε := by sorry
theorem asymptotic_t (hw : w ∈ Icc (0:ℝ) 1) (hu : 0 < u) (hx : u ≤ Real.exp x)
    (ha : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) (hb : ∀ j ∈ B, -1 ≤ j ∧ j ≤ 3)
    (hz : ‖z-x‖ < 1/32) (j : ℕ) :
    ‖iteratedDeriv j (blend w A B) z - (weightedN w A B:ℂ)*Complex.exp z‖ ≤
      (2^j * errorCoef u j) * weightedN w A B * ‖Complex.exp z‖^j *
        Real.exp (-(Complex.exp z).re) := by sorry
theorem tube_bounds {a c δ : ℝ} (hu : 0 < u) (hc : 0 < c)
    {P Q : Model n} {X : Ici a → ℝ} {Z : ℂ → ℂ} (est : Estimates a u c δ w P Q X Z)
    {α : ℂ} (hα : α ∈ tube (centers a) (min (δ*c/2) (1/2))) :
    let L := blend w (params P) (params Q)
    1/2 ≤ 1+α.re ∧ c*n*(1+α.re)/4 ≤ (deriv (deriv L) (Z α)).re ∧
    (∀ j, ‖iteratedDeriv j L (Z α)‖ ≤ 2 * coef u j * n * (1+α.re)) ∧
    |(Z α).im| ≤ 4 * min (δ*c/2) (1/2) / (c * (1+α.re)) := by sorry
end
end Coupon.ConvexFamily
namespace Coupon.PaddingError
open Real Set
noncomputable section
def value (f g : ℝ → ℝ) (M d x : ℝ) := M*f x - d*x + g x
def score (f g : ℝ → ℝ) (M d x : ℝ) := M*deriv f x + deriv g x - d
def baseVar (f : ℝ → ℝ) (M x : ℝ) := M*deriv (deriv f) x
def variance (f g : ℝ → ℝ) (M x : ℝ) := baseVar f M x + deriv (deriv g) x
def twice (f : ℝ → ℝ) (x y : ℝ) : Prop :=
  ∀ t ∈ uIcc x y, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t
theorem mvt {F D : ℝ → ℝ} {x y : ℝ}
    (hd : ∀ t ∈ uIcc x y, HasDerivAt F (D t) t) :
    ∃ t ∈ uIcc x y, F y - F x = D t * (y-x) := by sorry
theorem value_deriv {f g : ℝ → ℝ} {M d x y : ℝ}
    (hf : twice f x y) (hg : twice g x y) (t : ℝ) (ht : t ∈ uIcc x y) :
    HasDerivAt (value f g M d) (score f g M d t) t := by sorry
theorem score_deriv {f g : ℝ → ℝ} {M d x y : ℝ}
    (hf : twice f x y) (hg : twice g x y) (t : ℝ) (ht : t ∈ uIcc x y) :
    HasDerivAt (score f g M d) (variance f g M t) t := by sorry
theorem residual {f g : ℝ → ℝ} {M b α d x w K₁ K₂ : ℝ}
    (hx : deriv f x = b*α) (hd : |d-M*b*α| ≤ K₁*w) (hg : |deriv g x| ≤ K₂*w) :
    |score f g M d x| ≤ (K₁+K₂)*w := by sorry
theorem base_variation {f : ℝ → ℝ} {x y M C R : ℝ}
    (hs : ∀ t ∈ uIcc x y, DifferentiableAt ℝ (deriv (deriv f)) t)
    (hb : ∀ t ∈ uIcc x y, |M*deriv (deriv (deriv f)) t| ≤ C*R) :
    |baseVar f M y - baseVar f M x| ≤ C*R*|y-x| := by sorry
theorem displacement {D V : ℝ → ℝ} {x y c R K w : ℝ}
    (hc : 0 < c) (hR : 0 < R)
    (hd : ∀ t ∈ uIcc x y, HasDerivAt D (V t) t)
    (hv : ∀ t ∈ uIcc x y, c*R ≤ V t)
    (hx : |D x| ≤ K*w) (hy : D y = 0) :
    |y-x| ≤ (K/c)*w/R := by sorry
theorem stationary_change {F D V : ℝ → ℝ} {x y c R K w : ℝ}
    (hc : 0 < c) (hR : 0 < R)
    (hf : ∀ t ∈ uIcc x y, HasDerivAt F (D t) t)
    (hd : ∀ t ∈ uIcc x y, HasDerivAt D (V t) t)
    (hv : ∀ t ∈ uIcc x y, c*R ≤ V t)
    (hx : |D x| ≤ K*w) (hy : D y = 0) :
    |F y - F x| ≤ (K^2/c)*w^2/R := by sorry
theorem log_distance {L u v : ℝ} (hL : 0 < L) (hu : L ≤ u) (hv : L ≤ v) :
    |Real.log v - Real.log u| ≤ |v-u|/L := by sorry
theorem log_relative {T ε : ℝ} (h : |T-1| ≤ ε) (he : ε ≤ 1/2) :
    0 < T ∧ |Real.log T| ≤ 2*ε := by sorry
theorem log_normalization {V J ε : ℝ} (hv : 0 < V)
    (h : |J * √(2*π*V) - 1| ≤ ε) (he : ε ≤ 1/2) :
    0 < J ∧ |Real.log J + (1/2)*Real.log (2*π*V)| ≤ 2*ε := by sorry
theorem base_lower {f g : ℝ → ℝ} {M x c C R w : ℝ}
    (hv : c*R ≤ variance f g M x) (hg : |deriv (deriv g) x| ≤ C*w)
    (hsmall : C*w ≤ c*R/2) : c*R/2 ≤ baseVar f M x := by sorry
theorem variance_change {f g : ℝ → ℝ} {M x y c C R w K : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hxy : |y-x| ≤ (K/c)*w/R)
    (hb : |baseVar f M y - baseVar f M x| ≤ C*R*|y-x|)
    (hg : |deriv (deriv g) y| ≤ C*w) :
    |variance f g M y - baseVar f M x| ≤ C*(1+K/c)*w := by sorry
theorem log_variance {u v c C K R w : ℝ}
    (hc : 0 < c) (hR : 0 < R) (hu : c*R/2 ≤ u) (hv : c*R ≤ v)
    (h : |v-u| ≤ C*(1+K/c)*w) :
    |(1/2)*Real.log (2*π*v) - (1/2)*Real.log (2*π*u)| ≤
      (C*(1+K/c)/c)*w/R := by sorry
def mainTerm (f g : ℝ → ℝ) (M d x : ℝ) :=
  value f g M d x - (1/2)*Real.log (2*π*baseVar f M x)
def budget (c C K : ℝ) : ℝ := K^2/c + C*(1+K/c)/c
theorem budget_nonneg {c C K : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    0 ≤ budget c C K := by sorry
theorem combine {A B U V J Q c C K R w ε : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K) (hR : 0 < R) (hw : 1 ≤ w)
    (hstationary : |B-A| ≤ (K^2/c)*w^2/R)
    (hvariance : |V-U| ≤ C*(1+K/c)*w) (hu : c*R/2 ≤ U) (hv : c*R ≤ V)
    (hrel : |J*√(2*π*V) - 1| ≤ ε) (herr : ε ≤ 1/2)
    (heq : Q = Real.exp B * J) :
    0 < J ∧ 0 < Q ∧
    |Real.log Q - (A - (1/2)*Real.log (2*π*U))| ≤ budget c C K * w^2/R + 2*ε := by sorry
theorem padding_of_residual {f g : ℝ → ℝ} {M d x y c C K R w ε J Q : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K) (hR : 0 < R) (hw : 1 ≤ w)
    (hf : twice f x y) (hg : twice g x y)
    (hx : |score f g M d x| ≤ K*w) (hy : score f g M d y = 0)
    (hv : ∀ t ∈ uIcc x y, c*R ≤ variance f g M t)
    (hb : |baseVar f M y - baseVar f M x| ≤ C*R*|y-x|)
    (hg₂ : ∀ t ∈ uIcc x y, |deriv (deriv g) t| ≤ C*w)
    (hsmall : C*w ≤ c*R/2)
    (hrel : |J*√(2*π*variance f g M y) - 1| ≤ ε) (herr : ε ≤ 1/2)
    (heq : Q = Real.exp (value f g M d y) * J) :
    |y-x| ≤ (K/c)*w/R ∧ 0 < J ∧ 0 < Q ∧
    |Real.log Q - mainTerm f g M d x| ≤ budget c C K * w^2/R + 2*ε := by sorry
theorem rescale {M R D L w : ℝ} (hm : 0 < M) (hmr : M ≤ R)
    (hD : 0 ≤ D) (hL : 0 ≤ L) :
    D*w^2/R + 2*(L/√R) ≤ D*w^2/M + 2*L/√M := by sorry
theorem padding_real {f g : ℝ → ℝ} {M b α d x y c C K₁ K₂ L w J Q : ℝ}
    (hM : 0 < M) (hb : 1 ≤ b) (hw : 1 ≤ w)
    (hc : 0 < c) (hC : 0 ≤ C) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hL : 0 ≤ L)
    (hf : twice f x y) (hg : twice g x y)
    (hx : deriv f x = b*α) (hd : |d-M*b*α| ≤ K₁*w) (hg₁ : |deriv g x| ≤ K₂*w)
    (hy : M*deriv f y + deriv g y = d)
    (hv : ∀ t ∈ uIcc x y, c*(M*b) ≤ variance f g M t)
    (hf₃ : ∀ t ∈ uIcc x y, DifferentiableAt ℝ (deriv (deriv f)) t)
    (h₃ : ∀ t ∈ uIcc x y, |M*deriv (deriv (deriv f)) t| ≤ C*(M*b))
    (hg₂ : ∀ t ∈ uIcc x y, |deriv (deriv g) t| ≤ C*w)
    (hsmall : C*w ≤ c*(M*b)/2)
    (hrel : |J*√(2*π*variance f g M y) - 1| ≤ L/√(M*b))
    (herr : L/√(M*b) ≤ 1/2)
    (heq : Q = Real.exp (value f g M d y) * J) :
    |y-x| ≤ ((K₁+K₂)/c)*w/(M*b) ∧ 0 < J ∧ 0 < Q ∧
    |Real.log Q - mainTerm f g M d x| ≤
      budget c C (K₁+K₂) * w^2/M + 2*L/√M := by sorry
open scoped ComplexConjugate
open ExactInterpolation
theorem axis_reflection {B : ℂ → ℂ} (hB : Differentiable ℂ B)
    (hr : ∀ t : ℝ, 0 < t → conj (B t) = B t) (z : ℂ) :
    B (conj z) = conj (B z) := by sorry
def padded (B U : ℂ → ℂ) (M : ℕ) (t : ℂ) := B t ^ M * U t
def axisLog (B : ℂ → ℂ) (f : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, B (Real.exp t) = ((Real.exp (f t) : ℝ) : ℂ)
def normalized (P : ℂ → ℂ) (N d : ℕ) (y : ℝ) :=
  IB P P N ((d : ℝ)/N) (Real.exp y)
theorem padded_axis {B U : ℂ → ℂ} {f g : ℝ → ℝ} (hf : axisLog B f) (hg : axisLog U g)
    (M : ℕ) (y : ℝ) :
    padded B U M (Real.exp y) = ((Real.exp (M*f y + g y) : ℝ) : ℂ) := by sorry
theorem iterated_conj {P : ℂ → ℂ} (hp : ∀ z, P (conj z) = conj (P z)) (d : ℕ) :
    conj ∘ iteratedDeriv d P ∘ conj = iteratedDeriv d P := by sorry
theorem padded_coeff_real {B U : ℂ → ℂ}
    (hb : ∀ z, B (conj z) = conj (B z)) (hu : ∀ z, U (conj z) = conj (U z)) (M d : ℕ) :
    (coeff (padded B U M) d).im = 0 := by sorry
theorem extract_padded {B U : ℂ → ℂ} {f g : ℝ → ℝ}
    (hB : Differentiable ℂ B) (hU : Differentiable ℂ U)
    (hf : axisLog B f) (hg : axisLog U g)
    {N : ℕ} (hn : 0 < N) (M d : ℕ) (y : ℝ) :
    coeff (padded B U M) d =
      (Real.exp (value f g M d y) : ℂ) * normalized (padded B U M) N d y := by sorry
theorem reflection_of_axis {B : ℂ → ℂ} {f : ℝ → ℝ} (hB : Differentiable ℂ B)
    (hf : axisLog B f) (z : ℂ) : B (conj z) = conj (B z) := by sorry
theorem real_relative {J : ℂ} {V ε : ℝ}
    (h : ‖J * (√(2*π*V) : ℂ) - 1‖ ≤ ε) :
    |J.re * √(2*π*V) - 1| ≤ ε := by sorry
end
end Coupon.PaddingError
namespace Coupon.DensityWindow
open Real Filter Asymptotics
open scoped Topology
theorem density_error {M b m N d α D K : ℝ} (hm : 0 ≤ m) (hn : 0 < N)
    (hN : N = M*b+m) (ha : 0 ≤ α) (hD : α ≤ D)
    (hd : |d-M*b*α| ≤ K*(m+1)) :
    |d/N-α| ≤ (K+D)*(m+1)/N := by sorry
theorem density {a₀ a α D m M b N K d : ℝ}
    (ha₀ : 1/2 < a₀) (ha : a₀ < a) (hα : a ≤ α) (hD : α ≤ D)
    (hm : 0 ≤ m) (hM : 1 ≤ M) (hb : 1 ≤ b) (hN : N = M*b+m)
    (hK : 0 ≤ K) (hd : |d-M*b*α| ≤ K*(m+1))
    (hsmall : (K+D)*(m+1) ≤ min 1 (a-a₀)*M) :
    a₀ ≤ d/N ∧ d/N ≤ D+1 := by sorry
theorem relative_small {M b L : ℝ} (hM : 0 < M) (hb : 1 ≤ b) (hL : 0 ≤ L)
    (hs : (2*L)^2 ≤ M) : L / √(M*b) ≤ 1/2 := by sorry
variable {ι : Type*} {l : Filter ι} {M m : ι → ℝ}
theorem relative_scale (hM : Tendsto M l atTop)
    (hm : m =o[l] (fun i => √(M i))) :
    Tendsto (fun i => (m i+1)/√(M i)) l (𝓝 0) := by sorry
theorem linear_scale (hM : Tendsto M l atTop)
    (hm : m =o[l] (fun i => √(M i))) :
    Tendsto (fun i => (m i+1)/M i) l (𝓝 0) := by sorry
theorem quadratic_scale (hM : Tendsto M l atTop)
    (hm : m =o[l] (fun i => √(M i))) :
    Tendsto (fun i => (m i+1)^2/M i) l (𝓝 0) := by sorry
theorem padding_error_tends_to_zero (hM : Tendsto M l atTop)
    (hm : m =o[l] (fun i => √(M i))) (A L : ℝ) :
    Tendsto (fun i => A*(m i+1)^2/M i + 2*L/√(M i)) l (𝓝 0) := by sorry
theorem eventually_linear (hM : Tendsto M l atTop)
    (hm : m =o[l] (fun i => √(M i))) (A : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, A*(m i+1) ≤ η*M i := by sorry
theorem thresholds (hM : Tendsto M l atTop) (hm : m =o[l] (fun i => √(M i)))
    {a₀ a c b L : ℝ} (ha : a₀ < a) (hc : 0 < c) (hb : 1 ≤ b) (hL : 0 ≤ L)
    (K D C : ℝ) :
    ∀ᶠ i in l, 1 ≤ M i ∧
      (K+D)*(m i+1) ≤ min 1 (a-a₀)*M i ∧
      C*(m i+1) ≤ c*(M i*b)/2 ∧ L/√(M i*b) ≤ 1/2 := by sorry
theorem eventual_window (hM : Tendsto M l atTop) (hm : m =o[l] (fun i => √(M i)))
    (hm₀ : ∀ᶠ i in l, 0 ≤ m i)
    {a₀ a c b L K : ℝ} (ha₀ : 1/2 < a₀) (ha : a₀ < a) (hc : 0 < c)
    (hb : 1 ≤ b) (hL : 0 ≤ L) (hK : 0 ≤ K) (D C : ℝ) :
    ∀ᶠ i in l, 1 ≤ M i ∧ C*(m i+1) ≤ c*(M i*b)/2 ∧ L/√(M i*b) ≤ 1/2 ∧
      ∀ α d : ℝ, a ≤ α → α ≤ D → |d-M i*b*α| ≤ K*(m i+1) →
        a₀ ≤ d/(M i*b+m i) ∧ d/(M i*b+m i) ≤ D+1 := by sorry
end Coupon.DensityWindow
