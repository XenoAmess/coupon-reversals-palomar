module
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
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
namespace Coupon.LocalGaussian
open Set MeasureTheory
noncomputable def quad (b : ℂ) (θ : ℝ) : ℂ := -b * (θ : ℂ)^2 / 2
end Coupon.LocalGaussian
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
namespace Coupon.AtomStrip
noncomputable section
def atom (a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp z + Complex.log (1 + (a : ℂ) * Complex.exp (-Complex.exp z))
end
end Coupon.AtomStrip
namespace Coupon.DiskEstimates
open Complex Set Metric
open scoped ContDiff
noncomputable section
end
end Coupon.DiskEstimates
namespace Coupon.CubicTaylor
open Complex Metric Set LocalGaussian
noncomputable def phase (f : ℂ → ℂ) (z : ℂ) (θ : ℝ) : ℂ :=
  f (z + I*θ) - f z - deriv f z*(I*θ)
end Coupon.CubicTaylor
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
namespace Coupon.UniformSaddle
open Metric Set SaddleFamily DiskEstimates LogConjugate FamilyLog QuantInverse
open scoped ComplexConjugate
noncomputable section
def centers (a : ℝ) (i : Ici a) : ℝ := i.val
def size (a : ℝ) (i : Ici a) : ℝ := 1+i.val
def coef (u : ℝ) (j : ℕ) := (j.factorial:ℝ) * amplitude u * 2 / (1/32 : ℝ)^j
theorem coef_pos {u : ℝ} (hu : 0 < u) (j : ℕ) : 0 < coef u j := by sorry
theorem majorant {u x H : ℝ} (hu : 0 < u) (hx : u ≤ Real.exp x)
    (hx' : Real.exp x ≤ 2*H) (A : List ℝ) (ha : ∀ a ∈ A, -1 ≤ a ∧ a ≤ 3)
    {n : ℕ} (hn : A.length ≤ n) {z : ℂ} (hz : ‖z-x‖ < 1/32) (j : ℕ) :
    ‖iteratedDeriv j (F A) z‖ ≤ coef u j*n*H := by sorry
theorem unique_real (l : ℕ) (g : List ℕ) (hg : even g) (n : ℕ)
    (hn : 0 < n) (he : 2*l+g.sum=n) (A : List ℝ)
    (ha : ∀ a ∈ A, -1 ≤ a ∧ a ≤ 3)
    (h : ∀ y : ℝ, F A y = (field l g y:ℂ)) :
    InjOn (deriv (F A)) {z | z.im = 0} := by sorry
theorem tiny {H δ : ℝ} (hH : 1 ≤ H) (hd : 0 < δ) (hr : δ ≤ 1/64) :
    δ/H ≤ 1/64 := by sorry
theorem inner {x H δ : ℝ} (hH : 1 ≤ H) (hd : 0 < δ) (hr : δ ≤ 1/64)
    {z : ℂ} (hz : z ∈ ball (x:ℂ) (δ/H)) : ‖z-x‖ < 1/32 := by sorry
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
theorem estimates {a u c δ : ℝ} (hu : 0 < u) (hc : 0 < c)
    (hd : 0 < δ) (hr : δ ≤ 1/64) (hs : 2*coef u 3*δ ≤ c)
    {n : ℕ} (hn : 0 < n) (A : List ℝ) (ha : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) (hl : A.length ≤ n)
    (x : Ici a → ℝ) (ht : ∀ i, u ≤ Real.exp (x i) ∧ Real.exp (x i) ≤ 2*size a i)
    (sz : ∀ i, 1 ≤ size a i)
    (eq : ∀ i, deriv (F A) (x i) = (n:ℂ)*(centers a i:ℂ))
    (lo : ∀ i, c*n*size a i ≤ (deriv (deriv (F A)) (x i)).re)
    (inj : InjOn (deriv (F A)) {z | z.im = 0}) :
    ∃ Z, Estimates a u c δ n A x Z := by sorry
theorem uniform {a : ℝ} (ha : 1/2 < a) :
    ∃ u c δ : ℝ, 0 < u ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1/64 ∧ 2 * coef u 3 * δ ≤ c ∧
    ∀ (l : ℕ) (g : List ℕ), even g → ∀ n : ℕ, 0 < n → 2*l + g.sum = n →
    ∃ (A : List ℝ) (x : Ici a → ℝ) (Z : ℂ → ℂ),
      A.length = n-l ∧ (∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) ∧
      (∀ y : ℝ, y^l * LogSwitch.coverProduct y g = (A.map (fun j => y+1+j)).prod) ∧
      (∀ y : ℝ, F A y = (field l g y:ℂ)) ∧
      (∀ i, deriv (field l g) (x i) = n * centers a i ∧
        u * size a i ≤ Real.exp (x i)) ∧
      Estimates a u c δ n A x Z := by sorry
end
end Coupon.UniformSaddle
namespace Coupon.GaussianTail
open Set MeasureTheory LocalGaussian
noncomputable def gauss (b : ℂ) (x : ℝ) := Complex.exp (quad b x)
theorem gauss_eq (b : ℂ) (x : ℝ) :
    gauss b x = Complex.exp (-(b/2) * (x : ℂ)^2) := by sorry
theorem half_re {b : ℂ} (hb : 0 < b.re) : 0 < (b/2).re := by sorry
theorem integrable {b : ℂ} (hb : 0 < b.re) : Integrable (gauss b) := by sorry
theorem whole {b : ℂ} (hb : 0 < b.re) :
    (∫ x : ℝ, gauss b x) = ((Real.pi : ℂ) / (b/2))^(1/2 : ℂ) := by sorry
theorem twice_half {b : ℂ} (hb : 0 < b.re) :
    (∫ x : ℝ, gauss b x) = 2 * ∫ x : ℝ in Ioi 0, gauss b x := by sorry
theorem symmetric_window (b : ℂ) (δ : ℝ) :
    (∫ x : ℝ in -δ..δ, gauss b x) = 2 * ∫ x : ℝ in 0..δ, gauss b x := by sorry
theorem tail_eq {b : ℂ} {δ : ℝ} (hb : 0 < b.re) (hd : 0 ≤ δ) :
    (∫ x : ℝ in -δ..δ, gauss b x) - (∫ x : ℝ, gauss b x) =
      -(2 * ∫ x : ℝ in Ioi δ, gauss b x) := by sorry
theorem tangent {b : ℂ} {a : ℝ} (ha : 0 < a) (hb : a ≤ b.re) (x δ : ℝ) :
    ‖gauss b x‖ ≤ Real.exp (a*δ^2/2) * Real.exp (-(a*δ)*x) := by sorry
theorem one_tail {b : ℂ} {a δ : ℝ} (ha : 0 < a) (hb : a ≤ b.re) (hd : 0 < δ) :
    ‖∫ x : ℝ in Ioi δ, gauss b x‖ ≤ 1/(a*δ) * Real.exp (-a*δ^2/2) := by sorry
theorem truncation {b : ℂ} {c R δ : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hd : 0 < δ) (hb : c*R ≤ b.re) :
    ‖(∫ x : ℝ in -δ..δ, gauss b x) - (∫ x : ℝ, gauss b x)‖ ≤
      2 / (δ*c*R) * Real.exp (-(c*R)*δ^2/2) := by sorry
theorem principal_normalization {b : ℂ} (hb : 0 < b.re) :
    ((Real.pi : ℂ) / (b/2))^(1/2 : ℂ) / (2*(Real.pi : ℂ)) =
      1 / ((2*(Real.pi : ℂ)*b)^(1/2 : ℂ)) := by sorry
theorem normalized_whole {b : ℂ} (hb : 0 < b.re) :
    (∫ x : ℝ, gauss b x) / (2 * (Real.pi : ℂ)) =
      1 / ((2*(Real.pi : ℂ)*b)^(1/2 : ℂ)) := by sorry
theorem normalized_truncation {b : ℂ} {c R δ : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hd : 0 < δ) (hb : c*R ≤ b.re) :
    ‖(∫ x : ℝ in -δ..δ, Complex.exp (quad b x)) / (2 * (Real.pi : ℂ)) -
      1 / ((2*(Real.pi : ℂ)*b)^(1/2 : ℂ))‖ ≤
      1 / (Real.pi*δ*c*R) * Real.exp (-(c*R)*δ^2/2) := by sorry
theorem central_arc {f : ℂ → ℂ} {z : ℂ} {c C R δ r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball z r))
    (hc : 0 < c) (hC : 0 ≤ C) (hR : 0 < R) (hd : 0 < δ) (hr : δ < r)
    (hb : c*R ≤ (deriv (deriv f) z).re) (hs : C*δ ≤ c/4)
    (h₃ : ∀ w ∈ Metric.closedBall z δ, ‖deriv (deriv (deriv f)) w‖ ≤ C*R) :
    ‖(∫ θ : ℝ in -δ..δ, Complex.exp (CubicTaylor.phase f z θ)) / (2 * (Real.pi : ℂ)) -
      1 / ((2*(Real.pi : ℂ)*deriv (deriv f) z)^(1/2 : ℂ))‖ ≤
      (16*C/(c^2*R))/(2*Real.pi) +
      1 / (Real.pi*δ*c*R) * Real.exp (-(c*R)*δ^2/2) := by sorry
end Coupon.GaussianTail
namespace Coupon.ContourAnalytic
open Set Filter Metric MeasureTheory Complex Real
open scoped Topology Interval
noncomputable section
theorem integral_hasDerivAt {U : Set ℂ} (hU : IsOpen U) {F D : ℂ → ℝ → ℂ}
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ univ))
    (hD : ContinuousOn (Function.uncurry D) (U ×ˢ univ))
    (hd : ∀ α ∈ U, ∀ θ : ℝ, HasDerivAt (fun z => F z θ) (D α θ) α)
    (a b : ℝ) {α : ℂ} (hα : α ∈ U) :
    IntervalIntegrable (D α) volume a b ∧
    HasDerivAt (fun z => ∫ θ in a..b, F z θ) (∫ θ in a..b, D α θ) α := by sorry
def rotation (θ : ℝ) : ℂ := Complex.exp ((θ:ℂ) * I)
def phase (n : ℕ) (α : ℂ) (θ : ℝ) : ℂ :=
  Complex.exp (-((n:ℂ)*α) * ((θ:ℂ)*I))
def integrand (B P t : ℂ → ℂ) (n : ℕ) (α : ℂ) (θ : ℝ) : ℂ :=
  P (t α * rotation θ) / B (t α) * phase n α θ
def integrandDeriv (B P t : ℂ → ℂ) (n : ℕ) (α : ℂ) (θ : ℝ) : ℂ :=
  (deriv P (t α * rotation θ) * (deriv t α * rotation θ) * B (t α) -
    P (t α * rotation θ) * (deriv B (t α) * deriv t α)) / B (t α)^2 *
      phase n α θ +
    P (t α * rotation θ) / B (t α) * (phase n α θ * (-(n:ℂ)*((θ:ℂ)*I)))
def IB (B P : ℂ → ℂ) (n : ℕ) (t : ℂ → ℂ) (α : ℂ) : ℂ :=
  1 / (2 * (π : ℂ)) * ∫ θ : ℝ in -π..π, integrand B P t n α θ
variable {U : Set ℂ} {B P t : ℂ → ℂ}
theorem phase_deriv (n : ℕ) (α : ℂ) (θ : ℝ) :
    HasDerivAt (fun z => phase n z θ) (phase n α θ * (-(n:ℂ)*((θ:ℂ)*I))) α := by sorry
theorem integrand_deriv (hB : Differentiable ℂ B) (hP : Differentiable ℂ P)
    {α : ℂ} (ht : DifferentiableAt ℂ t α) (nz : B (t α) ≠ 0) (n : ℕ) (θ : ℝ) :
    HasDerivAt (fun z => integrand B P t n z θ) (integrandDeriv B P t n α θ) α := by sorry
theorem joint_continuity (hU : IsOpen U) (hB : Differentiable ℂ B) (hP : Differentiable ℂ P)
    (ht : DifferentiableOn ℂ t U) (nz : ∀ α ∈ U, B (t α) ≠ 0) (n : ℕ) :
    ContinuousOn (Function.uncurry (integrand B P t n)) (U ×ˢ univ) ∧
    ContinuousOn (Function.uncurry (integrandDeriv B P t n)) (U ×ˢ univ) := by sorry
theorem contour_deriv (hU : IsOpen U) (hB : Differentiable ℂ B) (hP : Differentiable ℂ P)
    (ht : DifferentiableOn ℂ t U) (nz : ∀ α ∈ U, B (t α) ≠ 0) (n : ℕ)
    {α : ℂ} (hα : α ∈ U) :
    HasDerivAt (fun z => ∫ θ in -π..π, integrand B P t n z θ)
      (∫ θ in -π..π, integrandDeriv B P t n α θ) α := by sorry
theorem IB_deriv (hU : IsOpen U) (hB : Differentiable ℂ B) (hP : Differentiable ℂ P)
    (ht : DifferentiableOn ℂ t U) (nz : ∀ α ∈ U, B (t α) ≠ 0) (n : ℕ)
    {α : ℂ} (hα : α ∈ U) :
    HasDerivAt (IB B P n t)
      (1 / (2 * (π : ℂ)) * ∫ θ in -π..π, integrandDeriv B P t n α θ) α := by sorry
theorem contour_analytic (hU : IsOpen U) (hB : Differentiable ℂ B) (hP : Differentiable ℂ P)
    (ht : DifferentiableOn ℂ t U) (nz : ∀ α ∈ U, B (t α) ≠ 0) (n : ℕ) :
    AnalyticOnNhd ℂ (fun α : ℂ => ∫ θ : ℝ in -π..π,
      P (t α * Complex.exp (I * (θ:ℂ))) / B (t α) *
        Complex.exp (-I * (n:ℂ) * α * (θ:ℂ))) U := by sorry
theorem IB_analytic (hU : IsOpen U) (hB : Differentiable ℂ B) (hP : Differentiable ℂ P)
    (ht : DifferentiableOn ℂ t U) (nz : ∀ α ∈ U, B (t α) ≠ 0) (n : ℕ) :
    AnalyticOnNhd ℂ (IB B P n t) U := by sorry
theorem IB_real (B P : ℂ → ℂ) (n : ℕ) {α r : ℝ} (hr : t (α:ℂ) = (r:ℂ)) :
    IB B P n t (α:ℂ) = ExactInterpolation.IB B P n α r := by sorry
theorem IB_extract (B : ℂ → ℂ) (hP : Differentiable ℂ P) (n d : ℕ)
    {α r : ℝ} (hd : (n:ℝ) * α = d) (hr : 0 < r) (ht : t (α:ℂ) = (r:ℂ))
    (nz : B (r:ℂ) ≠ 0) :
    IB B P n t (α:ℂ) = (r:ℂ)^d * ExactInterpolation.coeff P d / B (r:ℂ) := by sorry
theorem IB_ratio (hB : Differentiable ℂ B) (hP : Differentiable ℂ P) (n d : ℕ)
    {α r : ℝ} (hd : (n:ℝ) * α = d) (hr : 0 < r) (ht : t (α:ℂ) = (r:ℂ))
    (nz : B (r:ℂ) ≠ 0) (hc : ExactInterpolation.coeff B d ≠ 0) :
    IB B P n t (α:ℂ) / IB B B n t (α:ℂ) =
      ExactInterpolation.coeff P d / ExactInterpolation.coeff B d := by sorry
theorem saddle_IB {Z : ℂ → ℂ} (hU : IsOpen U)
    (hB : Differentiable ℂ B) (hP : Differentiable ℂ P)
    (hZ : AnalyticOnNhd ℂ Z U)
    (nz : ∀ α ∈ U, B (Complex.exp (Z α)) ≠ 0) (n : ℕ) :
    AnalyticOnNhd ℂ (IB B P n (fun α => Complex.exp (Z α))) U := by sorry
open scoped ComplexConjugate
theorem IB_conj (hB : ∀ z, B (conj z) = conj (B z)) (hP : ∀ z, P (conj z) = conj (P z))
    (hc : Continuous P) (n : ℕ) {α r : ℝ} (ht : t (α:ℂ) = (r:ℂ)) :
    conj (IB B P n t (α:ℂ)) = IB B P n t (α:ℂ) := by sorry
theorem slit_of_relative {v q : ℂ} (hq : 0 ≤ q.re) (error : ‖v*q-1‖ < 1) :
    v ∈ Complex.slitPlane := by sorry
theorem positive_of_relative (hB : ∀ z, B (conj z) = conj (B z)) (hc : Continuous B)
    (n : ℕ) {α r : ℝ} (ht : t (α:ℂ) = (r:ℂ))
    {q : ℂ} (hq : 0 ≤ q.re) (error : ‖IB B B n t (α:ℂ)*q-1‖ < 1) :
    0 < (IB B B n t (α:ℂ)).re := by sorry
def principalRoot (v : ℂ) : ℂ := v ^ ((1:ℂ)/2)
theorem root_sq (v : ℂ) : principalRoot v ^ 2 = v := by sorry
theorem root_nonneg (v : ℂ) : 0 ≤ (principalRoot v).re := by sorry
def gaussian (ψ Z : ℂ → ℂ) (α : ℂ) :=
  principalRoot (2 * (π:ℂ) * deriv (deriv ψ) (Z α))
def LB (B ψ Z : ℂ → ℂ) (n : ℕ) (α : ℂ) :=
  ψ (Z α) - (n:ℂ)*α*Z α + Complex.log (IB B B n (Complex.exp ∘ Z) α)
variable {ψ Z : ℂ → ℂ}
theorem saddle_log (hU : IsOpen U) (hB : Differentiable ℂ B)
    (hP : Differentiable ℂ P) (hZ : AnalyticOnNhd ℂ Z U)
    (hψ : ∀ α ∈ U, AnalyticAt ℂ ψ (Z α))
    (branch : ∀ α ∈ U, Complex.exp (ψ (Z α)) = B (Complex.exp (Z α))) (n : ℕ)
    (error : ∀ α ∈ U, ‖IB B B n (Complex.exp ∘ Z) α * gaussian ψ Z α - 1‖ < 1) :
    AnalyticOnNhd ℂ (IB B P n (Complex.exp ∘ Z)) U ∧
    AnalyticOnNhd ℂ (LB B ψ Z n) U ∧
    AnalyticOnNhd ℂ (fun α => IB B P n (Complex.exp ∘ Z) α /
      IB B B n (Complex.exp ∘ Z) α) U := by sorry
theorem saddle_radius_real {α z : ℝ} (hz : Z (α:ℂ) = (z:ℂ)) :
    (Complex.exp ∘ Z) (α:ℂ) = (Real.exp z:ℂ) := by sorry
theorem LB_real (hB : Differentiable ℂ B)
    (symm : ∀ z, B (conj z) = conj (B z)) (n : ℕ) {α z : ℝ}
    (hz : Z (α:ℂ) = (z:ℂ)) (hb : ψ (z:ℂ) = (ExactInterpolation.psi B z : ℂ))
    (error : ‖IB B B n (Complex.exp ∘ Z) (α:ℂ) * gaussian ψ Z (α:ℂ) - 1‖ < 1) :
    LB B ψ Z n (α:ℂ) = (ExactInterpolation.LB B n α z : ℂ) := by sorry
theorem saddle_interpolation (hB : Differentiable ℂ B) (hP : Differentiable ℂ P)
    (symm : ∀ z, B (conj z) = conj (B z)) (n d : ℕ) (hn : 0 < n) {z b : ℝ}
    (hz : Z (((d:ℝ)/n:ℝ):ℂ) = (z:ℂ)) (hb : 0 < b) (eb : B (Real.exp z) = (b:ℂ))
    (branch : ψ (z:ℂ) = (ExactInterpolation.psi B z : ℂ))
    (error : ‖IB B B n (Complex.exp ∘ Z) (((d:ℝ)/n:ℝ):ℂ) *
      gaussian ψ Z (((d:ℝ)/n:ℝ):ℂ) - 1‖ < 1) :
    let α := (((d:ℝ)/n:ℝ):ℂ)
    0 < (ExactInterpolation.coeff B d).re ∧ (ExactInterpolation.coeff B d).im = 0 ∧
    LB B ψ Z n α = (Real.log (ExactInterpolation.coeff B d).re : ℂ) ∧
    IB B P n (Complex.exp ∘ Z) α / IB B B n (Complex.exp ∘ Z) α =
      ExactInterpolation.coeff P d / ExactInterpolation.coeff B d := by sorry
end
end Coupon.ContourAnalytic
namespace Coupon.SaddleArcs
open Metric Set QuantInverse UniformSaddle LogConjugate ContourAnalytic
open scoped Interval
noncomputable section
def B (A : List ℝ) (w : ℂ) := (A.map fun a : ℝ => Complex.exp w + (a:ℂ)).prod
theorem entire (A : List ℝ) : Differentiable ℂ (B A) := by sorry
theorem exponential (A : List ℝ) (hA : ∀ a ∈ A, -1 ≤ a ∧ a ≤ 3) (x : ℝ) {z : ℂ}
    (hz : ‖z-(x:ℂ)‖ < 1/16) : B A (Complex.exp z) = Complex.exp (F A z) := by sorry
theorem analytic {a u c δ : ℝ} (hd : 0 < δ) (hr : δ ≤ 1/64) {n : ℕ}
    {A : List ℝ} (hA : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3)
    {x : Ici a → ℝ} {Z : ℂ → ℂ} (h : Estimates a u c δ n A x Z)
    {P : ℂ → ℂ} (hP : Differentiable ℂ P) :
    AnalyticOnNhd ℂ (IB (B A) P n (fun α => Complex.exp (Z α))) (tube (centers a) (δ*c/2)) := by sorry
theorem near {x : ℝ} {z w : ℂ} (hz : ‖z-(x:ℂ)‖ < 1/64)
    (hw : w ∈ ball z (1/64)) : ‖w-(x:ℂ)‖ < 1/32 := by sorry
theorem exact_phase (A : List ℝ) (hA : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3)
    {x : ℝ} {n : ℕ} {Z : ℂ → ℂ} {α : ℂ} (hz : ‖Z α-(x:ℂ)‖ < 1/64)
    (eq : deriv (F A) (Z α) = (n:ℂ)*α) (θ : ℝ) (ht : |θ| < 1/64) :
    integrand (B A) (B A) (fun β => Complex.exp (Z β)) n α θ =
    Complex.exp (CubicTaylor.phase (F A) (Z α) θ) := by sorry
theorem central {a u c δ : ℝ} (hu : 0 < u) (hc : 0 < c)
    (hd : 0 < δ) (hr : δ ≤ 1/64) (hs : 2 * coef u 3 * δ ≤ c)
    {n : ℕ} (hn : 0 < n) {A : List ℝ} (hA : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3)
    (hl : A.length ≤ n) {x : Ici a → ℝ} {Z : ℂ → ℂ} (h : Estimates a u c δ n A x Z)
    (i : Ici a) {α : ℂ} (hα : α ∈ ball (centers a i:ℂ) (δ*c/2)) :
    let D := δ / size a i / 4
    let R := (n:ℝ) * size a i
    ‖(∫ θ in -D..D, integrand (B A) (B A) (fun β => Complex.exp (Z β)) n α θ)
        / (2 * (Real.pi : ℂ)) -
      1 / ((2*(Real.pi : ℂ)*deriv (deriv (F A)) (Z α))^(1/2 : ℂ))‖ ≤
      (16*coef u 3/((c/2)^2*R))/(2*Real.pi) +
      1 / (Real.pi*D*(c/2)*R) * Real.exp (-((c/2)*R)*D^2/2) := by sorry
end
end Coupon.SaddleArcs
