module
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Analytic.IsolatedZeros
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
public import Mathlib.Analysis.SpecialFunctions.Exponential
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
namespace Coupon.GaussianTail
open Set MeasureTheory LocalGaussian
noncomputable def gauss (b : ℂ) (x : ℝ) := Complex.exp (quad b x)
end Coupon.GaussianTail
namespace Coupon.ContourAnalytic
open Set Filter Metric MeasureTheory Complex Real
open scoped Topology Interval
noncomputable section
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
open scoped ComplexConjugate
def principalRoot (v : ℂ) : ℂ := v ^ ((1:ℂ)/2)
def gaussian (ψ Z : ℂ → ℂ) (α : ℂ) :=
  principalRoot (2 * (π:ℂ) * deriv (deriv ψ) (Z α))
def LB (B ψ Z : ℂ → ℂ) (n : ℕ) (α : ℂ) :=
  ψ (Z α) - (n:ℂ)*α*Z α + Complex.log (IB B B n (Complex.exp ∘ Z) α)
variable {ψ Z : ℂ → ℂ}
end
end Coupon.ContourAnalytic
namespace Coupon.SaddleArcs
open Metric Set QuantInverse UniformSaddle LogConjugate ContourAnalytic
open scoped Interval
noncomputable section
def B (A : List ℝ) (w : ℂ) := (A.map fun a : ℝ => Complex.exp w + (a:ℂ)).prod
end
end Coupon.SaddleArcs
namespace Coupon.ArcBound
open Real
noncomputable def ray (R θ : ℝ) : ℂ := R * Complex.exp (θ * Complex.I)
end Coupon.ArcBound
namespace Coupon.SaddleDecay
open Set Metric Filter UniformSaddle LogConjugate FamilyLog SaddleArcs
open scoped Topology
noncomputable section
def K (u : ℝ) := ((floorD u)⁻¹ * 3 * Real.exp 1) / radius u
def error (u H : ℝ) := K u * (2*H) * Real.exp (-(u/2*H))
theorem limit {u : ℝ} (hu : 0 < u) : Tendsto (error u) atTop (𝓝 0) := by sorry
theorem radius_control {u H x : ℝ} (hu : 0 < u) (hH : 1 ≤ H)
    (hx : u*H ≤ Real.exp x) (hx' : Real.exp x ≤ 2*H)
    {A : List ℝ} (hA : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) (hp : 0 < A.length)
    {n : ℕ} {α z : ℂ} (hz : ‖z-(x:ℂ)‖ < 1/32) (eq : deriv (F A) z = (n:ℂ)*α) :
    u/2*H ≤ (Complex.exp z).re ∧ u/2*H ≤ Real.exp z.re ∧
    ‖Complex.exp z - (n:ℂ)*α/A.length‖ ≤ error u H := by sorry
theorem projections {x : ℝ} {z : ℂ} (hz : ‖z-(x:ℂ)‖ < 1/64) :
    ‖(z.re:ℂ)-(x:ℂ)‖ < 1/64 ∧ |z.im| < 1/64 := by sorry
theorem log_loss {u H x : ℝ} (hu : 0 < u) (hx : u ≤ Real.exp x) (hx' : Real.exp x ≤ 2*H)
    {A : List ℝ} (hA : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) {n : ℕ} (hl : A.length ≤ n)
    {z : ℂ} (hz : ‖z-(x:ℂ)‖ < 1/64) :
    |(F A z).re - (F A z.re).re| ≤ coef u 2 * n * H * |z.im|^2 := by sorry
def cost (u c : ℝ) := coef u 2 * 4 / c^2
theorem denominator {u H x c ε : ℝ} (hu : 0 < u) (hc : 0 < c) (hH : 0 < H)
    (hx : u ≤ Real.exp x) (hx' : Real.exp x ≤ 2*H)
    {A : List ℝ} (hA : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) {n : ℕ} (hl : A.length ≤ n)
    {z : ℂ} (hz : ‖z-(x:ℂ)‖ < 1/64) (hi : |z.im| ≤ 2*ε/(c*H)) :
    B A (Complex.exp z) ≠ 0 ∧
    ‖B A (Real.exp z.re)‖ ≤ ‖B A (Complex.exp z)‖ * Real.exp (n*cost u c*ε^2/H) := by sorry
open Real
theorem angle {θ v : ℝ} (ht : |θ| ≤ π) (hv : |v| ≤ |θ|/2) :
    ∃ φ : ℝ, |θ|/2 ≤ |φ| ∧ |φ| ≤ π ∧
    Complex.exp ((v:ℂ)*Complex.I) * Complex.exp ((θ:ℂ)*Complex.I) =
      Complex.exp ((φ:ℂ)*Complex.I) := by sorry
theorem rotated {θ : ℝ} {z : ℂ} (ht : |θ| ≤ π) (hv : |z.im| ≤ |θ|/2) :
    ∃ φ : ℝ, |θ|/2 ≤ |φ| ∧ |φ| ≤ π ∧
    Complex.exp z * ContourAnalytic.rotation θ = ArcBound.ray (Real.exp z.re) φ := by sorry
theorem im_control {H c δ ε θ v : ℝ} (hH : 0 < H) (hc : 0 < c)
    (hθ : δ ≤ H*|θ|) (he : ε ≤ c*δ/4) (hv : |v| ≤ 2*ε/(c*H)) :
    |v| ≤ |θ|/2 := by sorry
theorem outside {u H x c ε d : ℝ} (hu : 0 < u) (hc : 0 < c) (hH : 1 ≤ H)
    (hx : u*H ≤ Real.exp x) (hx' : Real.exp x ≤ 2*H)
    {A : List ℝ} (hA : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3)
    {m : ℕ} (hl : A.length ≤ 2*m) {z α : ℂ}
    (hz : ‖z-(x:ℂ)‖ < 1/64) (hi : |z.im| ≤ 2*ε/(c*H)) (ha : |α.im| ≤ ε)
    (hd : 0 < d) (h₀ : ε ≤ c*d/4) (h₁ : ε ≤ (u/2)/(8*π^2)*d/4)
    (h₂ : cost u c * ε^2 ≤ (u/2)/(8*π^2)*d^2/4)
    {θ : ℝ} (ht : d ≤ H*|θ|) (ht' : |θ| ≤ π)
    (s : Finset ℕ) (p : ℕ → ℝ) (hp : ∀ j ∈ s, 0 ≤ p j)
    (hm : ∀ j ∈ s, m ≤ j) :
    ‖(∑ j ∈ s, (p j:ℂ) * (Complex.exp (Complex.exp z * ContourAnalytic.rotation θ)-1)^j)
      / B A (Complex.exp z) * ContourAnalytic.phase (2*m) α θ‖ ≤
      (∑ j ∈ s, p j * (Real.exp (Real.exp z.re)-1)^j) / ‖B A (Real.exp z.re)‖ *
      Real.exp (-(2*(m:ℝ))*((u/2)/(8*π^2))*H*θ^2/2) := by sorry
end
end Coupon.SaddleDecay
namespace Coupon.OuterIntegral
open Set Metric Filter UniformSaddle LogConjugate SaddleArcs SaddleDecay ContourAnalytic
open scoped Topology
noncomputable section
def sumExp (s : Finset ℕ) (p : ℕ → ℝ) (w : ℂ) :=
  ∑ j ∈ s, (p j:ℂ) * (Complex.exp w-1)^j
theorem extend (A : List ℝ) (s : Finset ℕ) (p : ℕ → ℝ)
    (e : ∀ y : ℝ, (A.map (fun a => y+1+a)).prod = ∑ j ∈ s, p j*y^j) :
    B A = sumExp s p := by sorry
theorem poly (P : SaddleReal.Data) :
    ∃ (s : Finset ℕ) (p : ℕ → ℝ), (∀ j ∈ s, 0 ≤ p j) ∧ (∀ j ∈ s, P.m ≤ j) ∧
      ∀ y : ℝ, SaddleReal.Q P y = ∑ j ∈ s, p j * y^j := by sorry
theorem representation (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    {m : ℕ} (hm : 0 < m) (he : 2*l + g.sum = 2*m)
    {A : List ℝ} (eq : ∀ y : ℝ, y^l * LogSwitch.coverProduct y g =
        (A.map (fun a => y+1+a)).prod) :
    ∃ (s : Finset ℕ) (p : ℕ → ℝ), (∀ j ∈ s, 0 ≤ p j) ∧
      (∀ j ∈ s, m ≤ j) ∧ B A = sumExp s p := by sorry
theorem normalize (A : List ℝ) (s : Finset ℕ) (p : ℕ → ℝ)
    (hp : ∀ j ∈ s, 0 ≤ p j) (eq : B A = sumExp s p) {r : ℝ} (hr : 0 < r) :
    ‖B A r‖ = ∑ j ∈ s, p j * (Real.exp r-1)^j := by sorry
theorem self_bound {u H x c ε d : ℝ} (hu : 0 < u) (hc : 0 < c) (hH : 1 ≤ H)
    (hx : u*H ≤ Real.exp x) (hx' : Real.exp x ≤ 2*H)
    {A : List ℝ} (hA : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3)
    {m : ℕ} (hl : A.length ≤ 2*m) {Z : ℂ → ℂ} {α : ℂ}
    (hz : ‖Z α-(x:ℂ)‖ < 1/64) (hi : |(Z α).im| ≤ 2*ε/(c*H)) (ha : |α.im| ≤ ε)
    (hd : 0 < d) (h₀ : ε ≤ c*d/4) (h₁ : ε ≤ (u/2)/(8*Real.pi^2)*d/4)
    (h₂ : cost u c * ε^2 ≤ (u/2)/(8*Real.pi^2)*d^2/4)
    {θ : ℝ} (ht : d ≤ H*|θ|) (ht' : |θ| ≤ Real.pi)
    (s : Finset ℕ) (p : ℕ → ℝ) (hp : ∀ j ∈ s, 0 ≤ p j)
    (hm : ∀ j ∈ s, m ≤ j) (eq : B A = sumExp s p) :
    ‖integrand (B A) (B A) (fun β => Complex.exp (Z β)) (2*m) α θ‖ ≤
      Real.exp (-(2*(m:ℝ))*((u/2)/(8*Real.pi^2))*H*θ^2/2) := by sorry
open Real
open scoped Interval
theorem integral {f : ℝ → ℂ} (hf : Continuous f) {D C : ℝ}
    (hd : 0 ≤ D) (hp : D ≤ π) (hc : 0 ≤ C)
    (h : ∀ θ, D ≤ |θ| → |θ| ≤ π → ‖f θ‖ ≤ C) :
    ‖(∫ θ in -π..π, f θ) / (2*(π:ℂ)) - (∫ θ in -D..D, f θ) / (2*(π:ℂ))‖ ≤ C := by sorry
theorem decay {f : ℝ → ℂ} (hf : Continuous f) {D b : ℝ}
    (hd : 0 ≤ D) (hp : D ≤ π) (hb : 0 ≤ b)
    (h : ∀ θ, D ≤ |θ| → |θ| ≤ π → ‖f θ‖ ≤ Real.exp (-b*θ^2/2)) :
    ‖(∫ θ in -π..π, f θ) / (2*(π:ℂ)) - (∫ θ in -D..D, f θ) / (2*(π:ℂ))‖ ≤
      Real.exp (-b*D^2/2) := by sorry
theorem complete {a u c δ ε : ℝ} (hu : 0 < u) (hc : 0 < c)
    (hd : 0 < δ) (hr : δ ≤ 1/64) (hs : 2 * coef u 3 * δ ≤ c)
    (h₀ : ε ≤ c*(δ/4)/4) (h₁ : ε ≤ (u/2)/(8*π^2)*(δ/4)/4)
    (h₂ : cost u c * ε^2 ≤ (u/2)/(8*π^2)*(δ/4)^2/4)
    {m : ℕ} (hm : 0 < m) {A : List ℝ} (hA : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3)
    (hl : A.length ≤ 2*m) {x : Ici a → ℝ} {Z : ℂ → ℂ}
    (h : Estimates a u c δ (2*m) A x Z) (i : Ici a)
    (hx : u*size a i ≤ Real.exp (x i))
    (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g) (he : 2*l + g.sum = 2*m)
    (e : ∀ y : ℝ, y^l * LogSwitch.coverProduct y g = (A.map (fun j => y+1+j)).prod)
    {α : ℂ} (hα : α ∈ ball (centers a i:ℂ) (δ*c/2))
    (heps : ‖α-(centers a i:ℂ)‖ ≤ ε) :
    let D := δ / size a i / 4
    let R := ((2*m:ℕ):ℝ) * size a i
    ‖IB (B A) (B A) (2*m) (fun β => Complex.exp (Z β)) α -
      1 / ((2*(π : ℂ)*deriv (deriv (F A)) (Z α))^(1/2 : ℂ))‖ ≤
      Real.exp (-(2*(m:ℝ))*((u/2)/(8*π^2))*size a i*D^2/2) +
      ((16*coef u 3/((c/2)^2*R))/(2*π) +
      1 / (π*D*(c/2)*R) * Real.exp (-((c/2)*R)*D^2/2)) := by sorry
end
end Coupon.OuterIntegral
