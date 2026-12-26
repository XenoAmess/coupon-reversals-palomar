module
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.OfScalars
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
public import Mathlib.Analysis.SpecialFunctions.Sqrt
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
namespace Coupon.RootParam
open Real Set Filter Coupon.LogSwitch
open scoped Topology ContDiff
noncomputable def param (t : ℝ) : ℝ := X (exp t - 1)
noncomputable def back (x : ℝ) : ℝ := (1 - √x)^2 / √x
end Coupon.RootParam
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
namespace Coupon.LocalGaussian
open Set MeasureTheory
noncomputable def quad (b : ℂ) (θ : ℝ) : ℂ := -b * (θ : ℂ)^2 / 2
end Coupon.LocalGaussian
namespace Coupon.CubicTaylor
open Complex Metric Set LocalGaussian
noncomputable def phase (f : ℂ → ℂ) (z : ℂ) (θ : ℝ) : ℂ :=
  f (z + I*θ) - f z - deriv f z*(I*θ)
end Coupon.CubicTaylor
namespace Coupon.GaussianTail
open Set MeasureTheory LocalGaussian
noncomputable def gauss (b : ℂ) (x : ℝ) := Complex.exp (quad b x)
end Coupon.GaussianTail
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
def cost (u c : ℝ) := coef u 2 * 4 / c^2
open Real
end
end Coupon.SaddleDecay
namespace Coupon.OuterIntegral
open Set Metric Filter UniformSaddle LogConjugate SaddleArcs SaddleDecay ContourAnalytic
open scoped Topology
noncomputable section
def sumExp (s : Finset ℕ) (p : ℕ → ℝ) (w : ℂ) :=
  ∑ j ∈ s, (p j:ℂ) * (Complex.exp w-1)^j
open Real
open scoped Interval
end
end Coupon.OuterIntegral
namespace Coupon.RelativeError
open Real
noncomputable section
def budget (C b : ℝ) := 27*(1+2*C)^4/b^3
def total (C b d v M : ℝ) :=
  budget C (b*d^2/2) + (16*M/v^2/(2*π) + 1/(π*d*v)*budget C (v*d^2/2))
end
end Coupon.RelativeError
namespace Coupon.SaddleRelative
open Real Set Metric LogConjugate UniformSaddle SaddleArcs ContourAnalytic
noncomputable section
def beta (u : ℝ) := (u/2)/(8*π^2)
def cap (u : ℝ) := 2*π*coef u 2
def constant (C u c δ : ℝ) :=
  |RelativeError.total C (beta u) (δ/4) (c/2) (coef u 3)| * √(cap u)
structure Settings (C u c δ ε : ℝ) : Prop where
  Cpos : 0 < C
  upos : 0 < u
  cpos : 0 < c
  dpos : 0 < δ
  small : δ ≤ 1/64
  third : 2 * coef u 3 * δ ≤ c
  epos : 0 < ε
  inverse : ε ≤ δ*c/2
  cut : ε ≤ c*(δ/4)/4
  phase : ε ≤ beta u*(δ/4)/4
  loss : SaddleDecay.cost u c * ε^2 ≤ beta u*(δ/4)^2/4
  half : ε ≤ 1/2
structure Model (a u c δ : ℝ) (n l : ℕ) (g : List ℕ)
    (A : List ℝ) (x : Ici a → ℝ) (Z : ℂ → ℂ) : Prop where
  positive : 0 < n
  cycles : SaddleFamily.even g
  count : 2*l + g.sum = n
  length : A.length = n-l
  range : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3
  product : ∀ y : ℝ, y^l * LogSwitch.coverProduct y g =
    (A.map (fun j => y+1+j)).prod
  field : ∀ y : ℝ, F A y = (SaddleFamily.field l g y:ℂ)
  centers_eq : ∀ i, deriv (SaddleFamily.field l g) (x i) = n * centers a i ∧
    u * size a i ≤ Real.exp (x i)
  bounds : Estimates a u c δ n A x Z
variable {a C u c δ ε : ℝ} {n l : ℕ} {g : List ℕ} {A : List ℝ}
    {x : Ici a → ℝ} {Z : ℂ → ℂ}
def window (a C ε : ℝ) (n : ℕ) : Set ℂ :=
  {α | ∃ i : Ici a, centers a i ≤ C * Real.log n ∧ α ∈ ball (centers a i:ℂ) ε}
end
end Coupon.SaddleRelative
namespace Coupon.TubeInterpolation
open Set Metric LogConjugate UniformSaddle SaddleArcs ContourAnalytic SaddleRelative
open scoped ComplexConjugate
noncomputable section
variable {a C u c δ ε : ℝ} {n l : ℕ} {g : List ℕ} {A : List ℝ}
    {x : Ici a → ℝ} {Z : ℂ → ℂ}
structure Conclusion (a C ε c V K : ℝ) (n l : ℕ) (g : List ℕ)
    (A : List ℝ) (Z : ℂ → ℂ) : Prop where
  product : ∀ t : ℝ, B A t =
    (((Real.exp t-1)^l * LogSwitch.coverProduct (Real.exp t-1) g : ℝ):ℂ)
  entire : Differentiable ℂ (B A)
  saddle : AnalyticOnNhd ℂ Z (window a C ε n)
  branch : ∀ α ∈ window a C ε n,
    AnalyticAt ℂ (F A) (Z α) ∧ Complex.exp (F A (Z α)) = B A (Complex.exp (Z α))
  bounds : ∀ α ∈ window a C ε n,
    1/2 ≤ 1+α.re ∧ deriv (F A) (Z α) = (n:ℂ)*α ∧
    c*n*(1+α.re) ≤ (deriv (deriv (F A)) (Z α)).re ∧
    ‖deriv (deriv (F A)) (Z α)‖ ≤ V*n*(1+α.re)
  gaussian_error : ∀ α ∈ window a C ε n,
    let val := ‖IB (B A) (B A) n (Complex.exp ∘ Z) α * gaussian (F A) Z α - 1‖
    val < 1 ∧ val ≤ K / Real.sqrt (n*(1+α.re))
  integrals : ∀ P : ℂ → ℂ, Differentiable ℂ P →
    AnalyticOnNhd ℂ (IB (B A) P n (Complex.exp ∘ Z)) (window a C ε n) ∧
    AnalyticOnNhd ℂ (LB (B A) (F A) Z n) (window a C ε n) ∧
    AnalyticOnNhd ℂ (fun α => IB (B A) P n (Complex.exp ∘ Z) α /
      IB (B A) (B A) n (Complex.exp ∘ Z) α) (window a C ε n)
  real_axis : ∀ t : ℝ, (t:ℂ) ∈ window a C ε n →
    (∃ z : ℝ, Z t = (z:ℂ)) ∧
    0 < (IB (B A) (B A) n (Complex.exp ∘ Z) t).re ∧
    (IB (B A) (B A) n (Complex.exp ∘ Z) t).im = 0 ∧
    LB (B A) (F A) Z n t = (ExactInterpolation.LB (B A) n t (Z t).re : ℂ)
  grid : ∀ P : ℂ → ℂ, Differentiable ℂ P → ∀ d : ℕ,
    (((d:ℝ)/n:ℝ):ℂ) ∈ window a C ε n →
    let t := (((d:ℝ)/n:ℝ):ℂ)
    0 < (ExactInterpolation.coeff (B A) d).re ∧
    (ExactInterpolation.coeff (B A) d).im = 0 ∧
    LB (B A) (F A) Z n t = (Real.log (ExactInterpolation.coeff (B A) d).re : ℂ) ∧
    IB (B A) P n (Complex.exp ∘ Z) t / IB (B A) (B A) n (Complex.exp ∘ Z) t =
      ExactInterpolation.coeff P d / ExactInterpolation.coeff (B A) d
end
end Coupon.TubeInterpolation
namespace Coupon.GraphField
open Real Set Metric SaddleFamily UniformSaddle LogConjugate DiskEstimates
noncomputable section
def f (g : List ℕ) := field 0 g
def pad (w v : List ℕ) (m : ℕ) := LogSwitch.copies w m ++ v
def floor (u : ℝ) := u * VarianceLower.factor u / 2
end
end Coupon.GraphField
namespace Coupon.PaddingError
open Real Set
noncomputable section
def value (f g : ℝ → ℝ) (M d x : ℝ) := M*f x - d*x + g x
def score (f g : ℝ → ℝ) (M d x : ℝ) := M*deriv f x + deriv g x - d
def baseVar (f : ℝ → ℝ) (M x : ℝ) := M*deriv (deriv f) x
def variance (f g : ℝ → ℝ) (M x : ℝ) := baseVar f M x + deriv (deriv g) x
def twice (f : ℝ → ℝ) (x y : ℝ) : Prop :=
  ∀ t ∈ uIcc x y, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t
def mainTerm (f g : ℝ → ℝ) (M d x : ℝ) :=
  value f g M d x - (1/2)*Real.log (2*π*baseVar f M x)
def budget (c C K : ℝ) : ℝ := K^2/c + C*(1+K/c)/c
open scoped ComplexConjugate
open ExactInterpolation
def padded (B U : ℂ → ℂ) (M : ℕ) (t : ℂ) := B t ^ M * U t
def axisLog (B : ℂ → ℂ) (f : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, B (Real.exp t) = ((Real.exp (f t) : ℝ) : ℂ)
def normalized (P : ℂ → ℂ) (N d : ℕ) (y : ℝ) :=
  IB P P N ((d : ℝ)/N) (Real.exp y)
end
end Coupon.PaddingError
namespace Coupon.CoefficientValue
open Real Set Metric LogConjugate UniformSaddle SaddleArcs ContourAnalytic
open SaddleRelative TubeInterpolation GraphField
noncomputable section
variable {a C u c δ ε : ℝ} {n : ℕ} {g : List ℕ} {A : List ℝ}
    {x : Ici a → ℝ} {Z : ℂ → ℂ}
end
end Coupon.CoefficientValue
namespace Coupon.DensityWindow
open Real Filter Asymptotics
open scoped Topology
variable {ι : Type*} {l : Filter ι} {M m : ι → ℝ}
end Coupon.DensityWindow
namespace Coupon.CompactPadding
open Real Set SaddleFamily UniformSaddle GraphField PaddingError
open SaddleArcs SaddleRelative CoefficientValue
noncomputable section
def upper (u T : ℝ) := (coef u 1 + coef u 2 + coef u 3)*T
variable {w v : List ℕ} {m d : ℕ} {u T α x y K L J Q : ℝ}
end
end Coupon.CompactPadding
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
namespace Coupon.EventualPadding
open Real Set Filter Asymptotics SaddleFamily UniformSaddle GraphField
open SaddleRelative SaddleArcs TubeInterpolation CompactPadding
open scoped Topology
noncomputable section
def series (g : List ℕ) (t : ℝ) := LogSwitch.coverProduct (Real.exp t - 1) g
def coeff (g : List ℕ) (d : ℕ) := iteratedDeriv d (series g) 0 / (d.factorial:ℝ)
variable {a C u c δ ε : ℝ} {n : ℕ} {g : List ℕ} {A : List ℝ}
    {x : Ici a → ℝ} {Z : ℂ → ℂ}
def Models (a u c δ : ℝ) : Prop :=
  ∀ g : List ℕ, even g → 0 < g.sum →
    ∃ A x Z, Model a u c δ g.sum 0 g A x Z
def D (u C : ℝ) := upper u (1+C)
def displacement (u C K : ℝ) := (K+D u C)/GraphField.floor u
def remainder (u C K : ℝ) := PaddingError.budget (GraphField.floor u) (D u C) (K+D u C)
end
end Coupon.EventualPadding
namespace Coupon.FarRight
open Metric DiskEstimates LogConjugate
noncomputable section
variable {z w : ℂ} {a : ℝ}
def K (j : ℕ) : ℝ := (j.factorial:ℝ) * (6 * Real.exp 1) * 2^j
theorem K_pos (j : ℕ) : 0 < K j := by sorry
theorem perturbation (ha : -1 ≤ a ∧ a ≤ 3) (z : ℂ) :
    ‖(a:ℂ) * Complex.exp (-Complex.exp z)‖ ≤ 3 * Real.exp (-(Complex.exp z).re) := by sorry
theorem small (ha : -1 ≤ a ∧ a ≤ 3) (hz : 4 ≤ (Complex.exp z).re) :
    ‖(a:ℂ) * Complex.exp (-Complex.exp z)‖ ≤ 1/2 := by sorry
theorem denominator (ha : -1 ≤ a ∧ a ≤ 3) (hz : 4 ≤ (Complex.exp z).re) :
    1/2 ≤ (1 + (a:ℂ) * Complex.exp (-Complex.exp z)).re := by sorry
theorem atom_error (ha : -1 ≤ a ∧ a ≤ 3) (hz : 4 ≤ (Complex.exp z).re) :
    ‖Complex.log (1 + (a:ℂ) * Complex.exp (-Complex.exp z))‖ ≤
      6 * Real.exp (-(Complex.exp z).re) := by sorry
theorem remainder (A : List ℝ) (ha : ∀ a ∈ A, -1 ≤ a ∧ a ≤ 3)
    {z : ℂ} (hz : 4 ≤ (Complex.exp z).re) :
    ‖F A z - (A.length:ℂ) * Complex.exp z‖ ≤
      6 * A.length * Real.exp (-(Complex.exp z).re) := by sorry
theorem diff (A : List ℝ) (ha : ∀ a ∈ A, -1 ≤ a ∧ a ≤ 3)
    {z : ℂ} (hz : 4 ≤ (Complex.exp z).re) :
    DifferentiableAt ℂ (F A) z := by sorry
theorem exp_F (A : List ℝ) (ha : ∀ a ∈ A, -1 ≤ a ∧ a ≤ 3)
    {z : ℂ} (hz : 4 ≤ (Complex.exp z).re) :
    Complex.exp (F A z) =
      (A.map (fun a : ℝ => Complex.exp (Complex.exp z) + (a : ℂ))).prod := by sorry
def radius (z : ℂ) : ℝ := (1/2)/‖Complex.exp z‖
theorem radius_pos (z : ℂ) : 0 < radius z := by sorry
theorem image (hz : 5 ≤ (Complex.exp z).re) (hw : w ∈ closedBall z (radius z)) :
    ‖Complex.exp w - Complex.exp z‖ ≤ 1 := by sorry
theorem image_re (hz : 5 ≤ (Complex.exp z).re) (hw : w ∈ closedBall z (radius z)) :
    (Complex.exp z).re - 1 ≤ (Complex.exp w).re := by sorry
theorem disk (A : List ℝ) (ha : ∀ a ∈ A, -1 ≤ a ∧ a ≤ 3)
    {z : ℂ} (hz : 5 ≤ (Complex.exp z).re) :
    DifferentiableOn ℂ (F A) (closedBall z (radius z)) := by sorry
theorem hol (A : List ℝ) (ha : ∀ a ∈ A, -1 ≤ a ∧ a ≤ 3)
    {z : ℂ} (hz : 5 ≤ (Complex.exp z).re) : AnalyticAt ℂ (F A) z := by sorry
theorem disk_bound (A : List ℝ) (ha : ∀ a ∈ A, -1 ≤ a ∧ a ≤ 3)
    {z : ℂ} (hz : 5 ≤ (Complex.exp z).re) {w : ℂ} (hw : w ∈ closedBall z (radius z)) :
    ‖F A w - (A.length:ℂ) * Complex.exp w‖ ≤
      6 * A.length * Real.exp (1-(Complex.exp z).re) := by sorry
theorem asymptotic (A : List ℝ) (ha : ∀ a ∈ A, -1 ≤ a ∧ a ≤ 3)
    {z : ℂ} (hz : 5 ≤ (Complex.exp z).re) (j : ℕ) :
    ‖iteratedDeriv j (F A) z - (A.length:ℂ)*Complex.exp z‖ ≤
      K j * A.length * ‖Complex.exp z‖^j * Real.exp (-(Complex.exp z).re) := by sorry
theorem analytic (A : List ℝ) (ha : ∀ a ∈ A, -1 ≤ a ∧ a ≤ 3) :
    AnalyticOnNhd ℂ (F A) {z : ℂ | 5 ≤ (Complex.exp z).re} := by sorry
end
end Coupon.FarRight
namespace Coupon.FiniteBlend
open Metric LogConjugate FamilyLog UniformSaddle
noncomputable section
variable {ι : Type*}
def blend (s : Finset ι) (w : ι → ℝ) (f : ι → ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ s, (w i : ℂ) * f i z
def weightedN (s : Finset ι) (w N : ι → ℝ) : ℝ := ∑ i ∈ s, w i * N i
variable {s : Finset ι} {w N : ι → ℝ} {f : ι → ℂ → ℂ} {z : ℂ} {D : Set ℂ}
theorem analytic (w : ι → ℝ) (hf : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) D) :
    AnalyticOnNhd ℂ (blend s w f) D := by sorry
theorem derivative (w : ι → ℝ) (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z) (j : ℕ) :
    iteratedDeriv j (blend s w f) z =
      ∑ i ∈ s, (w i : ℂ) * iteratedDeriv j (f i) z := by sorry
theorem size_bounds {a b : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (h : ∀ i ∈ s, a ≤ N i ∧ N i ≤ b) :
    a ≤ weightedN s w N ∧ weightedN s w N ≤ b := by sorry
theorem norm_bound {v : ι → ℂ} {b : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ∀ i ∈ s, ‖v i‖ ≤ b i) :
    ‖∑ i ∈ s, (w i : ℂ) * v i‖ ≤ ∑ i ∈ s, w i * b i := by sorry
theorem majorant {j : ℕ} {B : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z)
    (hb : ∀ i ∈ s, ‖iteratedDeriv j (f i) z‖ ≤ B) :
    ‖iteratedDeriv j (blend s w f) z‖ ≤ B := by sorry
theorem residual {j : ℕ} {T : ℂ} {b : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z)
    (he : ∀ i ∈ s, ‖iteratedDeriv j (f i) z - (N i : ℂ)*T‖ ≤ b i) :
    ‖iteratedDeriv j (blend s w f) z - (weightedN s w N : ℂ)*T‖ ≤
      ∑ i ∈ s, w i * b i := by sorry
theorem asymptotic {j : ℕ} {T : ℂ} {B : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hs : ∑ i ∈ s, w i = 1) (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z)
    (he : ∀ i ∈ s, ‖iteratedDeriv j (f i) z - (N i : ℂ)*T‖ ≤ B) :
    ‖iteratedDeriv j (blend s w f) z - (weightedN s w N : ℂ)*T‖ ≤ B := by sorry
theorem asymptotic_weighted {j : ℕ} {T : ℂ} {B : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z)
    (he : ∀ i ∈ s, ‖iteratedDeriv j (f i) z - (N i : ℂ)*T‖ ≤ N i * B) :
    ‖iteratedDeriv j (blend s w f) z - (weightedN s w N : ℂ)*T‖ ≤ weightedN s w N * B := by sorry
theorem lower {j : ℕ} {b : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z)
    (hb : ∀ i ∈ s, b ≤ (iteratedDeriv j (f i) z).re) :
    b ≤ (iteratedDeriv j (blend s w f) z).re := by sorry
variable {A : ι → List ℝ} {u x H : ℝ} {n : ℕ}
theorem family_analytic (w : ι → ℝ)
    (ha : ∀ i ∈ s, ∀ a ∈ A i, -1 ≤ a ∧ a ≤ 3) (x : ℝ) :
    AnalyticOnNhd ℂ (blend s w (fun i => F (A i))) (ball (x:ℂ) (1/16)) := by sorry
theorem family_majorant (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hu : 0 < u) (hx : u ≤ Real.exp x) (hx' : Real.exp x ≤ 2*H)
    (ha : ∀ i ∈ s, ∀ a ∈ A i, -1 ≤ a ∧ a ≤ 3) (hn : ∀ i ∈ s, (A i).length ≤ n)
    (hz : ‖z-x‖ < 1/32) (j : ℕ) :
    ‖iteratedDeriv j (blend s w (fun i => F (A i))) z‖ ≤ coef u j*n*H := by sorry
def errorCoef (u : ℝ) (j : ℕ) : ℝ :=
  2^j * (j.factorial * ((floorD u)⁻¹ * 3 * Real.exp 1) / radius u ^ j)
theorem family_asymptotic (hw : ∀ i ∈ s, 0 ≤ w i)
    (hu : 0 < u) (hx : u ≤ Real.exp x)
    (ha : ∀ i ∈ s, ∀ a ∈ A i, -1 ≤ a ∧ a ≤ 3)
    (hz : ‖z-x‖ < 1/32) (j : ℕ) :
    let N := fun i => ((A i).length:ℝ)
    ‖iteratedDeriv j (blend s w (fun i => F (A i))) z -
      (weightedN s w N : ℂ)*Complex.exp z‖ ≤
      weightedN s w N * (errorCoef u j * ‖Complex.exp z‖ ^ j * Real.exp (-(Complex.exp z).re)) := by sorry
theorem family_parameters {l : ι → ℕ} {g : ι → List ℕ}
    (hg : ∀ i ∈ s, SaddleFamily.even (g i))
    (hn : ∀ i ∈ s, 2*l i + (g i).sum = n) :
    ∃ A : ι → List ℝ, (∀ i ∈ s, (A i).length = n - l i) ∧
      (∀ i ∈ s, ∀ a ∈ A i, -1 ≤ a ∧ a ≤ 3) ∧
      (∀ i ∈ s, ∀ x : ℝ, F (A i) x = (SaddleFamily.field (l i) (g i) x : ℂ)) ∧
      ∀ w : ι → ℝ,
        weightedN s w (fun i => (A i).length) = ∑ i ∈ s, w i * ((n:ℝ) - l i) ∧
        ∀ x : ℝ, blend s w (fun i => F (A i)) x =
          ((∑ i ∈ s, w i * SaddleFamily.field (l i) (g i) x : ℝ) : ℂ) := by sorry
end
end Coupon.FiniteBlend
namespace Coupon.RootSmall
open Real Set Filter LogSwitch
open scoped Topology Asymptotics
noncomputable section
def u (t : ℝ) := U (exp t - 1)
def rho (t : ℝ) := -V (exp t - 1) / u t
def gap (y : ℝ) := √(y^2 + 4*y)
variable {t y : ℝ}
theorem u_pos (ht : 0 < t) : 0 < u t := by sorry
theorem rho_eq (ht : 0 < t) : rho t = √(RootParam.param t) := by sorry
theorem rho_bounds (ht : 0 < t) : 0 < rho t ∧ rho t < 1 := by sorry
theorem rho_strict : StrictAntiOn rho (Ioi (0 : ℝ)) := by sorry
theorem gap_pos (hy : 0 < y) : 0 < gap y := by sorry
theorem gap_sq (hy : 0 < y) : gap y ^ 2 = y^2 + 4*y := by sorry
theorem U_deriv (hy : 0 < y) :
    HasDerivAt U (U y / y * ((1 + y / gap y) / 2)) y := by sorry
theorem u_deriv (ht : 0 < t) :
    HasDerivAt u (u t / (exp t - 1) * ((1 + (exp t - 1) / gap (exp t - 1)) / 2) * exp t) t := by sorry
theorem root_identity (ht : 0 < t) :
    t * deriv u t / u t = SaddleReal.packet t * ((1 + (exp t - 1) / gap (exp t - 1)) / 2) := by sorry
theorem packet_one (ht : 0 < t) : 1 ≤ SaddleReal.packet t := by sorry
theorem gap_fraction (ht : 0 < t) :
    (exp t - 1) / gap (exp t - 1) ≤ √t := by sorry
theorem root_estimate (ht : 0 < t) (h1 : t ≤ 1) :
    1/2 ≤ t * deriv u t / u t ∧ t * deriv u t / u t ≤ 1/2 + 3/2 * √t := by sorry
theorem root_bigO :
    (fun t : ℝ => t * deriv u t / u t - 1/2) =O[𝓝[>] 0] Real.sqrt := by sorry
theorem y_factor (ht : 0 < t) : exp t - 1 = u t ^ 2 * rho t := by sorry
theorem cycle_factor (ht : 0 < t) {j : ℕ} (hj : j % 2 = 0) :
    cycle (exp t - 1) j = u t ^ j * (1 + rho t ^ j) := by sorry
def correction (l : ℕ) (g : List ℕ) (q : ℝ) :=
  q^l * (g.map fun j => 1 + q^j).prod
theorem correction_cons (l j : ℕ) (g : List ℕ) (q : ℝ) :
    correction l (j::g) q = (1 + q^j) * correction l g q := by sorry
theorem correction_pos (l : ℕ) (g : List ℕ) {q : ℝ} (hq : 0 < q) :
    0 < correction l g q := by sorry
theorem correction_mono (l : ℕ) (g : List ℕ) :
    MonotoneOn (correction l g) (Ioi (0 : ℝ)) := by sorry
theorem family_factor (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g) (ht : 0 < t) :
    (exp t - 1)^l * coverProduct (exp t - 1) g =
      u t ^ (2*l + g.sum) * correction l g (rho t) := by sorry
theorem field_difference (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    {n : ℕ} (hn : 2*l + g.sum = n) (z : ℝ) :
    SaddleFamily.field l g z - n * log (u (exp z)) =
      log (correction l g (rho (exp z))) := by sorry
theorem difference_anti (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    {n : ℕ} (hn : 2*l + g.sum = n) :
    Antitone (SaddleFamily.field l g - fun z => (n:ℝ) * log (u (exp z))) := by sorry
theorem leading_deriv (n : ℕ) (z : ℝ) :
    HasDerivAt (fun x => (n:ℝ) * log (u (exp x)))
      (n * (exp z * deriv u (exp z) / u (exp z))) z := by sorry
theorem field_root_bound (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    {n : ℕ} (hn : 0 < n) (hn' : 2*l + g.sum = n) (ht : 0 < t) :
    deriv (SaddleFamily.field l g) (log t) / n ≤ t * deriv u t / u t := by sorry
theorem field_estimate (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    {n : ℕ} (hn : 0 < n) (hn' : 2*l + g.sum = n) (ht : 0 < t) (h1 : t ≤ 1) :
    1/2 ≤ deriv (SaddleFamily.field l g) (log t) / n ∧
    deriv (SaddleFamily.field l g) (log t) / n ≤ 1/2 + 3/2 * √t := by sorry
theorem field_uniform :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (l : ℕ) (g : List ℕ), SaddleFamily.even g →
      ∀ n : ℕ, 0 < n → 2*l + g.sum = n →
      |deriv (SaddleFamily.field l g) (log t) / n - 1/2| ≤ 3/2 * √t := by sorry
theorem field_bigO (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    {n : ℕ} (hn : 0 < n) (hn' : 2*l + g.sum = n) :
    (fun t : ℝ => deriv (SaddleFamily.field l g) (log t) / n - 1/2)
      =O[𝓝[>] 0] Real.sqrt := by sorry
theorem saddle_floor (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    {n : ℕ} (hn : 0 < n) (hn' : 2*l + g.sum = n) {a z : ℝ}
    (ha : 1/2 < a) (hz : n * a ≤ deriv (SaddleFamily.field l g) z) :
    0 < min 1 (((2*a-1)/3)^2) ∧ min 1 (((2*a-1)/3)^2) ≤ exp z := by sorry
end
end Coupon.RootSmall
namespace Coupon.RemoteRoots
open Real Set LogSwitch ContourAnalytic
noncomputable section
def disc (w : ℂ) := (1-w)*(1+3*w)
def up (w : ℂ) := (1-w+principalRoot (disc w))/2
def down (w : ℂ) := (1-w-principalRoot (disc w))/2
def largeRoot (t : ℂ) := Complex.exp t * up (Complex.exp (-t))
def smallRoot (t : ℂ) := Complex.exp t * down (Complex.exp (-t))
def ratio (t : ℂ) := -smallRoot t / largeRoot t
theorem disc_bound {w : ℂ} (hw : ‖w‖ ≤ 1/4) :
    ‖disc w - 1‖ ≤ 3*‖w‖ := by sorry
theorem root_bound (z : ℂ) : ‖principalRoot z - 1‖ ≤ ‖z-1‖ := by sorry
theorem up_bound {w : ℂ} (hw : ‖w‖ ≤ 1/4) :
    ‖up w-1‖ ≤ 2*‖w‖ ∧ 1/2 ≤ ‖up w‖ ∧ ‖up w‖ ≤ 3/2 := by sorry
theorem ratio_bound {w : ℂ} (hw : ‖w‖ ≤ 1/4) :
    ‖(1-w)/(up w)^2-1‖ ≤ 24*‖w‖ := by sorry
theorem identities (t : ℂ) :
    largeRoot t + smallRoot t = Complex.exp t - 1 ∧
    largeRoot t * smallRoot t = -(Complex.exp t - 1) := by sorry
theorem small {t : ℂ} (ht : 3 ≤ t.re) :
    ‖Complex.exp (-t)‖ ≤ 1/4 := by sorry
theorem asymptotic {t : ℂ} (ht : 3 ≤ t.re) :
    ‖(Complex.exp t-1)/Complex.exp t-1‖ = exp (-t.re) ∧
    ‖largeRoot t / Complex.exp t-1‖ ≤ 2*exp (-t.re) ∧
    ‖ratio t / Complex.exp (-t)-1‖ ≤ 24*exp (-t.re) := by sorry
theorem analytic {t : ℂ} (ht : 3 ≤ t.re) :
    AnalyticAt ℂ largeRoot t ∧ AnalyticAt ℂ smallRoot t ∧ AnalyticAt ℂ ratio t := by sorry
theorem real_sqrt {r : ℝ} (hr : 1 < r) :
    (r:ℂ) * principalRoot (disc (r:ℂ)⁻¹) =
      (√((r-1)^2+4*(r-1)):ℂ) := by sorry
theorem real_axis {t : ℝ} (ht : 0 < t) :
    largeRoot t = (U (exp t - 1):ℂ) ∧ smallRoot t = (V (exp t - 1):ℂ) ∧
    ratio t = ((-V (exp t - 1) / U (exp t - 1):ℝ):ℂ) := by sorry
end
end Coupon.RemoteRoots
namespace Coupon.FamilyCompletion
open Real LogConjugate FiniteBlend EventualPadding GraphField
noncomputable section
theorem empty (t : ℝ) : series [] t = 1 := by sorry
theorem product (w v : List ℕ) (m : ℕ) (t : ℝ) :
    series (pad w v m) t = (series w t)^m * series v t := by sorry
theorem padded_coefficient (w v : List ℕ) (m d : ℕ) :
    coeff (pad w v m) d =
      iteratedDeriv d (fun t => (series w t)^m * series v t) 0 / d.factorial := by sorry
theorem far {ι : Type*} {s : Finset ι} {w : ι → ℝ} {A : ι → List ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, ∀ j ∈ A i, -1 ≤ j ∧ j ≤ 3) :
    let f := blend s w (fun i => F (A i))
    let N := weightedN s w (fun i => (A i).length)
    AnalyticOnNhd ℂ f {z : ℂ | 5 ≤ (Complex.exp z).re} ∧
    ∀ z : ℂ, 5 ≤ (Complex.exp z).re → ∀ j : ℕ,
    ‖iteratedDeriv j f z - (N:ℂ)*Complex.exp z‖ ≤
      N * (FarRight.K j * ‖Complex.exp z‖^j * Real.exp (-(Complex.exp z).re)) := by sorry
end
end Coupon.FamilyCompletion
