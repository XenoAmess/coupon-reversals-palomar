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
namespace Coupon.GraphField
open Real Set Metric SaddleFamily UniformSaddle LogConjugate DiskEstimates
noncomputable section
def f (g : List ℕ) := field 0 g
def pad (w v : List ℕ) (m : ℕ) := LogSwitch.copies w m ++ v
def floor (u : ℝ) := u * VarianceLower.factor u / 2
end
end Coupon.GraphField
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
namespace Coupon.RankWindow
open Real Set Filter SaddleFamily GraphField
noncomputable section
variable {w v : List ℕ} {a b α x y : ℝ}
def cost (w : List ℕ) (α t : ℝ) := f w t - w.sum * α * t
end
end Coupon.RankWindow
namespace Coupon.RootParam
open Real Set Filter Coupon.LogSwitch
open scoped Topology ContDiff
noncomputable def param (t : ℝ) : ℝ := X (exp t - 1)
noncomputable def back (x : ℝ) : ℝ := (1 - √x)^2 / √x
end Coupon.RootParam
namespace Coupon.ChebRows
open Real Finset
noncomputable section
def shift (b : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => b i
def row (A D E : ℤ) : ℕ → ℕ → ℤ
  | 0 => fun i => if i = 0 then 1 else 0
  | 1 => fun i => if i = 0 then D else if i = 1 then A else 0
  | n+2 => fun i => 2*(A*shift (row A D E (n+1)) i+D*row A D E (n+1) i)
                    - E^2*row A D E n i
def val (b : ℕ → ℤ) (n : ℕ) (x : ℝ) := ∑ i ∈ range (n+1), (b i:ℝ)*x^i
def mass (b : ℕ → ℤ) (n : ℕ) := ∑ i ∈ range (n+1), |(b i:ℝ)|
variable {i n : ℕ} (A D E : ℤ)
theorem outside (h : n < i) : row A D E n i = 0 := by sorry
theorem move (b : ℕ → ℤ) (n : ℕ) (x : ℝ) :
    val (shift b) (n+1) x = x * val b n x := by sorry
theorem more (b : ℕ → ℤ) (n : ℕ) (x : ℝ) (z : b (n+1) = 0) :
    val b (n+1) x = val b n x := by sorry
theorem recurrence (n : ℕ) (x : ℝ) :
    val (row A D E (n+2)) (n+2) x =
      2*((A:ℝ)*x+D)*val (row A D E (n+1)) (n+1) x - (E:ℝ)^2 * val (row A D E n) n x := by sorry
theorem cosine (n : ℕ) {x θ : ℝ} (h : (A:ℝ)*x+D = (E:ℝ)*cos θ) :
    val (row A D E n) n x = (E:ℝ)^n * cos (n*θ) := by sorry
theorem shift_mass (b : ℕ → ℤ) (n : ℕ) : mass (shift b) (n+1) = mass b n := by sorry
theorem extra (b : ℕ → ℤ) (n : ℕ) (z : b (n+1) = 0) : mass b (n+1) = mass b n := by sorry
theorem cost (n : ℕ) :
    mass (row A D E (n+2)) (n+2) ≤
      2*(|(A:ℝ)|+|(D:ℝ)|)*mass (row A D E (n+1)) (n+1)
        + (E:ℝ)^2*mass (row A D E n) n := by sorry
theorem growth : ∃ L : ℝ, 1 < L ∧ ∀ n, mass (row A D E n) n ≤ L^n := by sorry
end
end Coupon.ChebRows
namespace Coupon.ChebNodes
open Real Set ChebRows
noncomputable section
def cut (A D : ℤ) (w : ℝ) := (w - D) / A
def node (A D : ℤ) (r j : ℕ) := cut A D (cos ((j:ℝ)*π/r))
theorem interval {x y : ℝ} (lt : x < y) :
    ∃ A D : ℤ, 0 < A ∧ x < cut A D (-1) ∧ cut A D 1 < y := by sorry
variable {A : ℤ} (D : ℤ) {r j k : ℕ}
theorem increasing (p : 0 < A) : StrictMono (cut A D) := by sorry
theorem inside (p : 0 < A) (r j : ℕ) :
    node A D r j ∈ Icc (cut A D (-1)) (cut A D 1) := by sorry
theorem order (p : 0 < A) (lt : j < k) (l : k ≤ r) : node A D r k < node A D r j := by sorry
theorem peak (p : 0 < A) (l : 0 < r) (j : ℕ) :
    val (row A D 1 r) r (node A D r j) = (-1:ℝ)^j := by sorry
end
end Coupon.ChebNodes
namespace Coupon.ChebGraphs
open Real Finset ChebRows ChebNodes LogSwitch
noncomputable section
def pair (b : ℕ → ℤ) (s : Bool) (i : ℕ) := if s then b i else 0
theorem width_exact (b : ℕ → ℤ) (i : ℕ) : width (pair b) i = (b i).natAbs := by sorry
theorem volume (b : ℕ → ℤ) (r K : ℕ) :
    ((∑ i ∈ range (r+1), (8*(K+i)+4)*width (pair b) i : ℕ):ℝ) ≤
      (8*((K:ℝ)+r)+4)*mass b r := by sorry
def gap (G H : List ℕ) (y : ℝ) := log (F (U y) (V y) G / F (U y) (V y) H)
theorem build (b : ℕ → ℤ) (r : ℕ) {K h : ℕ} (hk : h ≤ K) :
    ∃ G H : List ℕ, Legal h G ∧ Legal h H ∧ G.sum = H.sum ∧ G.length = H.length ∧
      (G.sum:ℝ) ≤ (8*((K:ℝ)+r)+4)*mass b r ∧
      ∀ y : ℝ, 0 < y →
      |gap G H y - 2*(1-X y)*X y^K * val b r (X y)| ≤ 4*X y^(2*K) * mass b r := by sorry
theorem signal {x l u M z : ℝ} {K : ℕ} (j : ℕ) (pl : 0 < l) (lx : l ≤ x)
    (xu : x ≤ u) (hu : u < 1) (pm : 0 ≤ M) (budget : 4*u^K*M ≤ 1-u)
    (e : |z - 2*(1-x)*x^K * (-1:ℝ)^j| ≤ 4*x^(2*K) * M) :
    (1-u)*l^K ≤ (-1:ℝ)^j*z := by sorry
theorem choose_cost {L u : ℝ} (h : ℕ) (hl : 1 < L) (hu : 0 < u) (lt : u < 1) :
    ∃ C ≥ h, ∀ r : ℕ, 0 < r → 4*u^(C*r)*L^r ≤ 1-u := by sorry
theorem overhead (C r : ℕ) (hr : 0 < r) :
    8*(((C*r:ℕ):ℝ)+r)+4 ≤ (2*(8*((C:ℝ)+1)+4))^r := by sorry
theorem common {L l u : ℝ} (h : ℕ) (hl : 1 < L) (pl : 0 < l) (pu : 0 < u) (hu : u < 1) :
    ∃ (C : ℕ) (B : ℝ), h ≤ C ∧ 1 < B ∧ ∀ r : ℕ, 0 < r →
      4*u^(C*r)*L^r ≤ 1-u ∧
      (8*(((C*r:ℕ):ℝ)+r)+4)*L^r ≤ B^r ∧
      (B^r)⁻¹ ≤ (1-u)*l^(C*r) := by sorry
theorem alternating {x y : ℝ} (px : 0 < x) (lt : x < y) (ly : y < 1) (h : ℕ) :
    ∃ B : ℝ, 1 < B ∧ ∀ r : ℕ, 0 < r →
      ∃ (G H : List ℕ) (w : ℕ → ℝ), Legal h G ∧ Legal h H ∧ G.sum = H.sum ∧
        G.length = H.length ∧ (G.sum:ℝ) ≤ B^r ∧
        (∀ j, w j ∈ Set.Ioo x y) ∧ (∀ j k, j < k → k ≤ r → w k < w j) ∧
        ∀ j, ∀ z : ℝ, 0 < z → X z = w j → (B^r)⁻¹ ≤ (-1:ℝ)^j*gap G H z := by sorry
end
end Coupon.ChebGraphs
namespace Coupon.ChebAxis
open Real Set GraphField RankWindow RootParam SaddleFamily ChebGraphs
open LogSwitch (Legal)
noncomputable section
def base (h : ℕ) := [2*h]
def point (z : ℝ) := param (exp z)
theorem anti : StrictAnti point := by sorry
theorem onto {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : ∃ z, point z = t := by sorry
variable {h : ℕ} {a b : ℝ}
theorem legal (hh : 2 ≤ h) : even (base h) ∧ 0 < (base h).sum := by sorry
theorem real_gap {G H : List ℕ} (hh : 2 ≤ h) (g : Legal h G) (k : Legal h H) (z : ℝ) :
    gap G H (exp (exp z)-1) = f G z - f H z := by sorry
def density (h : ℕ) (z : ℝ) := deriv (f (base h)) z / (base h).sum
theorem inc (hh : 2 ≤ h) : StrictMono (density h) := by sorry
theorem exact_saddle (hh : 2 ≤ h) (z : ℝ) :
    deriv (f (base h)) z = (base h).sum*density h z := by sorry
theorem value (hh : 2 ≤ h) (ha : 1/2 < a) : ∃ z, density h z = a := by sorry
theorem reflect {x y : ℝ} (h : point y < point x) : x < y := by sorry
theorem samples (hh : 2 ≤ h) (ha : 1/2 < a) (lt : a < b) :
    ∃ B : ℝ, 1 < B ∧ ∀ r : ℕ, 0 < r →
      ∃ (G H : List ℕ) (α : ℕ → ℝ), Legal h G ∧ Legal h H ∧ G.sum = H.sum ∧
        G.length = H.length ∧ (G.sum:ℝ) ≤ B^r ∧
        (∀ j, α j ∈ Ioo a b) ∧ (∀ j k, j < k → k ≤ r → α j < α k) ∧
        ∀ j z, deriv (f (base h)) z = (base h).sum*α j →
          (B^r)⁻¹ ≤ (-1:ℝ)^j*(f G z - f H z) := by sorry
end
end Coupon.ChebAxis
namespace Coupon.ChebScale
open Real Filter Asymptotics
open scoped Topology Classical
noncomputable section
def rate (B : ℝ) := 1/(8*log B)
def steps (B : ℝ) (n : ℕ) := max 1 ⌊rate B*log n⌋₊
def size (B : ℝ) (n : ℕ) := B ^ steps B n
variable {B : ℝ}
theorem pos (b : 1 < B) : 0 < rate B := by sorry
theorem growth (b : 1 < B) :
    Tendsto (fun n : ℕ => rate B*log n) atTop atTop := by sorry
theorem exact_floor (b : 1 < B) : ∀ᶠ n : ℕ in atTop, steps B n = ⌊rate B*log n⌋₊ := by sorry
theorem many (b : 1 < B) :
    ∀ᶠ n : ℕ in atTop, (rate B/2)*log n ≤ steps B n := by sorry
theorem large (b : 1 < B) : Tendsto (size B) atTop atTop := by sorry
theorem bounded (b : 1 < B) : ∀ᶠ n : ℕ in atTop, size B n ^ 8 ≤ (n:ℝ) := by sorry
theorem spare (b : 1 < B) (w : ℝ) (p : 1 ≤ w) :
    ∀ᶠ n : ℕ in atTop, size B n + 2*w + w * size B n ^ 4 ≤ (n:ℝ) := by sorry
theorem little {m q : ℕ → ℕ} {W : ℝ} (b : 1 < B) (w : 0 < W)
    (u : ∀ᶠ n : ℕ in atTop, (q n:ℝ)+1 ≤ W*size B n)
    (l : ∀ᶠ n : ℕ in atTop, size B n^4 ≤ (m n:ℝ)) :
    Tendsto (fun i => (m i:ℝ)) atTop atTop ∧
    (fun i => (q i:ℝ)) =o[atTop] (fun i => √(m i:ℝ)) := by sorry
theorem negligible {m q : ℕ → ℕ} {W Q L : ℝ} (b : 1 < B) (_w : 0 < W)
    (u : ∀ᶠ n : ℕ in atTop, (q n:ℝ)+1 ≤ W*size B n)
    (l : ∀ᶠ n : ℕ in atTop, size B n^4 ≤ (m n:ℝ)) (pq : 0 ≤ Q) (pl : 0 ≤ L) :
    ∀ᶠ n : ℕ in atTop, 2*(Q*((q n:ℝ)+1)^2/m n+2*L/√(m n:ℝ)) < (size B n)⁻¹ := by sorry
end
end Coupon.ChebScale
namespace Coupon.ChebFill
open Real Filter Set GraphField ChebAxis ChebScale SaddleFamily
open EventualPadding (coeff)
open LogSwitch (Legal)
open scoped Topology Classical
noncomputable section
variable {B : ℝ} {h n : ℕ}
def blocks (h s n : ℕ) := (n-s-2*h)/(2*h)
def rest (h s n : ℕ) := (n-s-2*h)%(2*h)+2*h
theorem split (_hh : 2 ≤ h) (s : ℕ) (en : n % 2 = 0) (es : s%2 = 0)
    (hs : s+2*h ≤ n) :
    blocks h s n*(base h).sum + (s + rest h s n) = n ∧ Legal h [rest h s n] := by sorry
theorem budgets (b : 1 < B) (hh : 2 ≤ h) {s : ℕ → ℕ}
    (sz : ∀ n, (s n:ℝ) ≤ size B n) :
    ∀ᶠ n : ℕ in atTop, s n+2*h ≤ n ∧
      (((s n + rest h (s n) n:ℕ):ℝ)+1 ≤ (4*(h:ℝ)+2)*size B n) ∧
        size B n ^ 4 ≤ (blocks h (s n) n:ℝ) := by sorry
theorem floor_error {a b α : ℝ} {m r w : ℕ} (p : 1/2 < a) (x : α ∈ Icc a b)
    (eq : m*w+r = n) :
    |(⌊(n:ℝ)*α⌋₊:ℝ) - m*w*α| ≤ (b+1)*(r+1:ℝ) := by sorry
theorem approximation {a b : ℝ} {s : ℕ → ℕ}
    (hb : 1 < B) (hh : 2 ≤ h) (ha : 1/2 < a) (hab : a ≤ b)
    (sz : ∀ n, (s n:ℝ) ≤ size B n) :
    ∀ᶠ n in atTop,
      let m := blocks h (s n) n
      let e := rest h (s n) n
      s n+2*h ≤ n ∧
      ∀ v : List ℕ, even v → v.sum = s n + e → m*(base h).sum+v.sum = n →
      ∀ α ∈ Icc a b, ∀ z : ℝ, deriv (f (base h)) z = (base h).sum*α →
        let d := ⌊(n:ℝ)*α⌋₊
        0 < coeff (pad (base h) v m) d ∧
        2*|log (coeff (pad (base h) v m) d) -
          PaddingError.mainTerm (f (base h)) (f v) m d z| < (size B n)⁻¹ := by sorry
end
end Coupon.ChebFill
namespace Coupon.ChebSign
open Real Filter Set GraphField ChebAxis ChebScale ChebFill SaddleFamily
open LogSwitch (Legal)
open EventualPadding (coeff)
open scoped Topology Classical
noncomputable section
theorem stable {x y t u v δ : ℝ} {j : ℕ}
    (e : 2*|x-(u+t)| < δ) (f : 2*|y-(v+t)| < δ)
    (h : δ ≤ (-1:ℝ)^j*(u-v)) : 0 < (-1:ℝ)^j*(x-y) := by sorry
theorem even_of_legal {h : ℕ} {g : List ℕ} (hh : 2 ≤ h) (hg : Legal h g) : even g := by sorry
theorem translated {h m d : ℕ} {g e : List ℕ} (eg : even g) (ee : even e) (z : ℝ) :
    PaddingError.mainTerm (f (base h)) (f (g++e)) m d z =
      f g z + PaddingError.mainTerm (f (base h)) (f e) m d z := by sorry
def draws (n : ℕ) (α : ℝ) := ⌊(n:ℝ)*α⌋₊
theorem padded {h : ℕ} {a b : ℝ} (hh : 2 ≤ h) (ha : 1/2 < a) (lt : a < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, n%2 = 0 →
      ∃ (G H : List ℕ) (r : ℕ) (α : ℕ → ℝ), c*log n ≤ r ∧ Legal h G ∧ Legal h H ∧
        G.sum = n ∧ H.sum = n ∧ G.length = H.length ∧
        (∀ j, α j ∈ Ioo a b) ∧ (∀ j k, j < k → k ≤ r → α j < α k) ∧
        ∀ j, 0 < coeff G (draws n (α j)) ∧ 0 < coeff H (draws n (α j)) ∧
          0 < (-1:ℝ)^j * (log (coeff G (draws n (α j))) - log (coeff H (draws n (α j)))) := by sorry
end
end Coupon.ChebSign
