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
public import Mathlib.Analysis.Complex.RemovableSingularity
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
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
end
end Coupon.ConvexFamily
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
namespace Coupon.RelativeError
open Real
noncomputable section
def budget (C b : ℝ) := 27*(1+2*C)^4/b^3
def total (C b d v M : ℝ) :=
  budget C (b*d^2/2) + (16*M/v^2/(2*π) + 1/(π*d*v)*budget C (v*d^2/2))
end
end Coupon.RelativeError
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
namespace Coupon.RemoteRoots
open Real Set LogSwitch ContourAnalytic
noncomputable section
def disc (w : ℂ) := (1-w)*(1+3*w)
def up (w : ℂ) := (1-w+principalRoot (disc w))/2
def down (w : ℂ) := (1-w-principalRoot (disc w))/2
def largeRoot (t : ℂ) := Complex.exp t * up (Complex.exp (-t))
def smallRoot (t : ℂ) := Complex.exp t * down (Complex.exp (-t))
def ratio (t : ℂ) := -smallRoot t / largeRoot t
end
end Coupon.RemoteRoots
namespace Coupon.RootParam
open Real Set Filter Coupon.LogSwitch
open scoped Topology ContDiff
noncomputable def param (t : ℝ) : ℝ := X (exp t - 1)
noncomputable def back (x : ℝ) : ℝ := (1 - √x)^2 / √x
end Coupon.RootParam
namespace Coupon.RootSmall
open Real Set Filter LogSwitch
open scoped Topology Asymptotics
noncomputable section
def u (t : ℝ) := U (exp t - 1)
def rho (t : ℝ) := -V (exp t - 1) / u t
def gap (y : ℝ) := √(y^2 + 4*y)
variable {t y : ℝ}
def correction (l : ℕ) (g : List ℕ) (q : ℝ) :=
  q^l * (g.map fun j => 1 + q^j).prod
end
end Coupon.RootSmall
namespace Coupon.PathSlope
open Filter Set Metric ConvexFamily
open scoped Topology
noncomputable section
open UniformSaddle LogConjugate QuantInverse FamilyLog
def L {n : ℕ} (P Q : Model n) (w : ℝ) := blend w (params P) (params Q)
def D {n : ℕ} (P Q : Model n) (z : ℂ) := deriv (F (params Q)) z - deriv (F (params P)) z
structure Path {a : ℝ} {n : ℕ} (P Q : Model n) (base : Ici a) (floor k rad : ℝ) where
  hn : 0 < n
  hu : 0 < floor
  hc : 0 < k
  hd : 0 < rad
  hr : rad ≤ 1/64
  hs : 2*coef floor 3*rad ≤ k
  X : ℝ → Ici a → ℝ
  Z : ℝ → ℂ → ℂ
  data : ∀ w ∈ Icc (0:ℝ) 1, ConvexFamily.Estimates a floor k rad w P Q (X w) (Z w)
variable {a u c δ : ℝ} {n : ℕ} {P Q : Model n} {i : Ici a}
  (p : Path P Q i u c δ) {w : ℝ} {α : ℂ}
def speed {n : ℕ} (P Q : Model n) (w : ℝ) (z : ℂ) :=
  -D P Q z / deriv (deriv (L P Q w)) z
end
end Coupon.PathSlope
namespace Coupon.PathGaussian
open Real Set Metric MeasureTheory UniformSaddle ConvexFamily PathSlope
open scoped Interval Topology
noncomputable section
def localMass (f : ℂ → ℂ) (z : ℂ) (b : ℝ) :=
  (∫ θ : ℝ in -b..b, Complex.exp (CubicTaylor.phase f z θ)) / (2*(π:ℂ))
def scale (f : ℂ → ℂ) (z : ℂ) :=
  ContourAnalytic.principalRoot (2*(π:ℂ)*deriv (deriv f) z)
structure Local (f : ℂ → ℂ) (z : ℂ) (b v M V R : ℝ) : Prop where
  positive : 0 < v
  third : 0 ≤ M
  order : 0 < R
  length : 0 < b
  small : M*b ≤ v/4
  lower : v*R ≤ (deriv (deriv f) z).re
  upper : ‖deriv (deriv f) z‖ ≤ V*R
  domain : ∃ r : ℝ, b < r ∧ DifferentiableOn ℂ f (ball z r)
  bound : ∀ w ∈ closedBall z b, ‖deriv (deriv (deriv f)) w‖ ≤ M*R
variable {a u c δ : ℝ} {n : ℕ} {P Q : Model n} {i : Ici a}
variable {f : ℂ → ℂ} {z : ℂ} {b v M V R : ℝ}
open RelativeError
def cost (C d v M V : ℝ) := total C v d v M * √(2*π*V)
def raw (f : ℂ → ℂ) (t z : ℂ) (θ : ℝ) :=
  Complex.exp (f (z+Complex.I*θ) - t*(z+Complex.I*θ))
def J (f : ℂ → ℂ) (t z : ℂ) (b : ℝ) :=
  (∫ θ : ℝ in -b..b, raw f t z θ) / (2*(π:ℂ))
end
end Coupon.PathGaussian
namespace Coupon.PathBoundary
open Real Set Metric MeasureTheory PathGaussian
open scoped Interval Topology
noncomputable section
def edge (f : ℂ → ℂ) (t z s : ℂ) (b : ℝ) :=
  s / Complex.I * ((raw f t z b - raw f t z (-b)) / (2*(π:ℂ))) / J f t z b
variable {f : ℂ → ℂ} {z : ℂ} {b v M V R : ℝ}
open RelativeError
def rate (N k : ℝ) := Real.exp (-(k*N/Real.log N))
def multiplier (v V d U : ℝ) :=
  U * (2/(2*π)) * (2*√(2*π*V)) * budget 1 (v*d^2/4/2)
open UniformSaddle ConvexFamily PathSlope
end
end Coupon.PathBoundary
namespace Coupon.PathDerivative
open Set Filter Metric MeasureTheory Real PathGaussian PathBoundary
open scoped Interval Topology
noncomputable section
def twist (f : ℂ → ℂ) (t z : ℂ) (θ : ℝ) :=
  raw f t z θ * ((deriv f (z+Complex.I*θ) - t)*Complex.I)
open FamilyLog LogConjugate ConvexFamily UniformSaddle PathSlope
variable {n : ℕ} (P Q : Model n)
def gap (z : ℂ) := F (params Q) z - F (params P) z
def delta (t : ℂ) (Z S : ℝ → ℂ) (w θ : ℝ) :=
  raw (L P Q w) t (Z w) θ * gap P Q (Z w+Complex.I*θ) +
    S w / Complex.I * twist (L P Q w) t (Z w) θ
variable {P Q}
def box (b : ℝ) := Icc (0:ℝ) 1 ×ˢ [[-b,b]]
def path (Z : ℝ → ℂ) (x : ℝ × ℝ) := Z x.1 + Complex.I*x.2
def values (P Q : Model n) (t : ℂ) (Z : ℝ → ℂ) (w : ℝ) := raw (L P Q w) t (Z w)
def twists (P Q : Model n) (t : ℂ) (Z : ℝ → ℂ) (w : ℝ) := twist (L P Q w) t (Z w)
def main (P Q : Model n) (t : ℂ) (Z : ℝ → ℂ) (w θ : ℝ) :=
  values P Q t Z w θ * gap P Q (Z w+Complex.I*θ)
variable {b : ℝ} {Z S : ℝ → ℂ}
def inserted (f G : ℂ → ℂ) (t z : ℂ) (b : ℝ) :=
  ((∫ θ : ℝ in -b..b, raw f t z θ * G (z+Complex.I*θ)) / (2*(π:ℂ))) / J f t z b
end
end Coupon.PathDerivative
namespace Coupon.PathLog
open Set Filter Metric MeasureTheory Real PathGaussian PathBoundary PathDerivative
open scoped Interval Topology
noncomputable section
def logJ (f : ℂ → ℂ) (t z : ℂ) (b : ℝ) := f z - t*z + Complex.log (localMass f z b)
open UniformSaddle ConvexFamily PathSlope FamilyLog LogConjugate
variable {a u c δ b : ℝ} {n : ℕ} {P Q : Model n} {i : Ici a} {α : ℂ}
def phase (P Q : Model n) (t : ℂ) (Z : ℝ → ℂ) (w : ℝ) :=
  L P Q w (Z w) - t*Z w
def term (P Q : Model n) (t : ℂ) (Z : ℝ → ℂ) (b w : ℝ) :=
  inserted (L P Q w) (gap P Q) t (Z w) b
def moving (P Q : Model n) (t : ℂ) (Z : ℝ → ℂ) (b w : ℝ) :=
  edge (L P Q w) t (Z w) (speed P Q w (Z w)) b
end
end Coupon.PathLog
namespace Coupon.PathAverage
open Real Set Metric MeasureTheory PathGaussian PathDerivative
open scoped Interval Topology
noncomputable section
def weight (f : ℂ → ℂ) (z : ℂ) (θ : ℝ) := Complex.exp (CubicTaylor.phase f z θ)
def eval (G : ℂ → ℂ) (z : ℂ) (θ : ℝ) := G (z+Complex.I*θ)
def avg (f G : ℂ → ℂ) (z : ℂ) (b : ℝ) :=
  ((∫ θ in -b..b, weight f z θ * eval G z θ) / (2*(π:ℂ))) / localMass f z b
variable {f G : ℂ → ℂ} {z : ℂ} {b v M V R : ℝ}
def gain (v V : ℝ) := √(π/(v/8)*(2*π*V))/π
end
end Coupon.PathAverage
namespace Coupon.PathGap
open Real Set Metric ConvexFamily RemoteRoots FamilyLog LogConjugate PathDerivative
noncomputable section
def atom (j : ℕ) (z : ℂ) :=
  Complex.log (1+ratio (Complex.exp z)^j)
def sum (g : List ℕ) (z : ℂ) := (g.map fun j => atom j z).sum
variable {n : ℕ} (P Q : Model n)
open PathSlope UniformSaddle
open scoped Interval
def last (g : List ℕ) (k : ℕ) := g.filter fun j => k ≤ j
def mult (A B : List ℕ) (j : ℕ) := (A.count j:ℂ) - B.count j
end
end Coupon.PathGap
namespace Coupon.PathPoint
open Real Set Metric RemoteRoots PathGap
noncomputable section
def D := 2*exp 1
def size (x : ℝ) := D*exp (-x)
def logMode (j : ℕ) (t : ℂ) := Complex.log (1+ratio t^j)
end
end Coupon.PathPoint
namespace Coupon.PathShift
open Real Set Metric ConvexFamily PathSlope UniformSaddle
open scoped Topology Interval
noncomputable section
variable {a u c δ : ℝ} {n : ℕ} {P Q : Model n} {i : Ici a} {w : ℝ} {α : ℂ}
open Filter
end
end Coupon.PathShift
namespace Coupon.PathMode
open Set Filter Metric Real PathAverage UniformSaddle PathGaussian PathDerivative PathSlope ConvexFamily
open scoped Topology Interval
noncomputable section
def width (N : ℝ) := N^(-(2/5:ℝ))
def err (v N : ℝ) := exp (-(v/8*N^(1/5:ℝ)))
variable {a u c δ K b : ℝ} {n : ℕ} {P Q : Model n} {i : Ici a} {α : ℂ} {w : ℝ}
def angle (δ : ℝ) (n : ℕ) := δ/8/Real.log n
def mode (P Q : Model n) (j : ℕ) (α : ℂ) (Z : ℝ → ℂ) (b w : ℝ) :=
  inserted (L P Q w) (PathGap.atom j) (n*α) (Z w) b
end
end Coupon.PathMode
namespace Coupon.PathAssembly
open Real Set Filter Metric MeasureTheory PathAverage PathGaussian PathDerivative PathSlope
open ConvexFamily UniformSaddle PathMode PathGap
open scoped Interval Topology
noncomputable section
variable {a u c δ b : ℝ} {n : ℕ} {P Q : Model n} {i : Ici a} {α : ℂ} {w : ℝ}
def residue (P Q : Model n) (j : ℕ) (z : ℂ) :=
  sum (last Q.g j) z - sum (last P.g j) z
def rem (P Q : Model n) (j : ℕ) (α : ℂ) (Z : ℝ → ℂ) (b w : ℝ) :=
  inserted (L P Q w) (residue P Q j) (n*α) (Z w) b
end
end Coupon.PathAssembly
namespace Coupon.PathWeight
open Set Filter Metric MeasureTheory Real PathGaussian PathDerivative PathSlope PathMode
open UniformSaddle ConvexFamily PathAssembly PathGap PathLog
open scoped Interval Topology
noncomputable section
variable {a u c δ b : ℝ} {n : ℕ} {P Q : Model n} {i : Ici a} {α : ℂ}
def entry (P Q : Model n) (G : ℂ → ℂ) (α : ℂ) (Z : ℝ → ℂ) (b w : ℝ) :=
  inserted (L P Q w) G (n*α) (Z w) b
def average (P Q : Model n) (j : ℕ) (α : ℂ) (Z : ℝ → ℂ) (b : ℝ) :=
  ∫ w in (0:ℝ)..1, mode P Q j α Z b w
def rest (P Q : Model n) (j : ℕ) (α : ℂ) (Z : ℝ → ℂ) (b : ℝ) :=
  ∫ w in (0:ℝ)..1, rem P Q j α Z b w
end
end Coupon.PathWeight
namespace Coupon.PathEnds
open Set Metric Real PathGaussian PathBoundary PathLog
open ContourAnalytic SaddleArcs ConvexFamily PathSlope UniformSaddle FamilyLog LogConjugate
open scoped Interval
noncomputable section
def kappa (u : ℝ) := (u/2)/(8*π^2)
variable {a u c δ d ε b : ℝ} {i : Ici a} {m : ℕ} {P Q : Model (2*m)}
  {α : ℂ} {w : ℝ}
def outerRate (N u d V : ℝ) :=
  √(2*π*V) * (RelativeError.budget 1 (2*kappa u*d^2/4/2) *
    rate N (2*kappa u*d^2/4/4))
def loss (N u c d : ℝ) :=
  8*outerRate N u d (coef u 2) +
    multiplier (c/2) (coef u 2) d (4*coef u 1/c) * rate N (c/2*d^2/4/4)
end
end Coupon.PathEnds
namespace Coupon.PathRate
open Set Filter Metric Real PathGaussian PathBoundary PathLog PathEnds
open ContourAnalytic SaddleArcs ConvexFamily PathSlope UniformSaddle FamilyLog LogConjugate
open scoped Interval Topology
noncomputable section
def discrepancy {m : ℕ} {P Q : Model (2*m)} {u c δ a : ℝ} {i : Ici a}
    (p : PathSlope.Path P Q i u c δ) (α : ℂ) :=
  let n := 2*m
  LB (B (params Q)) (F (params Q)) (p.Z 1) n α -
    LB (B (params P)) (F (params P)) (p.Z 0) n α -
    (∫ w in (0:ℝ)..1, term P Q (n*α) (fun v => p.Z v α) (δ/8/Real.log n) w)
end
end Coupon.PathRate
namespace Coupon.PathScale
open Real Set Filter Metric MeasureTheory PathGaussian PathDerivative PathSlope PathMode
open UniformSaddle ConvexFamily PathAssembly PathGap PathLog PathWeight
open scoped Interval Topology
noncomputable section
def expansion (j : ℕ) (α : ℂ) := Complex.exp (j*α)
def factor (v V : ℝ) (k r : ℕ) :=
  4*(PathPoint.D^(k+2*(r+1)))*PathAverage.gain v V
def adjust (τ : ℝ) (s : ℕ) (α X : ℂ) :=
  Complex.exp (((τ-1:ℝ):ℂ)*α*(2*s)) * X - 1
def wave (τ : ℝ) (s : ℕ) (α : ℂ) := Complex.exp (-(2:ℂ)*s*τ*α)
def eps (A F : ℕ → ℂ) (τ : ℝ) (k : ℕ) (α T : ℂ) (s : ℕ) :=
  adjust τ s α (expansion (k+2*s) α * F s) + if s=0 then T/A 0 else 0
open ContourAnalytic SaddleArcs FamilyLog LogConjugate
variable {a u c δ : ℝ} {m : ℕ} {P Q : Model (2*m)} {i : Ici a} {α : ℂ}
def delta (P Q : Model (2*m)) (k s : ℕ) := mult Q.g P.g (k+2*s)
def target (p : PathSlope.Path P Q i u c δ) (α : ℂ) :=
  LB (B (params Q)) (F (params Q)) (p.Z 1) (2*m) α -
    LB (B (params P)) (F (params P)) (p.Z 0) (2*m) α
def term (p : PathSlope.Path P Q i u c δ) (k : ℕ) (α : ℂ) (s : ℕ) :=
  average P Q (k+2*s) α (fun v => p.Z v α) (angle δ (2*m))
def leftOver (p : PathSlope.Path P Q i u c δ) (k r : ℕ) (α : ℂ) :=
  expansion k α * (PathRate.discrepancy p α +
    rest P Q (k+2*(r+1)) α (fun v => p.Z v α) (angle δ (2*m)))
def error (p : PathSlope.Path P Q i u c δ) (τ : ℝ) (k r s : ℕ) (α : ℂ) :=
  eps (delta P Q k) (term p k α) τ k α (leftOver p k r α) s
end
end Coupon.PathScale
namespace Coupon.PathUniform
open Real Filter Set Metric UniformSaddle ConvexFamily PathSlope PathMode PathWeight PathScale
open scoped Topology
noncomputable section
def τ (k n : ℕ) := (n:ℝ)/((n:ℝ)-k)
def drift (k : ℕ) (N : ℝ) := 2*k*((1+log N)/N)
end
end Coupon.PathUniform
namespace Coupon.PathHol
open Real Set Metric Filter MeasureTheory
open scoped Topology Interval ComplexConjugate
noncomputable section
variable {U : Set ℂ} {F : ℂ → ℝ → ℂ} {a b : ℝ}
theorem measurable_derivative (hU : IsOpen U)
    (cf : ∀ z ∈ U, ContinuousOn (F z) [[a,b]])
    (df : ∀ t ∈ [[a,b]], DifferentiableOn ℂ (fun z => F z t) U)
    {x : ℂ} (hx : x ∈ U) :
    AEStronglyMeasurable (fun t => deriv (fun z => F z t) x) (volume.restrict (Ι a b)) := by sorry
theorem analytic (hU : IsOpen U)
    (cf : ∀ z ∈ U, ContinuousOn (F z) [[a,b]])
    (df : ∀ t ∈ [[a,b]], DifferentiableOn ℂ (fun z => F z t) U)
    (bound : ∀ x ∈ U, ∃ R C : ℝ, 0 < R ∧ closedBall x R ⊆ U ∧
      ∀ z ∈ closedBall x R, ∀ t ∈ [[a,b]], ‖F z t‖ ≤ C) :
    AnalyticOnNhd ℂ (fun z => ∫ t in a..b, F z t) U := by sorry
theorem rectangle (hU : IsOpen U)
    (cf : ContinuousOn (Function.uncurry F) (U ×ˢ [[a,b]]))
    (df : ∀ t ∈ [[a,b]], DifferentiableOn ℂ (fun z => F z t) U) :
    AnalyticOnNhd ℂ (fun z => ∫ t in a..b, F z t) U := by sorry
open ConvexFamily UniformSaddle PathSlope PathGaussian PathDerivative PathWeight
variable {u c δ r : ℝ} {n : ℕ} {P Q : Model n} {i : Ici a}
  (p : PathSlope.Path P Q i u c δ) {w : ℝ}
theorem theta (hw : w ∈ Icc (0:ℝ) 1)
    {α : ℂ} (h : α ∈ ball (centers a i:ℂ) (δ*c/8))
    (hb : 0 < b) (bd : b ≤ δ/(4*size a i)) {θ : ℝ} (hθ : θ ∈ [[-b,b]]) :
    p.Z w α + Complex.I*θ ∈ ball (p.X w i:ℂ) (1/16) := by sorry
theorem complex_branch (hw : w ∈ Icc (0:ℝ) 1) (hr : r ≤ δ*c/8) :
    AnalyticOnNhd ℂ (p.Z w) (ball (centers a i:ℂ) r) := by sorry
def integrand (P Q : Model n) (w : ℝ) (Z G : ℂ → ℂ) (α : ℂ) (θ : ℝ) :=
  raw (L P Q w) (n*α) (Z α) θ * G (Z α + Complex.I*θ)
theorem local_int (hw : w ∈ Icc (0:ℝ) 1) (hr : r ≤ δ*c/8)
    (hb : 0 < b) (bd : b ≤ δ/(4*size a i))
    {G : ℂ → ℂ} (hg : DifferentiableOn ℂ G (ball (p.X w i:ℂ) (1/16))) :
    AnalyticOnNhd ℂ (fun α => ∫ θ in -b..b, integrand P Q w (p.Z w) G α θ)
      (ball (centers a i:ℂ) r) := by sorry
theorem J_analytic (hw : w ∈ Icc (0:ℝ) 1) (hr : r ≤ δ*c/8)
    (hb : 0 < b) (bd : b ≤ δ/(4*size a i)) :
    AnalyticOnNhd ℂ (fun α => J (L P Q w) (n*α) (p.Z w α) b)
      (ball (centers a i:ℂ) r) := by sorry
theorem entry_analytic (hw : w ∈ Icc (0:ℝ) 1) (hr : r ≤ δ*c/8)
    (hb : 0 < b) (bd : b ≤ δ/(4*size a i))
    (ne : ∀ α ∈ ball (centers a i:ℂ) r, J (L P Q w) (n*α) (p.Z w α) b ≠ 0)
    {G : ℂ → ℂ} (hg : DifferentiableOn ℂ G (ball (p.X w i:ℂ) (1/16))) :
    AnalyticOnNhd ℂ (fun α => entry P Q G α (fun v => p.Z v α) b w)
      (ball (centers a i:ℂ) r) := by sorry
def Valid (C : ℝ) (G : ℂ → ℂ) :=
  ∀ z : ℂ, 12 ≤ (Complex.exp z).re → AnalyticAt ℂ G z ∧ ‖G z‖ ≤ C
structure Good (p : PathSlope.Path P Q i u c δ) (r b : ℝ) : Prop where
  hP : P.l = 0
  hQ : Q.l = 0
  hr : r ≤ δ*c/8
  ht : 16 ≤ u*size a i
  hb : 0 < b
  bd : b ≤ δ/(4*size a i)
  e : ∀ w ∈ Icc (0:ℝ) 1, ∀ α ∈ ball (centers a i:ℂ) r,
    ‖localMass (L P Q w) (p.Z w α) b * scale (L P Q w) (p.Z w α) - 1‖ ≤ 1/2
variable {p}
theorem whole (l : Good p r b) {C : ℝ} {G : ℂ → ℂ} (hc : 0 ≤ C) (hg : Valid C G) :
    AnalyticOnNhd ℂ (fun α => ∫ w in (0:ℝ)..1, entry P Q G α (fun v => p.Z v α) b w)
      (ball (centers a i:ℂ) r) := by sorry
end
end Coupon.PathHol
namespace Coupon.PathConj
open Real Set Metric Filter MeasureTheory PathHol PathGaussian PathDerivative PathSlope
open UniformSaddle ConvexFamily FamilyLog LogConjugate PathWeight
open scoped Topology Interval ComplexConjugate
noncomputable section
variable {r x b : ℝ}
def Sym (G : ℂ → ℂ) (x r : ℝ) := ∀ z ∈ ball (x:ℂ) r, G (conj z) = conj (G z)
theorem member {z : ℂ} (h : z ∈ ball (x:ℂ) r) : conj z ∈ ball (x:ℂ) r := by sorry
theorem reflect {G : ℂ → ℂ} (hr : 0 < r)
    (h : AnalyticOnNhd ℂ G (ball (x:ℂ) r))
    (re : ∀ t : ℝ, (t:ℂ) ∈ ball (x:ℂ) r → conj (G t) = G t) :
    Sym G x r := by sorry
theorem mode_sym (h : 16 ≤ exp x) (j : ℕ) : Sym (PathGap.atom j) x (1/16) := by sorry
variable {a u c δ : ℝ} {n : ℕ} {P Q : Model n} {i : Ici a}
  (p : PathSlope.Path P Q i u c δ) {w : ℝ}
theorem saddle (hw : w ∈ Icc (0:ℝ) 1) (hr : r ≤ δ*c/8) :
    Sym (p.Z w) (centers a i) r := by sorry
theorem flip {g : ℝ → ℂ} (h : ContinuousOn g [[-b,b]])
    (t : ∀ θ ∈ [[-b,b]], conj (g θ) = g (-θ)) :
    conj (∫ θ in -b..b, g θ) = ∫ θ in -b..b, g θ := by sorry
theorem raw_real (hw : w ∈ Icc (0:ℝ) 1)
    (h : (x:ℂ) ∈ ball (centers a i:ℂ) (δ*c/8)) (hb : 0 < b) (bd : b ≤ δ/(4*size a i))
    (θ : ℝ) (hθ : θ ∈ [[-b,b]]) :
    conj (raw (L P Q w) (n*x) (p.Z w x) θ) = raw (L P Q w) (n*x) (p.Z w x) (-θ) := by sorry
variable {p}
theorem entry_real (l : Good p r b) (hw : w ∈ Icc (0:ℝ) 1)
    (h : (x:ℂ) ∈ ball (centers a i:ℂ) r) {C : ℝ} {G : ℂ → ℂ}
    (hg : Valid C G) (sg : Sym G (p.X w i) (1/16)) :
    conj (entry P Q G x (fun v => p.Z v x) b w) = entry P Q G x (fun v => p.Z v x) b w := by sorry
structure Nice (x r : ℝ) (G : ℂ → ℂ) : Prop where
  hol : AnalyticOnNhd ℂ G (ball (x:ℂ) r)
  sym : Sym G x r
theorem average_nice (l : Good p r b) (hr : 0 < r) {C : ℝ} {G : ℂ → ℂ} (hc : 0 ≤ C)
    (hg : Valid C G) (sg : ∀ x : ℝ, 16 ≤ exp x → Sym G x (1/16)) :
    Nice (centers a i) r (fun α => ∫ w in (0:ℝ)..1, entry P Q G α (fun v => p.Z v α) b w) := by sorry
theorem single (j : ℕ) : Valid 1 (PathGap.atom j) := by sorry
theorem list (g : List ℕ) : Valid g.length (PathGap.sum g) := by sorry
theorem list_sym (h : 16 ≤ exp x) (g : List ℕ) : Sym (PathGap.sum g) x (1/16) := by sorry
theorem mode (l : Good p r b) (hr : 0 < r) (j : ℕ) :
    Nice (centers a i) r (fun α => average P Q j α (fun v => p.Z v α) b) := by sorry
theorem tail (l : Good p r b) (hr : 0 < r) (j : ℕ) :
    Nice (centers a i) r (fun α => rest P Q j α (fun v => p.Z v α) b) := by sorry
end
end Coupon.PathConj
namespace Coupon.PathFinal
open Real Set Metric Filter MeasureTheory PathHol PathGaussian PathDerivative PathSlope
open UniformSaddle ConvexFamily FamilyLog LogConjugate PathWeight PathConj
open ContourAnalytic SaddleArcs PathMode PathEnds
open scoped Topology Interval ComplexConjugate
noncomputable section
variable {a u c δ r b : ℝ} {m : ℕ} {P Q : Model (2*m)} {i : Ici a}
  {p : PathSlope.Path P Q i u c δ} {w : ℝ}
def Suitable (p : PathSlope.Path P Q i u c δ) (r w : ℝ) (R : Model (2*m)) :=
  ∀ α ∈ ball (centers a i:ℂ) r,
    ‖IB (B (params R)) (B (params R)) (2*m) (Complex.exp ∘ p.Z w) α *
      gaussian (F (params R)) (p.Z w) α - 1‖ < 1
theorem endpoint (l : Good p r b) (hr : 0 < r) (hw : w ∈ Icc (0:ℝ) 1)
    (R : Model (2*m)) (h : Suitable p r w R) :
    Nice (centers a i) r (LB (B (params R)) (F (params R)) (p.Z w) (2*m)) := by sorry
theorem cutoff {K d : ℝ} (l : Good p r (angle δ (2*m))) (hw : w ∈ Icc (0:ℝ) 1)
    (R : Model (2*m)) (eq : L P Q w = F (params R))
    (hl : 1 ≤ Real.log ((2*m:ℕ):ℝ)) (k : Real.log ((2*m:ℕ):ℝ) ≤ K*size a i)
    (upper : size a i ≤ 1+Real.log ((2*m:ℕ):ℝ)) (hk : 0 < K)
    (hd : d = δ/(8*K)) (h₀ : r ≤ c*d/4) (h₁ : r ≤ kappa u*d/4)
    (h₂ : SaddleDecay.cost u c * r^2 ≤ kappa u*d^2/4)
    (hs : outerRate ((2*m:ℕ):ℝ) u d (coef u 2) ≤ 1/4) :
    Suitable p r w R := by sorry
theorem available {K : ℝ} (a : ℝ) (hu : 0 < u) (hc : 0 < c) (hd : 0 < δ) (hk : 0 < K) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (P Q : Model (2*m)) (i : Ici a) (p : PathSlope.Path P Q i u c δ),
    P.l = 0 → Q.l = 0 → Real.log ((2*m:ℕ):ℝ) ≤ K*size a i →
    size a i ≤ 1+Real.log ((2*m:ℕ):ℝ) →
    Good p r (angle δ (2*m)) ∧ Suitable p r 0 P ∧ Suitable p r 1 Q := by sorry
variable {x : ℝ} {g h : ℂ → ℂ}
theorem constant {v : ℂ} (hv : conj v = v) : Nice x r (fun _ => v) := by sorry
theorem add (g₁ : Nice x r g) (h₁ : Nice x r h) : Nice x r (fun z => g z + h z) := by sorry
theorem sub (g₁ : Nice x r g) (h₁ : Nice x r h) : Nice x r (fun z => g z - h z) := by sorry
theorem mul (g₁ : Nice x r g) (h₁ : Nice x r h) : Nice x r (fun z => g z*h z) := by sorry
theorem cexp (g₁ : Nice x r g) : Nice x r (fun z => Complex.exp (g z)) := by sorry
theorem finite (G : ℕ → ℂ → ℂ) (q : ℕ) (hG : ∀ j, Nice x r (G j)) :
    Nice x r (fun z => ∑ j ∈ Finset.range q, G j z) := by sorry
theorem same (v : Nice x r g) (e : EqOn h g (ball (x:ℂ) r)) : Nice x r h := by sorry
theorem joined (l : Good p r (angle δ (2*m))) (hr : 0 < r)
    (h₀ : Suitable p r 0 P) (h₁ : Suitable p r 1 Q) (k j : ℕ)
    (hk : k%2=0) (head : ∀ t < k, Q.g.count t = P.g.count t) :
    Nice (centers a i) r (PathRate.discrepancy p) ∧
      Nice (centers a i) r (PathScale.leftOver p k j) := by sorry
theorem error (l : Good p r (angle δ (2*m))) (hr : 0 < r)
    (h₀ : Suitable p r 0 P) (h₁ : Suitable p r 1 Q) (τ : ℝ) (k j s : ℕ)
    (hk : k%2=0) (head : ∀ t < k, Q.g.count t = P.g.count t) :
    Nice (centers a i) r (PathScale.error p τ k j s) := by sorry
end
end Coupon.PathFinal
namespace Coupon.PathBand
open Real Set Filter Metric UniformSaddle ConvexFamily PathSlope PathMode
open PathHol PathFinal PathConj
open scoped Topology
noncomputable section
def origin : Ici (1:ℝ) := ⟨1,by simp⟩
def atCenter {u c δ : ℝ} {n : ℕ} {P Q : Model n} (p : PathSlope.Path P Q origin u c δ)
    (i : Ici (1:ℝ)) : PathSlope.Path P Q i u c δ :=
  ⟨p.hn,p.hu,p.hc,p.hd,p.hr,p.hs,p.X,p.Z,p.data⟩
def band (A : ℝ) (j n : ℕ) := Icc (log n/(2*j) + A/2) (log n)
theorem geometry (A : ℝ) (j : ℕ) (hj : 0 < j) :
    ∀ᶠ m : ℕ in atTop, ∀ y ∈ band A j (2*m),
    1 ≤ y ∧ log ((2*m:ℕ):ℝ) ≤ 4*j*(1+y) ∧ y ≤ log ((2*m:ℕ):ℝ) ∧
    ∀ α ∈ ball (y:ℂ) 1, log ((2*m:ℕ):ℝ) ≤ 2*j*α.re+(2*j-j*A) := by sorry
def Conclusion {u c δ : ℝ} {m : ℕ} {P Q : Model (2*m)}
    (p : PathSlope.Path P Q origin u c δ) (k j s : ℕ) (y ε η : ℝ) :=
  let τ := PathUniform.τ k (2*m)
  Nice y ε (PathScale.error p τ k j s) ∧ ∀ α ∈ ball (y:ℂ) ε,
    ‖PathScale.error p τ k j s α‖ < η ∧
    (∑ t ∈ Finset.range (j+1), PathScale.delta P Q k t * PathScale.wave τ t α *
      (1+PathScale.error p τ k j t α)) =
    PathScale.expansion k α * PathScale.target p α
theorem common {u c δ : ℝ} (hu : 0 < u) (hc : 0 < c) (hd : 0 < δ) (hr : δ ≤ 1/64)
    (A : ℝ) (k j s : ℕ) (hp : 0 < k) (hj : 0 < j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop,
      ∀ (P Q : Model (2*m)) (p : PathSlope.Path P Q origin u c δ),
      P.l = 0 → Q.l = 0 → k%2 = 0 → (∀ t < k, Q.g.count t = P.g.count t) →
      P.g.count k < Q.g.count k → ∀ y ∈ band A j (2*m), Conclusion p k j s y ε η := by sorry
theorem together {ι : Type} (T : Finset ι) (h : ι → ℝ → ℝ → ℕ → Prop)
    (shrink : ∀ i r d η m, d ≤ r → h i r η m → h i d η m)
    (ok : ∀ i ∈ T, ∃ r : ℝ, 0 < r ∧ ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop, h i r η m) :
    ∃ r : ℝ, 0 < r ∧ ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop, ∀ i ∈ T, h i r η m := by sorry
def success (u c δ A : ℝ) (j : ℕ) (t : ℕ × ℕ) (r η : ℝ) (m : ℕ) :=
  let k := t.1
  ∀ (P Q : Model (2*m)) (p : PathSlope.Path P Q origin u c δ),
    P.l = 0 → Q.l = 0 → k%2 = 0 → (∀ i < k, Q.g.count i = P.g.count i) →
    P.g.count k < Q.g.count k → ∀ y ∈ band A j (2*m), Conclusion p k j t.2 y r η
theorem verified (A : ℝ) (j : ℕ) (hj : 0 < j) :
    ∃ u c δ ε : ℝ, 0 < ε ∧
    (∀ n : ℕ, 0 < n → ∀ P Q : Model n, Nonempty (PathSlope.Path P Q origin u c δ)) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop,
    ∀ k : ℕ, 0 < k → k < 4*j+4 → ∀ s : ℕ, s ≤ j → success u c δ A j (k,s) ε η m := by sorry
end
end Coupon.PathBand
