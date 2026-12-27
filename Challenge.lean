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
theorem centered (f G : ℂ → ℂ) (z : ℂ) (b : ℝ) :
    inserted f G (deriv f z) z b = avg f G z b := by sorry
variable {f G : ℂ → ℂ} {z : ℂ} {b v M V R : ℝ}
theorem integrable (p : Local f z b v M V R) :
    IntervalIntegrable (weight f z) volume (-b) b := by sorry
theorem mass {F : ℝ → ℂ} {A r : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ A) (hr : 0 < r)
    (h : ∀ θ : ℝ, |θ| ≤ b → ‖F θ‖ ≤ A*exp (-r*θ^2)) :
    ‖(∫ θ in -b..b, F θ) / (2*(π:ℂ))‖ ≤ (A*√(π/r))/(2*π) := by sorry
def gain (v V : ℝ) := √(π/(v/8)*(2*π*V))/π
theorem gain_pos (hv : 0 < v) (hp : 0 < V) : 0 < gain v V := by sorry
theorem normalized (p : Local f z b v M V R)
    (e : ‖localMass f z b * scale f z - 1‖ ≤ 1/2)
    {F : ℝ → ℂ} {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ θ : ℝ, |θ| ≤ b → ‖F θ‖ ≤ A*exp (-(v/8*R)*θ^2)) :
    ‖((∫ θ in -b..b, F θ) / (2*(π:ℂ))) / localMass f z b‖ ≤ A*gain v V := by sorry
theorem bounded (p : Local f z b v M V R)
    (e : ‖localMass f z b * scale f z - 1‖ ≤ 1/2)
    {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ θ : ℝ, |θ| ≤ b → ‖eval G z θ‖ ≤ A) :
    ‖avg f G z b‖ ≤ A*gain v V := by sorry
theorem subtract (p : Local f z b v M V R)
    (e : ‖localMass f z b * scale f z - 1‖ ≤ 1/2) (s : ℂ)
    (h : ContinuousOn (eval G z) [[-b,b]]) :
    s*avg f G z b - 1 =
      ((∫ θ in -b..b, weight f z θ * (s*eval G z θ-1)) / (2*(π:ℂ))) / localMass f z b := by sorry
theorem split {s : ℂ} {A r η : ℝ} (p : Local f z b v M V R)
    (ha : 0 ≤ A) (he : 0 ≤ η) (hr : 0 ≤ r)
    (h : ∀ θ : ℝ, |θ| ≤ b → ‖s*eval G z θ-1‖ ≤ A)
    (m : ∀ θ : ℝ, |θ| ≤ b → |θ| ≤ r → ‖s*eval G z θ-1‖ ≤ η)
    {θ : ℝ} (ht : |θ| ≤ b) :
    ‖weight f z θ*(s*eval G z θ-1)‖ ≤
      (η + A*exp (-(v/8*R)*r^2))*exp (-(v/8*R)*θ^2) := by sorry
theorem uniform {s : ℂ} {A r η : ℝ} (p : Local f z b v M V R)
    (e : ‖localMass f z b * scale f z - 1‖ ≤ 1/2)
    (hg : ContinuousOn (eval G z) [[-b,b]])
    (ha : 0 ≤ A) (he : 0 ≤ η) (hr : 0 ≤ r)
    (h : ∀ θ : ℝ, |θ| ≤ b → ‖s*eval G z θ-1‖ ≤ A)
    (m : ∀ θ : ℝ, |θ| ≤ b → |θ| ≤ r → ‖s*eval G z θ-1‖ ≤ η) :
    ‖s*avg f G z b - 1‖ ≤ (η + A*exp (-(v/8*R)*r^2))*gain v V := by sorry
end
end Coupon.PathAverage
namespace Coupon.PathGap
open Real Set Metric ConvexFamily RemoteRoots FamilyLog LogConjugate PathDerivative
noncomputable section
def atom (j : ℕ) (z : ℂ) :=
  Complex.log (1+ratio (Complex.exp z)^j)
def sum (g : List ℕ) (z : ℂ) := (g.map fun j => atom j z).sum
theorem real_sum (g : List ℕ) (x : ℝ) :
    sum g x = (log (RootSmall.correction 0 g (RootSmall.rho (exp x))):ℂ) := by sorry
variable {n : ℕ} (P Q : Model n)
theorem on_real (hP : P.l = 0) (hQ : Q.l = 0) (x : ℝ) :
    gap P Q x = sum Q.g x - sum P.g x := by sorry
theorem ratio_small {t : ℂ} (ht : 12 ≤ t.re) :
    ‖ratio t‖ ≤ 2 * exp (-t.re) ∧ ‖ratio t‖ ≤ 1/2 := by sorry
theorem slit {q : ℂ} (h : ‖q‖ ≤ 1/2) (j : ℕ) :
    1+q^j ∈ Complex.slitPlane := by sorry
theorem smooth {z : ℂ} (h : 12 ≤ (Complex.exp z).re) (j : ℕ) :
    AnalyticAt ℂ (atom j) z := by sorry
theorem analytic {z : ℂ} (h : 12 ≤ (Complex.exp z).re) (g : List ℕ) :
    AnalyticAt ℂ (sum g) z := by sorry
theorem extension (hP : P.l = 0) (hQ : Q.l = 0) {x : ℝ} (h : 16 ≤ exp x) :
    EqOn (gap P Q) (fun z => sum Q.g z - sum P.g z) (ball (x:ℂ) (1/16)) := by sorry
open PathSlope UniformSaddle
open scoped Interval
theorem actual {a u c δ : ℝ} {i : Ici a} (p : PathSlope.Path P Q i u c δ)
    (hP : P.l = 0) (hQ : Q.l = 0) {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1)
    {α : ℂ} (h : α ∈ ball (centers a i:ℂ) (δ*c/8)) (ht : 16 ≤ u*size a i)
    {b : ℝ} (hb : 0 < b) (bd : b ≤ δ/(4*size a i)) {θ : ℝ} (hθ : θ ∈ [[-b,b]]) :
    let z := p.Z w α + Complex.I*θ
    gap P Q z = sum Q.g z - sum P.g z ∧ 12 ≤ (Complex.exp z).re := by sorry
def last (g : List ℕ) (k : ℕ) := g.filter fun j => k ≤ j
theorem split (g : List ℕ) (k : ℕ) (f : ℕ → ℂ) :
    ((last g k).map f).sum = (g.count k:ℂ)*f k + ((last g (k+1)).map f).sum := by sorry
theorem even_step (g : List ℕ) (k : ℕ) (f : ℕ → ℂ) (hk : k%2=0) (hg : SaddleFamily.even g) :
    ((last g k).map f).sum = (g.count k:ℂ)*f k + ((last g (k+2)).map f).sum := by sorry
def mult (A B : List ℕ) (j : ℕ) := (A.count j:ℂ) - B.count j
theorem before (A B : List ℕ) (k : ℕ) (f : ℕ → ℂ) (h : ∀ j < k, A.count j = B.count j) :
    (A.map f).sum - (B.map f).sum =
      ((last A k).map f).sum - ((last B k).map f).sum := by sorry
theorem partition (A B : List ℕ) (k r : ℕ) (f : ℕ → ℂ)
    (hk : k%2 = 0) (ha : SaddleFamily.even A) (hb : SaddleFamily.even B)
    (h : ∀ j < k, A.count j = B.count j) :
    (A.map f).sum - (B.map f).sum =
      (∑ s ∈ Finset.range r, mult A B (k+2*s) * f (k+2*s)) +
      (((last A (k+2*r)).map f).sum - ((last B (k+2*r)).map f).sum) := by sorry
theorem expansion (hP : P.l = 0) (hQ : Q.l = 0) {x : ℝ} (h : 16 ≤ exp x)
    {z : ℂ} (hz : z ∈ ball (x:ℂ) (1/16)) (k r : ℕ) (hk : k%2=0)
    (head : ∀ j < k, Q.g.count j = P.g.count j) :
    gap P Q z = (∑ s ∈ Finset.range (r+1), mult Q.g P.g (k+2*s) * atom (k+2*s) z) +
      (sum (last Q.g (k+2*(r+1))) z - sum (last P.g (k+2*(r+1))) z) := by sorry
end
end Coupon.PathGap
namespace Coupon.PathPoint
open Real Set Metric RemoteRoots PathGap
noncomputable section
def D := 2*exp 1
def size (x : ℝ) := D*exp (-x)
theorem one {α t : ℂ} (h : 13 ≤ α.re) (ht : ‖t-α‖ ≤ 1) :
    ‖ratio t‖ ≤ size α.re ∧ size α.re ≤ 1/2 ∧
    ‖ratio t * Complex.exp α‖ ≤ D ∧
    ‖ratio t * Complex.exp α - 1‖ ≤ 6*D*size α.re + 2*‖t-α‖ := by sorry
theorem power (j : ℕ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ u : ℂ, ‖u‖ ≤ D → ‖u^j-1‖ ≤ L * ‖u-1‖ := by sorry
theorem linear {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖Complex.log (1+z) - z‖ ≤ 2 * ‖z‖^2 ∧ ‖Complex.log (1+z)‖ ≤ 2*‖z‖ := by sorry
def logMode (j : ℕ) (t : ℂ) := Complex.log (1+ratio t^j)
theorem approximation {j : ℕ} (hj : 0 < j) :
    ∃ C : ℝ, 0 < C ∧ ∀ α t : ℂ, 13 ≤ α.re → ‖t-α‖ ≤ 1 →
      ‖Complex.exp (j*α) * logMode j t‖ ≤ 2*D^j ∧
      ‖Complex.exp (j*α) * logMode j t - 1‖ ≤ C * (size α.re + ‖t-α‖) := by sorry
theorem tail {α z : ℂ} (h : 13 ≤ α.re) (ht : ‖Complex.exp z-α‖ ≤ 1)
    (k : ℕ) (hk : 0 < k) (g : List ℕ) :
    ‖sum (last g k) z‖ ≤ g.length * (2 * size α.re ^ k) := by sorry
end
end Coupon.PathPoint
namespace Coupon.PathShift
open Real Set Metric ConvexFamily PathSlope UniformSaddle
open scoped Topology Interval
noncomputable section
variable {a u c δ : ℝ} {n : ℕ} {P Q : Model n} {i : Ici a} {w : ℝ} {α : ℂ}
theorem center (a : ℝ) {η : ℝ} (hu : 0 < u) (hd : 0 < δ) (hr : δ ≤ 1/64)
    (he : 0 < η) :
    ∃ R : ℝ, ∀ (n : ℕ) (P Q : Model n) (i : Ici a) (p : PathSlope.Path P Q i u c δ),
      P.l = 0 → Q.l = 0 → ∀ w ∈ Icc (0:ℝ) 1, ∀ α ∈ ball (centers a i:ℂ) (δ*c/8),
        R ≤ α.re → ‖Complex.exp (p.Z w α) - α‖ < η := by sorry
theorem shift (p : PathSlope.Path P Q i u c δ) (hw : w ∈ Icc (0:ℝ) 1)
    (h : α ∈ ball (centers a i:ℂ) (δ*c/8))
    {θ : ℝ} (ht : |θ| ≤ δ/(4*size a i)) :
    ‖Complex.exp (p.Z w α + Complex.I*θ) - α‖ ≤
      ‖Complex.exp (p.Z w α) - α‖ + 6*size a i * |θ| ∧
    6*size a i * |θ| ≤ 1/4 := by sorry
open Filter
theorem thin {q : ℝ} (hq : 0 < q) :
    Tendsto (fun N : ℝ => (1+Real.log N) * N^(-q)) atTop (𝓝 0) := by sorry
theorem disk (p : PathSlope.Path P Q i u c δ) (hw : w ∈ Icc (0:ℝ) 1)
    (h : α ∈ ball (centers a i:ℂ) (δ*c/8))
    (hc : ‖Complex.exp (p.Z w α) - α‖ ≤ 1/2)
    {θ : ℝ} (ht : |θ| ≤ δ/(4*size a i)) :
    ‖Complex.exp (p.Z w α + Complex.I*θ) - α‖ ≤ 1 := by sorry
theorem inner {K : ℝ} (a : ℝ) (hu : 0 < u) (hd : 0 < δ) (hr : δ ≤ 1/64)
    (hk : 0 < K) {η : ℝ} (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (P Q : Model n) (i : Ici a) (p : PathSlope.Path P Q i u c δ),
    P.l = 0 → Q.l = 0 → Real.log n ≤ K*size a i → size a i ≤ 1+Real.log n →
    ∀ w ∈ Icc (0:ℝ) 1, ∀ α ∈ ball (centers a i:ℂ) (min 1 (δ*c/8)),
      13 ≤ α.re ∧ PathPoint.size α.re < η ∧ ‖Complex.exp (p.Z w α)-α‖ < η ∧
      ∀ θ : ℝ, |θ| ≤ (n:ℝ)^(-(2/5:ℝ)) →
        |θ| ≤ δ/(4*size a i) ∧ ‖Complex.exp (p.Z w α + Complex.I*θ)-α‖ < η := by sorry
theorem local_mode {K : ℝ} (a : ℝ) (hu : 0 < u) (hd : 0 < δ) (hr : δ ≤ 1/64)
    (hk : 0 < K) {j : ℕ} (hj : 0 < j) {η : ℝ} (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (P Q : Model n) (i : Ici a) (p : PathSlope.Path P Q i u c δ),
    P.l = 0 → Q.l = 0 → Real.log n ≤ K*size a i → size a i ≤ 1+Real.log n →
    ∀ w ∈ Icc (0:ℝ) 1, ∀ α ∈ ball (centers a i:ℂ) (min 1 (δ*c/8)),
      ∀ θ : ℝ, |θ| ≤ δ/(4*size a i) →
      let z := p.Z w α + Complex.I*θ
      ‖Complex.exp (j*α) * PathGap.atom j z‖ ≤ 2*PathPoint.D^j ∧
      (|θ| ≤ (n:ℝ)^(-(2/5:ℝ)) → ‖Complex.exp (j*α) * PathGap.atom j z - 1‖ < η) := by sorry
end
end Coupon.PathShift
