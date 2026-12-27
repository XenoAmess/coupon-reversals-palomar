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
public import Mathlib.Analysis.Complex.RemovableSingularity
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
theorem family (p : PathSlope.Path P Q i u c δ) {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1)
    {α : ℂ} (h : α ∈ ball (centers a i:ℂ) (δ*c/8)) {b : ℝ} (bp : 0 < b)
    (bd : b ≤ δ/(4*size a i)) :
    Local (L P Q w) (p.Z w α) b (c/2) (coef u 3) (coef u 2) (n*size a i) := by sorry
variable {f : ℂ → ℂ} {z : ℂ} {b v M V R : ℝ}
theorem decay (p : Local f z b v M V R) (θ : ℝ) (h : |θ| ≤ b) :
    ‖Complex.exp (CubicTaylor.phase f z θ)‖ ≤ Real.exp (-(v*R)*θ^2/4) := by sorry
theorem gaussian (p : Local f z b v M V R) :
    ‖localMass f z b - 1 / scale f z‖ ≤
      (16*M/(v^2*R))/(2*π) + 1/(π*b*v*R)*Real.exp (-(v*R)*b^2/2) := by sorry
theorem square (p : Local f z b v M V R) : scale f z ≠ 0 ∧
    ‖(scale f z)^2‖ ≤ (2*π*V)*R := by sorry
open RelativeError
def cost (C d v M V : ℝ) := total C v d v M * √(2*π*V)
theorem relative_mass {N H C d : ℝ}
    (p : Local f z b v M V (N*H)) (hn : 1 ≤ N) (hH : 0 < H)
    (hC : 0 ≤ C) (h : H ≤ 1+C*Real.log N) (hd : 0 < d) (hb : d/H ≤ b) (hp : 0 < V) :
    ‖localMass f z b * scale f z - 1‖ ≤ cost C d v M V / √(N*H) := by sorry
theorem lower (p : Local f z b v M V R)
    (e : ‖localMass f z b * scale f z - 1‖ ≤ 1/2) :
    localMass f z b ≠ 0 ∧ ‖localMass f z b‖⁻¹ ≤ 2*√(2*π*V*R) := by sorry
theorem nonzero {N H C d : ℝ}
    (p : Local f z b v M V (N*H)) (hn : 1 ≤ N) (hH : 1 ≤ H)
    (hC : 0 ≤ C) (h : H ≤ 1+C*Real.log N) (hd : 0 < d) (hb : d/H ≤ b) (hp : 0 < V)
    (hnn : 4*cost C d v M V ^ 2 < N) :
    ‖localMass f z b * scale f z - 1‖ < 1/2 := by sorry
def raw (f : ℂ → ℂ) (t z : ℂ) (θ : ℝ) :=
  Complex.exp (f (z+Complex.I*θ) - t*(z+Complex.I*θ))
def J (f : ℂ → ℂ) (t z : ℂ) (b : ℝ) :=
  (∫ θ : ℝ in -b..b, raw f t z θ) / (2*(π:ℂ))
theorem point (f : ℂ → ℂ) (z : ℂ) (θ : ℝ) :
    raw f (deriv f z) z θ =
      Complex.exp (f z - deriv f z*z) * Complex.exp (CubicTaylor.phase f z θ) := by sorry
theorem factor (f : ℂ → ℂ) (z : ℂ) (b : ℝ) :
    J f (deriv f z) z b = Complex.exp (f z - deriv f z*z) * localMass f z b := by sorry
theorem raw_nonzero (p : Local f z b v M V R)
    (e : ‖localMass f z b * scale f z - 1‖ ≤ 1/2) :
    J f (deriv f z) z b ≠ 0 := by sorry
end
end Coupon.PathGaussian
namespace Coupon.PathBoundary
open Real Set Metric MeasureTheory PathGaussian
open scoped Interval Topology
noncomputable section
theorem width {N H δ K : ℝ} (h : 1 ≤ Real.log N) (hH : 1 ≤ H)
    (l : Real.log N ≤ K*H) (u : H ≤ 1+Real.log N) (hp : 0 < δ) (hk : 0 < K) :
    0 < δ/8/Real.log N ∧ δ/(8*K)/H ≤ δ/8/Real.log N ∧ δ/8/Real.log N ≤ δ/(4*H) := by sorry
def edge (f : ℂ → ℂ) (t z s : ℂ) (b : ℝ) :=
  s / Complex.I * ((raw f t z b - raw f t z (-b)) / (2*(π:ℂ))) / J f t z b
variable {f : ℂ → ℂ} {z : ℂ} {b v M V R : ℝ}
theorem cancel (f : ℂ → ℂ) (z s : ℂ) (b : ℝ) :
    edge f (deriv f z) z s b =
      s / Complex.I * ((Complex.exp (CubicTaylor.phase f z b) -
        Complex.exp (CubicTaylor.phase f z (-b))) / (2*(π:ℂ))) / localMass f z b := by sorry
theorem bound (p : Local f z b v M V R) (s : ℂ)
    (e : ‖localMass f z b * scale f z - 1‖ ≤ 1/2) :
    ‖edge f (deriv f z) z s b‖ ≤
      ‖s‖ * (2*Real.exp (-(v*R)*b^2/4)/(2*π)) * (2*√(2*π*V*R)) := by sorry
open RelativeError
def rate (N k : ℝ) := Real.exp (-(k*N/Real.log N))
theorem absorb {N H k : ℝ} (hn : 1 ≤ N) (hl : 1 ≤ Real.log N)
    (hh : 1 ≤ H) (h : H ≤ 1+Real.log N) (hk : 0 < k) :
    √(N*H)*Real.exp (-(k*N/H)) ≤ budget 1 (k/2) * rate N (k/4) := by sorry
theorem shrink {N H d : ℝ} (hn : 1 ≤ N) (hl : 1 ≤ Real.log N)
    (hh : 1 ≤ H) (h : H ≤ 1+Real.log N) (hv : 0 < v) (hd : 0 < d) (hb : d/H ≤ b) :
    √(N*H)*Real.exp (-(v*(N*H))*b^2/4) ≤
      budget 1 (v*d^2/4/2) * rate N (v*d^2/4/4) := by sorry
def multiplier (v V d U : ℝ) :=
  U * (2/(2*π)) * (2*√(2*π*V)) * budget 1 (v*d^2/4/2)
theorem exponential_edge {N H d U : ℝ} (p : Local f z b v M V (N*H))
    (s : ℂ) (hs : ‖s‖ ≤ U) (hn : 1 ≤ N) (hl : 1 ≤ Real.log N)
    (hh : 1 ≤ H) (h : H ≤ 1+Real.log N) (hd : 0 < d) (hb : d/H ≤ b)
    (e : ‖localMass f z b * scale f z - 1‖ ≤ 1/2) (hV : 0 < V) :
    ‖edge f (deriv f z) z s b‖ ≤ multiplier v V d U * rate N (v*d^2/4/4) := by sorry
open UniformSaddle ConvexFamily PathSlope
theorem movement {a u c δ K : ℝ} {n : ℕ} {P Q : Model n} {i : Ici a}
    (p : PathSlope.Path P Q i u c δ) {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1)
    {α : ℂ} (h : α ∈ ball (centers a i:ℂ) (δ*c/8)) (hl : 1 ≤ Real.log n)
    (l : Real.log n ≤ K*size a i) (upper : size a i ≤ 1+Real.log n) (hk : 0 < K)
    (hnn : 4*cost 1 (δ/(8*K)) (c/2) (coef u 3) (coef u 2) ^ 2 < n) :
    let z := p.Z w α
    let b := δ/8/Real.log n
    let d := δ/(8*K)
    J (L P Q w) (n*α) z b ≠ 0 ∧
    ‖edge (L P Q w) (n*α) z (speed P Q w z) b‖ ≤
      multiplier (c/2) (coef u 2) d (4*coef u 1/c) * rate n (c/2*d^2/4/4) := by sorry
end
end Coupon.PathBoundary
namespace Coupon.PathDerivative
open Set Filter Metric MeasureTheory Real PathGaussian PathBoundary
open scoped Interval Topology
noncomputable section
theorem under {F D : ℝ → ℝ → ℂ} {a b : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc (0:ℝ) 1 ×ˢ [[a,b]]))
    (hD : ContinuousOn (Function.uncurry D) (Icc (0:ℝ) 1 ×ˢ [[a,b]]))
    (hd : ∀ u ∈ Ioo (0:ℝ) 1, ∀ θ ∈ [[a,b]], HasDerivAt (fun z => F z θ) (D u θ) u)
    {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) :
    IntervalIntegrable (D w) volume a b ∧
    HasDerivAt (fun z => ∫ θ in a..b, F z θ) (∫ θ in a..b, D w θ) w := by sorry
def twist (f : ℂ → ℂ) (t z : ℂ) (θ : ℝ) :=
  raw f t z θ * ((deriv f (z+Complex.I*θ) - t)*Complex.I)
theorem angular (f : ℂ → ℂ) (t z : ℂ) (θ : ℝ)
    (h : DifferentiableAt ℂ f (z+Complex.I*θ)) :
    HasDerivAt (raw f t z) (twist f t z θ) θ := by sorry
open FamilyLog LogConjugate ConvexFamily UniformSaddle PathSlope
variable {n : ℕ} (P Q : Model n)
def gap (z : ℂ) := F (params Q) z - F (params P) z
def delta (t : ℂ) (Z S : ℝ → ℂ) (w θ : ℝ) :=
  raw (L P Q w) t (Z w) θ * gap P Q (Z w+Complex.I*θ) +
    S w / Complex.I * twist (L P Q w) t (Z w) θ
theorem parameter (t : ℂ) (Z S : ℝ → ℂ) (w θ x : ℝ)
    (p : HasDerivAt Z (S w) w) (small : ‖Z w+Complex.I*θ-x‖ < 1/16) :
    HasDerivAt (fun u => raw (L P Q u) t (Z u) θ) (delta P Q t Z S w θ) w := by sorry
theorem composed {E : Type} [TopologicalSpace E] {A : Set E} {z : E → ℂ}
    (R : Model n) (hz : ContinuousOn z A)
    (h : ∀ x ∈ A, ∃ r : ℝ, ‖z x - r‖ < 1/16) (j : ℕ) :
    ContinuousOn (fun x => iteratedDeriv j (F (params R)) (z x)) A := by sorry
theorem mixed {E : Type} [TopologicalSpace E] {A : Set E} {z : E → ℂ} {g : E → ℝ}
    (hz : ContinuousOn z A) (hg : ContinuousOn g A)
    (h : ∀ x ∈ A, ∃ r : ℝ, ‖z x - r‖ < 1/16) (j : ℕ) :
    ContinuousOn (fun x => iteratedDeriv j (L P Q (g x)) (z x)) A := by sorry
variable {P Q}
theorem velocity_cont {a u c δ : ℝ} {i : Ici a} (p : PathSlope.Path P Q i u c δ)
    {α : ℂ} (h : α ∈ ball (centers a i:ℂ) (δ*c/8)) :
    ContinuousOn (fun w => speed P Q w (p.Z w α)) (Icc (0:ℝ) 1) := by sorry
def box (b : ℝ) := Icc (0:ℝ) 1 ×ˢ [[-b,b]]
def path (Z : ℝ → ℂ) (x : ℝ × ℝ) := Z x.1 + Complex.I*x.2
def values (P Q : Model n) (t : ℂ) (Z : ℝ → ℂ) (w : ℝ) := raw (L P Q w) t (Z w)
def twists (P Q : Model n) (t : ℂ) (Z : ℝ → ℂ) (w : ℝ) := twist (L P Q w) t (Z w)
def main (P Q : Model n) (t : ℂ) (Z : ℝ → ℂ) (w θ : ℝ) :=
  values P Q t Z w θ * gap P Q (Z w+Complex.I*θ)
variable {b : ℝ} {Z S : ℝ → ℂ}
theorem joint (P Q : Model n) (t : ℂ)
    (hz : ContinuousOn Z (Icc (0:ℝ) 1)) (hs : ContinuousOn S (Icc (0:ℝ) 1))
    (h : ∀ x ∈ box b, ∃ r : ℝ, ‖path Z x - r‖ < 1/16) :
    ContinuousOn (Function.uncurry (values P Q t Z)) (box b) ∧
    ContinuousOn (Function.uncurry (main P Q t Z)) (box b) ∧
    ContinuousOn (Function.uncurry (twists P Q t Z)) (box b) ∧
    ContinuousOn (Function.uncurry (delta P Q t Z S)) (box b) := by sorry
def inserted (f G : ℂ → ℂ) (t z : ℂ) (b : ℝ) :=
  ((∫ θ : ℝ in -b..b, raw f t z θ * G (z+Complex.I*θ)) / (2*(π:ℂ))) / J f t z b
theorem transport (P Q : Model n) (t : ℂ)
    (hz : ContinuousOn Z (Icc (0:ℝ) 1)) (hs : ContinuousOn S (Icc (0:ℝ) 1))
    (h : ∀ x ∈ box b, ∃ r : ℝ, ‖path Z x - r‖ < 1/16)
    (dz : ∀ w ∈ Ioo (0:ℝ) 1, HasDerivAt Z (S w) w)
    {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) (ne : J (L P Q w) t (Z w) b ≠ 0) :
    let f := L P Q w
    let z := Z w
    HasDerivAt (fun u => J (L P Q u) t (Z u) b)
      ((inserted f (gap P Q) t z b + edge f t z (S w) b) * J f t z b) w := by sorry
theorem arc {a u c δ : ℝ} {i : Ici a} (p : PathSlope.Path P Q i u c δ)
    {α : ℂ} (h : α ∈ ball (centers a i:ℂ) (δ*c/8)) (hb : 0 < b)
    (bd : b ≤ δ/(4*size a i)) :
    ∀ x ∈ box b, ∃ r : ℝ, ‖path (fun w => p.Z w α) x - r‖ < 1/16 := by sorry
theorem actual {a u c δ : ℝ} {i : Ici a} (p : PathSlope.Path P Q i u c δ)
    {α : ℂ} (h : α ∈ ball (centers a i:ℂ) (δ*c/8)) (hb : 0 < b)
    (bd : b ≤ δ/(4*size a i)) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1)
    (ne : J (L P Q w) (n*α) (p.Z w α) b ≠ 0) :
    let z := p.Z w α
    let f := L P Q w
    let t := (n:ℂ)*α
    HasDerivAt (fun v => J (L P Q v) t (p.Z v α) b)
      ((inserted f (gap P Q) t z b + edge f t z (speed P Q w z) b) * J f t z b) w := by sorry
end
end Coupon.PathDerivative
