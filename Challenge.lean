module
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Topology.MetricSpace.Thickening
@[expose] public section
noncomputable section
namespace Coupon.DiskEstimates
end Coupon.DiskEstimates
namespace Coupon.AtomStrip
def atom (a : ℝ) (z : ℂ) : ℂ := Complex.exp z + Complex.log (1 + (a : ℂ) * Complex.exp (-Complex.exp z))
end Coupon.AtomStrip
namespace Coupon.LogConjugate
open scoped ComplexConjugate
noncomputable def F (A : List ℝ) (z : ℂ) : ℂ := (A.map (fun a => AtomStrip.atom a z)).sum
end Coupon.LogConjugate
namespace Coupon.FamilyLog
open Metric DiskEstimates LogConjugate
def floorD (u : ℝ) := min (1-Real.exp (-(u/4))) (1/2)
def amplitude (u : ℝ) := Real.exp 1 + (floorD u)⁻¹*3/u
def radius (u : ℝ) := min (u/32) (Real.exp 1)⁻¹
end Coupon.FamilyLog
namespace Coupon.ExactInterpolation
open Real Complex
def coeff (P : ℂ → ℂ) (d : ℕ) : ℂ := iteratedDeriv d P 0 / (d.factorial : ℂ)
def IB (B P : ℂ → ℂ) (n : ℕ) (α t : ℝ) : ℂ := 1 / (2 * (π : ℂ)) * ∫ θ : ℝ in -π..π, P ((t : ℂ) * Complex.exp ((θ : ℂ) * I)) / B t * Complex.exp (-(((n : ℝ) * α : ℝ) : ℂ) * ((θ : ℂ) * I))
def kernel (P : ℂ → ℂ) (d : ℕ) (t θ : ℝ) : ℂ := deriv (circleMap 0 t) θ * (1 / (circleMap 0 t θ)^(d+1) * P (circleMap 0 t θ))
def psi (B : ℂ → ℂ) (z : ℝ) : ℝ := Real.log (B (Real.exp z)).re
def LB (B : ℂ → ℂ) (n : ℕ) (α z : ℝ) : ℝ := psi B z - (n : ℝ) * α * z + Real.log (IB B B n α (Real.exp z)).re
end Coupon.ExactInterpolation
namespace Coupon.LocalGaussian
open Set MeasureTheory
noncomputable def quad (b : ℂ) (θ : ℝ) : ℂ := -b * (θ : ℂ)^2 / 2
end Coupon.LocalGaussian
namespace Coupon.CubicTaylor
open Complex Metric Set LocalGaussian
noncomputable def phase (f : ℂ → ℂ) (z : ℂ) (θ : ℝ) : ℂ := f (z + I*θ) - f z - deriv f z*(I*θ)
end Coupon.CubicTaylor
namespace Coupon.GaussianTail
open Set MeasureTheory LocalGaussian
noncomputable def gauss (b : ℂ) (x : ℝ) := Complex.exp (quad b x)
end Coupon.GaussianTail
namespace Coupon.QuantInverse
open Metric Filter Set
open scoped NNReal Topology
def Controlled (f : ℂ → ℂ) (z₀ a : ℂ) (r : ℝ) : Prop := ∀ z ∈ ball z₀ r, DifferentiableAt ℂ f z ∧ ‖deriv f z - a‖ ≤ ‖a‖ / 2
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
def Branch (f g : ℂ → ℂ) (n x b R ρ : ℝ) : Prop := AnalyticOnNhd ℂ g (ball (b:ℂ) ρ) ∧ (∀ z ∈ ball (x:ℂ) R, f (conj z) = conj (f z)) ∧ ∀ α ∈ ball (b:ℂ) ρ, g α ∈ ball (x:ℂ) R ∧ f (g α) = (n:ℂ)*α ∧ ∀ z ∈ ball (x:ℂ) R, f z = (n:ℂ)*α → z = g α
def tube {ι : Type*} (b : ι → ℝ) (ε : ℝ) : Set ℂ := ⋃ i, ball (b i:ℂ) ε
end Coupon.QuantInverse
namespace Coupon.ArcBound
open Real
noncomputable def ray (R θ : ℝ) : ℂ := R * Complex.exp (θ * Complex.I)
end Coupon.ArcBound
namespace Coupon.RelativeError
open Real
def budget (C b : ℝ) := 27*(1+2*C)^4/b^3
def total (C b d v M : ℝ) := budget C (b*d^2/2) + (16*M/v^2/(2*π) + 1/(π*d*v)*budget C (v*d^2/2))
end Coupon.RelativeError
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
end Coupon.SaddleReal
namespace Coupon.VarianceLower
open Real Coupon.SaddleReal
variable {t t₀ : ℝ}
noncomputable def factor (t : ℝ) := 1 - (1 + t) * exp (-t)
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
namespace Coupon.CycleFactors
open Polynomial Real SaddleFamily
noncomputable def E (j : ℕ) : Polynomial ℝ := (pair j).1.map (Nat.castRingHom ℝ)
noncomputable def angle (j k : ℕ) : ℝ := ((k:ℝ) * π + π/2) / (j:ℝ)
noncomputable def node (j k : ℕ) : ℝ := 2 * cos (angle j k) - 2
noncomputable def nodes (j : ℕ) := (Finset.range j).image (node j)
end Coupon.CycleFactors
namespace Coupon.FamilyFactors
end Coupon.FamilyFactors
namespace Coupon.UniformSaddle
open Metric Set SaddleFamily DiskEstimates LogConjugate FamilyLog QuantInverse
open scoped ComplexConjugate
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
end Coupon.UniformSaddle
namespace Coupon.ContourAnalytic
open Set Filter Metric MeasureTheory Complex Real
open scoped Topology Interval
def rotation (θ : ℝ) : ℂ := Complex.exp ((θ:ℂ) * I)
def phase (n : ℕ) (α : ℂ) (θ : ℝ) : ℂ := Complex.exp (-((n:ℂ)*α) * ((θ:ℂ)*I))
def integrand (B P t : ℂ → ℂ) (n : ℕ) (α : ℂ) (θ : ℝ) : ℂ := P (t α * rotation θ) / B (t α) * phase n α θ
def integrandDeriv (B P t : ℂ → ℂ) (n : ℕ) (α : ℂ) (θ : ℝ) : ℂ := (deriv P (t α * rotation θ) * (deriv t α * rotation θ) * B (t α) - P (t α * rotation θ) * (deriv B (t α) * deriv t α)) / B (t α)^2 * phase n α θ + P (t α * rotation θ) / B (t α) * (phase n α θ * (-(n:ℂ)*((θ:ℂ)*I)))
def IB (B P : ℂ → ℂ) (n : ℕ) (t : ℂ → ℂ) (α : ℂ) : ℂ := 1 / (2 * (π : ℂ)) * ∫ θ : ℝ in -π..π, integrand B P t n α θ
variable {U : Set ℂ} {B P t : ℂ → ℂ}
open scoped ComplexConjugate
def principalRoot (v : ℂ) : ℂ := v ^ ((1:ℂ)/2)
def gaussian (ψ Z : ℂ → ℂ) (α : ℂ) := principalRoot (2 * (π:ℂ) * deriv (deriv ψ) (Z α))
def LB (B ψ Z : ℂ → ℂ) (n : ℕ) (α : ℂ) := ψ (Z α) - (n:ℂ)*α*Z α + Complex.log (IB B B n (Complex.exp ∘ Z) α)
end Coupon.ContourAnalytic
namespace Coupon.SaddleArcs
open Metric Set QuantInverse UniformSaddle LogConjugate ContourAnalytic
open scoped Interval
def B (A : List ℝ) (w : ℂ) := (A.map fun a : ℝ => Complex.exp w + (a:ℂ)).prod
end Coupon.SaddleArcs
namespace Coupon.SaddleDecay
open Set Metric Filter UniformSaddle LogConjugate FamilyLog SaddleArcs
open scoped Topology
def K (u : ℝ) := ((floorD u)⁻¹ * 3 * Real.exp 1) / radius u
def error (u H : ℝ) := K u * (2*H) * Real.exp (-(u/2*H))
def cost (u c : ℝ) := coef u 2 * 4 / c^2
open Real
end Coupon.SaddleDecay
namespace Coupon.OuterIntegral
open Set Metric Filter UniformSaddle LogConjugate SaddleArcs SaddleDecay ContourAnalytic
open scoped Topology
def sumExp (s : Finset ℕ) (p : ℕ → ℝ) (w : ℂ) := ∑ j ∈ s, (p j:ℂ) * (Complex.exp w-1)^j
open Real
open scoped Interval
end Coupon.OuterIntegral
namespace Coupon.SaddleRelative
open Real Set Metric LogConjugate UniformSaddle SaddleArcs ContourAnalytic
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
variable {a C u c δ ε : ℝ} {n l : ℕ} {g : List ℕ} {A : List ℝ} {x : Ici a → ℝ} {Z : ℂ → ℂ}
def window (a C ε : ℝ) (n : ℕ) : Set ℂ := {α | ∃ i : Ici a, centers a i ≤ C * Real.log n ∧ α ∈ ball (centers a i:ℂ) ε}
end Coupon.SaddleRelative
namespace Coupon.TubeInterpolation
open Set Metric LogConjugate UniformSaddle SaddleArcs ContourAnalytic SaddleRelative
open scoped ComplexConjugate
variable {a C u c δ ε : ℝ} {n l : ℕ} {g : List ℕ} {A : List ℝ} {x : Ici a → ℝ} {Z : ℂ → ℂ}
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
end Coupon.TubeInterpolation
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
namespace Coupon.SeriesCoefficient
open ExactInterpolation
variable {P Q : ℂ → ℂ} {W p q : ℕ → ℝ} {f : ℝ → ℝ} {n : ℕ}
structure Represents (P : ℂ → ℂ) (n : ℕ) (p : ℕ → ℝ) : Prop where
  entire : Differentiable ℂ P
  series : ∀ t : ℝ, HasSum (fun d : ℕ => (n:ℝ)^d * p d * t^d / d.factorial) (P t).re
  real : ∀ t : ℝ, (P t).im = 0
def scale (n d : ℕ) : ℝ := (n:ℝ)^d / d.factorial
end Coupon.SeriesCoefficient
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
namespace Coupon.OuterUniform
end Coupon.OuterUniform
namespace Coupon.GraphField
open Real Set Metric SaddleFamily UniformSaddle LogConjugate DiskEstimates
def f (g : List ℕ) := field 0 g
def pad (w v : List ℕ) (m : ℕ) := LogSwitch.copies w m ++ v
def floor (u : ℝ) := u * VarianceLower.factor u / 2
end Coupon.GraphField
namespace Coupon.PaddingError
open Real Set
def value (f g : ℝ → ℝ) (M d x : ℝ) := M*f x - d*x + g x
def score (f g : ℝ → ℝ) (M d x : ℝ) := M*deriv f x + deriv g x - d
def baseVar (f : ℝ → ℝ) (M x : ℝ) := M*deriv (deriv f) x
def variance (f g : ℝ → ℝ) (M x : ℝ) := baseVar f M x + deriv (deriv g) x
def twice (f : ℝ → ℝ) (x y : ℝ) : Prop := ∀ t ∈ uIcc x y, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t
def mainTerm (f g : ℝ → ℝ) (M d x : ℝ) := value f g M d x - (1/2)*Real.log (2*π*baseVar f M x)
def budget (c C K : ℝ) : ℝ := K^2/c + C*(1+K/c)/c
open scoped ComplexConjugate
open ExactInterpolation
def padded (B U : ℂ → ℂ) (M : ℕ) (t : ℂ) := B t ^ M * U t
def axisLog (B : ℂ → ℂ) (f : ℝ → ℝ) : Prop := ∀ t : ℝ, B (Real.exp t) = ((Real.exp (f t) : ℝ) : ℂ)
def normalized (P : ℂ → ℂ) (N d : ℕ) (y : ℝ) := IB P P N ((d : ℝ)/N) (Real.exp y)
end Coupon.PaddingError
namespace Coupon.CoefficientValue
end Coupon.CoefficientValue
namespace Coupon.DensityWindow
end Coupon.DensityWindow
namespace Coupon.CompactPadding
open Real Set SaddleFamily UniformSaddle GraphField PaddingError
open SaddleArcs SaddleRelative CoefficientValue
def upper (u T : ℝ) := (coef u 1 + coef u 2 + coef u 3)*T
end Coupon.CompactPadding
namespace Coupon.EventualPadding
open Real Set Filter Asymptotics SaddleFamily UniformSaddle GraphField
open SaddleRelative SaddleArcs TubeInterpolation CompactPadding
open scoped Topology
def series (g : List ℕ) (t : ℝ) := LogSwitch.coverProduct (Real.exp t - 1) g
def coeff (g : List ℕ) (d : ℕ) := iteratedDeriv d (series g) 0 / (d.factorial:ℝ)
variable {a C u c δ ε : ℝ} {n : ℕ} {g : List ℕ} {A : List ℝ} {x : Ici a → ℝ} {Z : ℂ → ℂ}
def Models (a u c δ : ℝ) : Prop := ∀ g : List ℕ, even g → 0 < g.sum → ∃ A x Z, Model a u c δ g.sum 0 g A x Z
def D (u C : ℝ) := upper u (1+C)
def displacement (u C K : ℝ) := (K+D u C)/GraphField.floor u
def remainder (u C K : ℝ) := PaddingError.budget (GraphField.floor u) (D u C) (K+D u C)
end Coupon.EventualPadding
namespace Coupon.RemoteRoots
open Real Set LogSwitch ContourAnalytic
def disc (w : ℂ) := (1-w)*(1+3*w)
def up (w : ℂ) := (1-w+principalRoot (disc w))/2
def down (w : ℂ) := (1-w-principalRoot (disc w))/2
def largeRoot (t : ℂ) := Complex.exp t * up (Complex.exp (-t))
def smallRoot (t : ℂ) := Complex.exp t * down (Complex.exp (-t))
def ratio (t : ℂ) := -smallRoot t / largeRoot t
end Coupon.RemoteRoots
namespace Coupon.RolleZeros
open Filter Set
open scoped Topology
abbrev Domains := ℕ → Set ℝ
abbrev Field := ℕ → ℝ → ℝ
abbrev Frame := ℕ → Field
def along (I : Domains) : Filter (ℕ × ℝ) := (atTop : Filter ℕ).bind fun n => (𝓟 (I n)).map (Prod.mk n)
def Limit (I : Domains) (c : ℝ) (h : Field) := Tendsto (fun t : ℕ × ℝ => h t.1 t.2) (along I) (𝓝 c)
def Euler (I : Domains) (h k : Field) := ∀ᶠ t in along I, HasDerivAt (h t.1) (k t.1 t.2 / t.2) t.2
def Jet (I : Domains) : ℕ → ℝ → Field → Prop
  | 0, c, h => Limit I c h
  | m+1, c, h => Limit I c h ∧ ∃ k, Euler I h k ∧ Jet I m 0 k
variable {I : Domains} {m : ℕ} {c d : ℝ} {h g : Field}
def Good (I : Domains) (r : ℕ) (H : Frame) := ∀ j ≤ r, Jet I r 1 (H j)
noncomputable def mix (r : ℕ) (H : Frame) (c : ℕ → ℝ) (n : ℕ) (x : ℝ) := ∑ j ∈ Finset.range (r+1), c j * x^j * H j n x
noncomputable def next (a : ℕ → ℝ) (j : ℕ) := ((j+1 : ℕ) : ℝ) * a (j+1)
noncomputable def normalized (r : ℕ) (H : Frame) (c : ℕ → ℝ) (n : ℕ) (x : ℝ) := (∑ j ∈ Finset.range (r+1), c (j+1) * x^(j+1) * (H (j+1) n x / H 0 n x)) + c 0
def Roots (J : Set ℝ) (f : ℝ → ℝ) (p : ℕ) (x : ℕ → ℝ) : Prop := (∀ i < p, x i ∈ J ∧ f (x i) = 0) ∧ ∀ i, i+1 < p → x i < x (i+1)
def Between (p : ℕ) (x y : ℕ → ℝ) := ∀ i < p, y i ∈ Ioo (x i) (x (i+1))
def Cluster (I : Domains) (F : Field) (p : ℕ) (z : ℝ) := ∃ x : ℕ → ℕ → ℝ, (∀ᶠ n in atTop, Roots (I n) (F n) p (x n)) ∧ ∀ i < p, Tendsto (fun n => x n i) atTop (𝓝 z)
noncomputable def poly (r : ℕ) (c : ℕ → ℝ) (x : ℝ) := ∑ j ∈ Finset.range (r+1), c j * x^j
noncomputable def eulerD (f : Field) : Field := fun n x => x * deriv (f n) x
def Small (I : Domains) (r : ℕ) (f : Field) := (∀ j ≤ r, Limit I 0 ((eulerD^[j]) f)) ∧ (∀ j < r, ∀ᶠ t in along I, DifferentiableAt ℝ (((eulerD^[j]) f) t.1) t.2)
end Coupon.RolleZeros
namespace Coupon.DiskZeros
end Coupon.DiskZeros
namespace Coupon.CauchyGrid
open Finset Metric
open scoped Real
def weight (s : Finset ℕ) (x : ℕ → ℂ) (i : ℕ) : ℂ := ∏ j ∈ s.erase i, (-x j) / (x i - x j)
end Coupon.CauchyGrid
namespace Coupon.GridWeights
open Finset CauchyGrid
def point (m i : ℕ) : ℝ := ((m : ℝ) + i) / (32 * m)
def node (m i : ℕ) : ℂ := point m i
end Coupon.GridWeights
namespace Coupon.LogContrast
open Metric
def quotient := dslope (fun z : ℂ => Complex.log (1+z)) 0
def series (k : ℕ) (l : List ℕ) (z : ℂ) := (l.map fun i => z^(i-k) * quotient (z^i)).sum
def factors (l : List ℕ) (r : ℝ) := (l.map fun j => 1 + r^j).prod
end Coupon.LogContrast
namespace Coupon.ContrastField
open LogContrast LogSwitch Real
def tilt (w : ℝ) := log (1+(1-w)^2 / w)
def base (g : List ℕ) (k q : ℕ) (y : ℝ) := coverProduct y g * y^k * (if q = 0 then 1 else cycle y q)
def extra (w : ℝ) (q : ℕ) := if q = 0 then 1 else 1+w^q
end Coupon.ContrastField
namespace Coupon.ContrastLists
open ContrastField LogSwitch Real
def common (A B : List ℕ) := A.diff (A.diff B)
end Coupon.ContrastLists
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
namespace Coupon.Example
def G : List Nat := [4,4,10,10,12,12,12,12,20,32,36]
def H : List Nat := [6,6,6,6,8,16,16,18,18,24,40]
def plus : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y) :: plus xs ys
def times (p : List Nat) : List Nat → List Nat
  | [] => []
  | x::xs => plus (p.map (· * x)) (0 :: times p xs)
def ring : Nat → List Nat
  | 0 => [2]
  | 1 => [1]
  | n+2 => plus (ring (n+1)) (0 :: ring n)
def matching : List Nat → List Nat
  | [] => [1]
  | n::ns => times (ring n) (matching ns)
def sign (a b : Nat) : Int := if a < b then -1 else if b < a then 1 else 0
def update (i : Nat) : List Nat → List Nat
  | [] => []
  | [_] => []
  | a::b::xs => (i*a+(i+1)*b) :: update (i+1) (b::xs)
def draws : Nat → List Nat → List Nat
  | 0, _ => []
  | _+1, [] => []
  | d+1, a::xs => a :: draws d (update 0 (a::xs))
def counts (g : List Nat) := draws 98 ((List.replicate 82 0 ++ (matching g).reverse).take 98)
end Coupon.Example
namespace Coupon.Example
open Coupon
def base (g : List Nat) := List.replicate 82 0 ++ (matching g).reverse
def atIndex (xs : List Nat) (i : Nat) : Int := (xs[i]?.getD 0 : Nat)
def coeffDiff (i : Nat) := atIndex (base G) i - atIndex (base H) i
def pattern (i : Nat) (x : Int) := (x < 0 → (i = 83 ∨ (86 ≤ i ∧ i ≤ 92))) ∧ (0 < x → (84 ≤ i ∧ i ≤ 85) ∨ (93 ≤ i ∧ i ≤ 160))
instance (i : Nat) (x : Int) : Decidable (pattern i x) := by unfold pattern; infer_instance
end Coupon.Example
namespace Coupon.CycleCount
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)
def valid (l r : Bool) : List Bool → Bool
  | [] => !(l && r)
  | b :: w => !(l && b) && valid b r w
def cyclic : List Bool → Bool
  | [] => true
  | b :: w => valid b b w
def count (l r : Bool) (n k : Nat) : Nat := (words n).countP fun w => valid l r w && (w.count true == k)
def coeff (n k : Nat) : Nat := (words n).countP fun w => cyclic w && (w.count true == k)
def matchings (n k : Nat) : List (List Bool) := (words n).filter fun w => cyclic w && (w.count true == k)
def path (n k : Nat) := count false false n k
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n (k+1) + binom n k
def entry (p : List Nat) (i : Nat) := p[i]?.getD 0
end Coupon.CycleCount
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
namespace Coupon.Words
def mask (A S : List Nat) : List Bool := A.map fun x => decide (x ∈ S)
end Coupon.Words
namespace Coupon.Unions
open CycleCount
def ok : List Nat → List Bool → Prop
  | [], w => w = []
  | n :: g, w => n ≤ w.length ∧ cyclic (w.take n) = true ∧ ok g (w.drop n)
def block (P Q : List (List Bool)) := P.flatMap (fun u => Q.map (u ++ ·))
def split (n : Nat) (R : Nat → List (List Bool)) (j : Nat) : Nat → List (List Bool)
  | 0 => block (matchings n 0) (R j)
  | k+1 => block (matchings n (k+1)) (R j) ++ split n R (j+1) k
def masks : List Nat → Nat → List (List Bool)
  | [], 0 => [[]]
  | [], _+1 => []
  | n::g, k => split n (masks g) 0 k
def admissible (g : List Nat) : Prop := ∀ n ∈ g, n % 2 = 0 ∧ 4 ≤ n
def supports (g : List Nat) : List Nat := List.replicate (g.sum/2) 0 ++ (Example.matching g).reverse
def following : List Nat → Nat → Nat
  | [], i => i
  | n::g, i => if i < n then (i+1) % n else n + following g (i-n)
def left (g : List Nat) (v : Fin g.sum) : Nat := v.val
def right (g : List Nat) (v : Fin g.sum) : Nat := following g v.val
noncomputable def successes (g : List Nat) (d : Nat) : Nat := Words.successes (List.range g.sum) (Words.covered (left g) (right g)) d
def incident (g : List Nat) (x : Nat) (v : Fin g.sum) : Prop := left g v = x ∨ right g v = x
end Coupon.Unions
namespace Coupon.DrawExample
open Example Unions
def alphabet := List.range 164
noncomputable def diff (d : Nat) : Int := (successes G d : Int) - successes H d
def lower (b : Nat → Int) (m : Int) (i : Nat) : Int := m * b i - (if i = 83 then 1 else 0)
end Coupon.DrawExample
namespace Coupon.GraphVariation
open Unions
noncomputable def m (g : List Nat) (j : Nat) : Nat := Words.matchings (List.range g.sum) (left g) (right g) j
noncomputable def matchDiff (g h : List Nat) (j : Nat) : Int := (m g j : Int) - m h j
noncomputable def drawDiff (g h : List Nat) (d : Nat) : Int := (successes g d : Int) - successes h d
def factorial : Nat → Nat
  | 0 => 1
  | i+1 => (i+1) * factorial i
def stirling : Nat → Nat → Nat
  | 0, i => if i = 0 then 1 else 0
  | _+1, 0 => 0
  | d+1, i+1 => (i+1) * stirling d (i+1) + stirling d i
def reversedDiff (g h : List Nat) (i : Nat) : Int := ((supports g)[i]?.getD 0 : Int) - (supports h)[i]?.getD 0
def denominator (g : List Nat) (d : Nat) : Nat := (Words.words (List.range g.sum) d).length
noncomputable def cross (g h : List Nat) (d : Nat) : Int := ((successes g d * denominator h d : Nat) : Int) - ((successes h d * denominator g d : Nat) : Int)
def atLeast (f : Nat → Int) (r : Nat) : Prop := r = 0 ∨ ∃ s, Alt f (r+1) s 0
def changeCount (f : Nat → Int) (r : Nat) : Prop := atLeast f r ∧ ∀ q, atLeast f q → q ≤ r
end Coupon.GraphVariation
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
namespace Coupon.WordBridgeTest
open WordSeries Unions Real
def good (g : List ℕ) : List (List ℕ) := by
  classical
  let A := List.range g.sum
  exact (Words.subsets A).filter (fun M =>
    decide (Words.covered (left g) (right g) (Words.seen (Words.complement A M))))
def wt (g : List ℕ) (y : ℝ) (w : List Bool) : ℝ := by classical exact if ok g w then y^(w.count false) else 0
end Coupon.WordBridgeTest
namespace Coupon.SmallProbability
open Real LogSwitch Unions
def prob (g : List ℕ) (d : ℕ) : ℝ := (successes g d:ℝ) / GraphVariation.denominator g d
end Coupon.SmallProbability
namespace Coupon.ProbabilityBridge
open Real Unions SeriesCoefficient
def probability (g : List ℕ) (d : ℕ) := (successes g d:ℝ) / GraphVariation.denominator g d
def coefficient (g : List ℕ) (d : ℕ) := iteratedDeriv d (fun t : ℝ => LogSwitch.coverProduct (exp t-1) g) 0 / (d.factorial:ℝ)
end Coupon.ProbabilityBridge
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
namespace Coupon.SharpRolle
end Coupon.SharpRolle
namespace Coupon.DrawGrid
open Set RolleZeros
open scoped Classical
def Crossing (s : ℕ → ℝ) (a b : ℕ) : Prop := a < b ∧ s a * s b < 0 ∧ ∀ i, a < i → i < b → s i = 0
def Reversal (s : ℕ → ℝ) (b : ℕ) : Prop := ∃ a, Crossing s a b
def InWindow (s : ℕ → ℝ) (L U b : ℕ) : Prop := ∃ a, L ≤ a ∧ Crossing s a b ∧ b ≤ U
variable {s : ℕ → ℝ} {a b c d L U r : ℕ} {J : Set ℝ} {f : ℝ → ℝ} {w : ℕ → ℝ}
def Models (s : ℕ → ℝ) (J : Set ℝ) (f : ℝ → ℝ) (w : ℕ → ℝ) (L U : ℕ) := J.OrdConnected ∧ ContinuousOn f J ∧ StrictAntiOn w (Icc L U) ∧ ∀ i ∈ Icc L U, w i ∈ J ∧ ∃ t : ℝ, 0 < t ∧ f (w i) = t * s i
def AtMost (J : Set ℝ) (f : ℝ → ℝ) (r : ℕ) := ∀ y, ¬ Roots J f (r+1) y
end Coupon.DrawGrid
namespace Coupon.CompactDraw
open Set DrawGrid
open scoped Classical
def reversals (s : ℕ → ℝ) (n : ℕ) (a b : ℝ) := {d : ℕ | ∃ c, Crossing s c d ∧ (c:ℝ)/n ∈ Icc a b ∧ (d:ℝ)/n ∈ Icc a b}
variable {s : ℕ → ℝ} {n : ℕ} {a b : ℝ} {f : ℂ → ℂ}
def Interpolates (s : ℕ → ℝ) (n : ℕ) (a b : ℝ) (f : ℂ → ℂ) := (∀ x ∈ Icc a b, (f (x:ℂ)).im = 0) ∧ ∀ d : ℕ, (d:ℝ)/n ∈ Icc a b → ∃ t : ℝ, 0 < t ∧ (f ((d:ℂ)/n)).re = t*s d
end Coupon.CompactDraw
namespace Coupon.TailCounts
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
namespace Coupon.TiltBounds
end Coupon.TiltBounds
namespace Coupon.WindowMass
open TailKernel TailTrace Real Finset
def term (W : ℕ → ℝ) (t : ℝ) (d : ℕ) := W d * t^d / d.factorial
def grid (n : ℕ) := (range (8*n+1)).filter fun d => 3*n ≤ 4*d
def cut (n : ℕ) (W : ℕ → ℝ) (t : ℝ) := ∑ d ∈ grid n, term W t d
end Coupon.WindowMass
namespace Coupon.WindowRatios
open Real Filter WindowMass TailTrace TailKernel
def loss (n : ℕ) := 2 / (2:ℝ)^(n/4)
end Coupon.WindowRatios
namespace Coupon.WindowPositive
end Coupon.WindowPositive
namespace Coupon.TailWords
open TailKernel WordSeries WordBridgeTest Unions Real
def blocks (g : List ℕ) (j r : ℕ) := List.replicate j 1 ++ TailTrace.rest g r
def clauses (g : List ℕ) := (List.finRange g.sum).map fun v => [left g v, right g v]
def hits (g : List ℕ) (P : ℕ → Prop) := Words.covered (left g) (right g) P
open TailOnto
def renumber := codeLetter (codeLetter (id : ℕ → ℕ))
end Coupon.TailWords
namespace Coupon.ShortSignal
end Coupon.ShortSignal
namespace Coupon.IntegralGrowth
open Set Metric Real LogConjugate UniformSaddle SaddleArcs ContourAnalytic SaddleRelative
variable {a C u c δ ε b : ℝ} {n l : ℕ} {g : List ℕ} {A : List ℝ} {x : Ici a → ℝ} {Z : ℂ → ℂ}
def amplitude (u b : ℝ) := coef u 0 * (1+b) + (b+1) * (|log u|+2*(1+b)+1) + (2+2*cap u*(1+b)+π)
end Coupon.IntegralGrowth
namespace Coupon.CompactPatch
open Set Metric Filter Real LogConjugate UniformSaddle SaddleArcs ContourAnalytic
open SaddleRelative TubeInterpolation ProbabilityBridge Unions
def patch (a b ε : ℝ) : Set ℂ := {z | ∃ i : Ici a, centers a i ≤ b ∧ z ∈ ball (centers a i:ℂ) ε}
variable {a b C u c δ ε : ℝ} {n : ℕ}
def Fits (a b D ε : ℝ) (n : ℕ) (g : List ℕ) (f : ℂ → ℂ) : Prop := DifferentiableOn ℂ f (patch a b ε) ∧ (∀ z ∈ patch a b ε, ‖f z‖ ≤ D*n) ∧ (∀ t ∈ Icc a b, (f (t:ℂ)).im = 0) ∧ ∀ d : ℕ, (d:ℝ)/n ∈ Icc a b → 0 < probability g d ∧ (f ((d:ℂ)/n)).re = log (SeriesCoefficient.scale n d * probability g d)
end Coupon.CompactPatch
namespace Coupon.CompactShort
end Coupon.CompactShort
namespace Coupon.TailSign
open Finset Real Filter TailKernel TailWindow
def sequence (g : List ℕ) (m k d i : ℕ) := kernel g (k+2*i) (m-2*(k+2*i)) d
end Coupon.TailSign
namespace Coupon.TailSubsets
open Finset Filter
def choices (g : List ℕ) (j : ℕ) := (pairs g).countP (fun p => decide (p.2 = j))
def diff (l r : List ℕ) (j : ℕ) := (choices l j:ℝ) - choices r j
end Coupon.TailSubsets
namespace Coupon.TailPair
open Finset TailSubsets
def fold (m : ℕ) (F : ℕ → ℂ) (j : ℕ) := (if 2*j ≤ m then F j else 0) + (if 2*j < m then F (m-j) else 0)
def part (l r : List ℕ) (u v : ℂ) (i : ℕ) := (diff l r i:ℂ) * (u^(l.sum-i)*v^i)
end Coupon.TailPair
namespace Coupon.PairContour
end Coupon.PairContour
namespace Coupon.RootTube
open Set Metric RemoteRoots Real SaddleArcs LogSwitch ContourAnalytic UniformSaddle SaddleRelative
def sizeRatio (z : ℂ) := ‖ratio (Complex.exp z)‖
def Good (v : ℝ) (w : ℂ) := largeRoot w ≠ 0 ∧ ‖ratio w‖ ≤ v
end Coupon.RootTube
namespace Coupon.PairedExtension
open Set Filter SaddleArcs SaddleRelative RemoteRoots RootTube TailTrace
open scoped Topology
def remFactor (z : ℂ) (r : ℕ) := if r=0 then (1:ℂ) else 1+(-ratio z)^r
end Coupon.PairedExtension
namespace Coupon.KernelPatch
open Set Metric Filter Real LogConjugate UniformSaddle SaddleArcs ContourAnalytic
open SaddleRelative TubeInterpolation TailTrace TailKernel
open scoped ComplexConjugate
def fit (a b η D v : ℝ) (n k m i : ℕ) (g : List ℕ) (f : ℂ → ℂ) := DifferentiableOn ℂ f (CompactPatch.patch a b η) ∧ (∀ z ∈ CompactPatch.patch a b η, ‖f z‖ ≤ v^(2*i) * (D*n)) ∧ (∀ t ∈ Icc a b, (f (t:ℂ)).im = 0) ∧ ∀ d : ℕ, (d:ℝ)/n ∈ Icc a b → 0 < K g k (m-2*k) d ∧ (f ((d:ℂ)/n)).re = K g (k+2*i) (m-2*(k+2*i)) d / K g k (m-2*k) d
variable {a b C u c δ ε : ℝ} {n l j r k i m : ℕ} {g h : List ℕ} {A P : List ℝ} {x y : Ici a → ℝ} {Z Y : ℂ → ℂ}
def ratio (A P : List ℝ) (n : ℕ) (Z : ℂ → ℂ) (α : ℂ) := IB (B A) (B P) n (Complex.exp ∘ Z) α / IB (B A) (B A) n (Complex.exp ∘ Z) α
end Coupon.KernelPatch
namespace Coupon.TailDifference
open TailKernel TailSubsets TailPair Finset Unions Real Filter
def good (g : List ℕ) (k : ℕ) := ∀ i ∈ g, k ≤ i ∧ i%2 = 0
def sum (g l r : List ℕ) (k d : ℕ) := ∑ i ∈ Finset.range ((l.sum-2*k)/4+1), diff l r (k+2*i) * TailSign.sequence g l.sum k d i
def value (g l r : List ℕ) (t : ℝ) :=
  let y := exp t-1
  Coupon.coverProduct y g * (Coupon.coverProduct y l - Coupon.coverProduct y r)
end Coupon.TailDifference
namespace Coupon.TailFinish
open TailDifference TailSubsets ProbabilityBridge Unions Filter
def common (A B : List ℕ) := A.diff (A.diff B)
end Coupon.TailFinish
namespace Coupon.SubsetMass
open Finset Real TailSubsets
def partialSum (g : List ℕ) (w : ℝ) (q : ℕ) := ∑ j ∈ range q, (choices g j:ℝ) * w^j
end Coupon.SubsetMass
namespace Coupon.LongBounds
end Coupon.LongBounds
namespace Coupon.LongCut
end Coupon.LongCut
namespace Coupon.LongSignal
end Coupon.LongSignal
namespace Coupon.KernelSum
open Set Filter Real TailTrace TailSubsets CompactDraw Unions ProbabilityBridge
variable {a b η D v : ℝ} {g l r : List ℕ} {n p k : ℕ}
def combine (l r : List ℕ) (p k : ℕ) (f : ℕ → ℂ → ℂ) (z : ℂ) := ∑ i ∈ Finset.range p, (diff l r (k+2*i):ℂ) * f i z
end Coupon.KernelSum
namespace Coupon.ArcGaussian
open MeasureTheory Set Real Metric UniformSaddle LogConjugate ContourAnalytic SaddleArcs
open SaddleRelative PairContour
def rate (c u : ℝ) := min (c/8) (beta u/8)
end Coupon.ArcGaussian
namespace Coupon.SharpIntegral
open Set Metric Real LogConjugate UniformSaddle SaddleArcs ContourAnalytic SaddleRelative
open ArcGaussian RootTube RemoteRoots
variable {a b C u c δ ε : ℝ} {n l : ℕ} {g : List ℕ} {A : List ℝ} {x : Ici a → ℝ} {Z : ℂ → ℂ}
def cost (u c b : ℝ) := 1/(2*π) * 2 * √(π / rate c u * cap u * (1+b))
end Coupon.SharpIntegral
namespace Coupon.FarSaddle
open Set Metric Real UniformSaddle LogConjugate SaddleArcs SaddleRelative
def speed (n k : ℕ) := (n:ℝ)/(n-k)
def error (u : ℝ) := ((FamilyLog.floorD u)⁻¹ * 3 * exp 1) / FamilyLog.radius u
variable {n k : ℕ} {a b C u c δ ε : ℝ} {g : List ℕ} {A : List ℝ} {x : Ici a → ℝ} {Z : ℂ → ℂ} {α : ℂ}
open RemoteRoots ContourAnalytic
def envelope (s : ℝ) := exp (10-s)
end Coupon.FarSaddle
namespace Coupon.MovingGaussian
open Real Set Metric UniformSaddle LogConjugate ContourAnalytic SaddleArcs SaddleRelative
open PairContour FarSaddle ArcGaussian
variable {a C u c δ ε : ℝ} {n l j : ℕ} {g h : List ℕ} {A P : List ℝ} {x y : Ici a → ℝ} {Z Y : ℂ → ℂ} {α : ℂ}
def Outside (a C u c δ η : ℝ) := ∀ {n l j : ℕ} {g h : List ℕ} {A P : List ℝ} {x y : Ici a → ℝ} {Z Y : ℂ → ℂ}, Model a u c δ n l g A x Z → Model a u c δ n j h P y Y → ∀ i : Ici a, centers a i ≤ C * log n → ∀ α ∈ ball (centers a i : ℂ) η, ∀ θ : ℝ, δ / size a i / 4 ≤ |θ| → |θ| ≤ π → ‖integrand (B A) (B P) (Complex.exp ∘ Z) n α θ‖ ≤ ‖B P (‖Complex.exp (Z α)‖:ℂ)‖ / ‖B A (‖Complex.exp (Z α)‖:ℂ)‖ * exp (-(rate c u*(n*size a i))*θ^2)
end Coupon.MovingGaussian
namespace Coupon.RootPower
end Coupon.RootPower
namespace Coupon.FirstMoment
end Coupon.FirstMoment
namespace Coupon.RatioApprox
end Coupon.RatioApprox
namespace Coupon.MovingFit
open Real Set Metric Filter UniformSaddle LogConjugate ContourAnalytic SaddleArcs SaddleRelative
open PairContour FarSaddle ArcGaussian MovingGaussian TubeInterpolation TailTrace TailKernel
open scoped Topology
def interval (a : ℝ) (r n : ℕ) := Icc ((a+log n/r)/2) (log n)
def floor (a : ℝ) (r n : ℕ) := (a+log n/r)/2 - 1
def offset (u s : ℝ) := 4*error u * exp (2*error u - s/2)
def total (a u c : ℝ) (r n : ℕ) := envelope (floor a r n) + offset u (floor a r n) + √((1+1*log n)/(rate c u/2*n))
def weight (n k : ℕ) (z : ℂ) := Complex.exp (-((speed n k:ℂ)*z))
def bound (n k : ℕ) (z : ℂ) := envelope (speed n k * z.re)
variable {a u c δ ε η : ℝ} {r n k m i : ℕ} {g : List ℕ} {z : ℂ}
def Fit (a η D : ℝ) (E : ℕ → ℕ → ℝ) (r n k m i : ℕ) (g : List ℕ) (f : ℂ → ℂ) := (∀ y ∈ interval a r n, DifferentiableOn ℂ f (ball (y:ℂ) η) ∧ (f (y:ℂ)).im = 0 ∧ ∀ z ∈ ball (y:ℂ) η, (i=0 → f z = 1) ∧ ‖f z‖ ≤ D * bound n k z^(2*i) ∧ ‖f z / weight n k z^(2*i) - 1‖ ≤ E i n) ∧ ∀ d : ℕ, (d:ℝ)/n ∈ interval a r n → 0 < K g k (m-2*k) d ∧ (f ((d:ℂ)/n)).re = K g (k+2*i) (m-2*(k+2*i)) d / K g k (m-2*k) d
end Coupon.MovingFit
namespace Coupon.SplitKernel
open Real Set Metric Filter MovingFit TailTrace TailKernel Unions
open scoped Topology
variable {g : List ℕ} {n j l m k r d : ℕ} {a η D : ℝ} {E : ℕ → ℕ → ℝ} {f : ℂ → ℂ}
def copies (j l : ℕ) : ℕ := if j=l then 2 else 1
def score (g : List ℕ) (d : ℕ) := log (successes g d)
def atom (c : ℕ) (f : ℂ → ℂ) (z : ℂ) := f z * LogContrast.quotient (c * f z)
end Coupon.SplitKernel
namespace Coupon.SplitAtom
open Real Metric Filter Set SplitKernel MovingFit LogContrast
open scoped Topology
variable {a η D : ℝ} {E : ℕ → ℕ → ℝ} {r n j l : ℕ} {g : List ℕ} {z : ℂ} {f : ℂ → ℂ}
def major (a : ℝ) (r n : ℕ) := FarSaddle.envelope (MovingFit.floor a r n)
def Controlled (a η D : ℝ) (E : ℕ → ℕ → ℝ) (r n j : ℕ) (f : ℂ → ℂ) := ∀ y ∈ interval a r n, DifferentiableOn ℂ f (ball (y:ℂ) η) ∧ ∀ z ∈ ball (y:ℂ) η, ‖f z‖ ≤ D * FarSaddle.envelope z.re ^ j ∧ ‖f z / Complex.exp (-z)^j - 1‖ ≤ E j n
def Supply (a η D : ℝ) (E : ℕ → ℕ → ℝ) (r n : ℕ) := ∀ (g : List ℕ) (j l : ℕ), Unions.admissible g → 4 ≤ j → j%2=0 → j ≤ l → l%2=0 → n = j+l+g.sum → ∃ F, Controlled a η D E r n j F ∧ ∀ d : ℕ, (d:ℝ)/n ∈ interval a r n → 0 < (Unions.successes (j::l::g) d:ℝ) ∧ 0 < (Unions.successes ((j+l)::g) d:ℝ) ∧ (copies j l:ℝ) * (F (((d:ℝ)/n:ℝ):ℂ)).re = score (j::l::g) d - score ((j+l)::g) d
end Coupon.SplitAtom
namespace Coupon.LateMass
end Coupon.LateMass
namespace Coupon.LateOmit
open Finset Late TailSubsets LateMass
def count (g h : List ℕ) (k i : ℕ) := (delta g h (k+2*i):ℂ)
def length (g : List ℕ) (k : ℕ) := (g.sum-2*k)/4+1
def omittedTerm (g h : List ℕ) (k i : ℕ) (w : ℂ) := if i < length g k then 0 else count g h k i * w^(2*i)
def restSum (g h : List ℕ) (k r : ℕ) (w : ℂ) (F : ℕ → ℂ) := (∑ i ∈ Ico (r+1) (length g k), (diff g h (k+2*i):ℂ) * F i) - ∑ i ∈ range (r+1), omittedTerm g h k i w
variable {r k i n : ℕ} {w : ℂ} {Q D : ℝ} {g h : List ℕ} {F : ℕ → ℂ}
def part (g : List ℕ) (k i : ℕ) (w : ℂ) (F : ℕ → ℂ) := if i < length g k then F i/w^(2*i) - 1 else 0
def shift (g h : List ℕ) (k r i : ℕ) (w : ℂ) (F : ℕ → ℂ) := part g k i w F + if i=0 then restSum g h k r w F/count g h k 0 else 0
open Filter Real
open scoped Topology
def error (r : ℕ) (C D : ℝ) (n : ℕ) := 2*exp ((2*r+2:ℝ)*C-log n/r)*D + (r+1:ℝ)*exp (C-log n/(2*r))^2
end Coupon.LateOmit
namespace Coupon.SplitForm
open Real Set Metric Filter MovingFit SplitAtom SplitKernel FarSaddle
def w (z : ℂ) := Complex.exp (-z)
def mesh (k i : ℕ) := k+2*i
def eval (k r : ℕ) (l : List ℕ) (F : ℕ → ℂ → ℂ) (z : ℂ) := ∑ i ∈ Finset.range (r+1), w z ^ mesh k i * ((l.count (mesh k i):ℂ) + F i z)
def Form (a η D : ℝ) (E : ℕ → ℕ → ℝ) (r n k : ℕ) (l : List ℕ) (b : ℕ) (s : ℕ → ℝ) := ∃ (F : ℕ → ℂ → ℂ) (T : ℂ → ℂ), (∀ y ∈ interval a r n, (∀ i, DifferentiableOn ℂ (F i) (ball (y:ℂ) η) ∧ ∀ z ∈ ball (y:ℂ) η, ‖F i z‖ ≤ (l.count (mesh k i):ℝ) * |E (mesh k i) n|) ∧ DifferentiableOn ℂ T (ball (y:ℂ) η) ∧ ∀ z ∈ ball (y:ℂ) η, ‖T z‖ ≤ l.length*D*envelope z.re^(k+2*r+2) + b*envelope z.re^(k+2)) ∧ ∀ d : ℕ, (d:ℝ)/n ∈ interval a r n → (eval k r l F (((d:ℝ)/n:ℝ):ℂ) + T (((d:ℝ)/n:ℝ):ℂ)).re = s d
variable {a η D : ℝ} {E : ℕ → ℕ → ℝ} {r n k i j b c : ℕ} {l q : List ℕ} {s t : ℕ → ℝ} {f : ℂ → ℂ}
theorem change_score (h : Form a η D E r n k l b s) (v : ∀ d : ℕ, (d:ℝ)/n ∈ interval a r n → s d = t d) : Form a η D E r n k l b t := by sorry
theorem add (h : Form a η D E r n k l b s) (u : Form a η D E r n k q c t) : Form a η D E r n k (l++q) (b+c) (fun d => s d + t d) := by sorry
theorem at_point (hn : 0 < n) (ht : 12 ≤ MovingFit.floor a r n) (le : η ≤ 1/2) {y : ℝ} (hy : y ∈ interval a r n) {z : ℂ} (hz : z ∈ ball (y:ℂ) η) : ‖w z‖ ≤ envelope z.re ∧ envelope z.re ≤ major a r n ∧ major a r n ≤ 1 := by sorry
theorem singleton_eval (l : ℂ → ℂ) (z : ℂ) (hj : k ≤ j) (ej : j%2=k%2) : eval k r [j] (fun i u => if mesh k i = j then l u / w u ^ j - 1 else 0) z = if j ≤ k+2*r then l z else 0 := by sorry
theorem single (hn : 0 < n) (ht : 12 ≤ MovingFit.floor a r n) (le : η ≤ 1/2) (hd : 0 ≤ D) (hj : k ≤ j) (ej : j%2=k%2) (h : Controlled a η D E r n j f) : Form a η D E r n k [j] 0 (fun d => (f (((d:ℝ)/n:ℝ):ℂ)).re) := by sorry
theorem last (hn : 0 < n) (ht : 12 ≤ MovingFit.floor a r n) (le : η ≤ 1/2) (hd : 0 ≤ D) (hj : k < j) (ej : j%2=k%2) : Form a η D E r n k [j] 1 (fun _ => 0) := by sorry
end Coupon.SplitForm
namespace Coupon.SplitChain
open Set Metric Real MovingFit SplitKernel SplitAtom SplitForm Unions TailTrace
variable {a η D : ℝ} {E : ℕ → ℕ → ℝ} {r n k i j d : ℕ} {l q g : List ℕ}
theorem perm_success (e : l.Perm q) (h : admissible l) (d : ℕ) : (successes l d:ℝ) = successes q d := by sorry
theorem perm_score (e : l.Perm q) (h : admissible l) (d : ℕ) : score l d = score q d := by sorry
theorem nonzero (h : admissible g) (p : 0 < g.sum) (hd : g.sum ≤ d) : 0 < (successes g d:ℝ) := by sorry
theorem perm_form {b : ℕ} {s : ℕ → ℝ} (h : Form a η D E r n k l b s) (e : l.Perm q) : Form a η D E r n k q b s := by sorry
theorem pad {s : ℕ → ℝ} (h : Form a η D E r n k l 0 s) : Form a η D E r n k l 1 s := by sorry
theorem singleton_sum (hj : 0 < j) (lo : ∀ i ∈ l, j ≤ i) (e : j = l.sum) : l = [j] := by sorry
theorem even_sum (h : admissible l) : l.sum%2 = 0 := by sorry
theorem ordered (hn : 0 < n) (ht : 12 ≤ MovingFit.floor a r n) (le : η ≤ 1/2) (hd : 0 ≤ D) (h : Supply a η D E r n) (ek : k%2=0) (hg : admissible g) (hl : admissible l) (lo : ∀ i ∈ l, k ≤ i) (big : k < l.sum) (size : n = l.sum + g.sum) (ord : l.Pairwise (· ≤ ·)) : Form a η D E r n k l 1 (fun d => score (l++g) d - score (l.sum::g) d) := by sorry
theorem chain (hn : 0 < n) (ht : 12 ≤ MovingFit.floor a r n) (le : η ≤ 1/2) (hd : 0 ≤ D) (h : Supply a η D E r n) (ek : k%2=0) (hg : admissible g) (hl : admissible l) (lo : ∀ i ∈ l, k ≤ i) (big : k < l.sum) (size : n = l.sum + g.sum) : Form a η D E r n k l 1 (fun d => score (l++g) d - score (l.sum::g) d) := by sorry
end Coupon.SplitChain
namespace Coupon.SplitScale
open Real Set Metric Filter MovingFit SplitKernel SplitForm SplitAtom FarSaddle
open scoped Topology
variable {a η D y : ℝ} {r n k i : ℕ} {z : ℂ}
def limit (r : ℕ) := 4*r+4
def remainder (a D : ℝ) (r n : ℕ) := exp 10 ^ limit r * (D * exp ((2*r+2:ℝ)*(11-a/2)-log n/r) + major a r n ^ 2)
theorem vanish (a D : ℝ) (hr : 0 < r) : Tendsto (remainder a D r) atTop (𝓝 0) := by sorry
theorem tail (hn : 0 < n) (hr : 0 < r) (hk : k < limit r) (hs : MovingFit.floor a r n ≤ z.re) (hd : 0 ≤ D) {t : ℂ} {l : ℕ} (hl : l ≤ n) (ht : ‖t‖ ≤ l*D*envelope z.re^(k+2*r+2) + (↑(1:ℕ):ℝ)*envelope z.re^(k+2)) : ‖Complex.exp z ^ k * t‖ ≤ remainder a D r n := by sorry
def drift (r n : ℕ) := 2*(limit r:ℝ)*((n:ℝ)⁻¹ + log n/n)
def correction (n k : ℕ) (z : ℂ) := Complex.exp (((speed n k-1:ℝ):ℂ)*z)
theorem drift_limit (r : ℕ) : Tendsto (drift r) atTop (𝓝 0) := by sorry
theorem move (hn : 0 < n) (hk : k < limit r) (sk : 2*k ≤ n) (ht : 12 ≤ MovingFit.floor a r n) (le : η ≤ 1/2) (hy : y ∈ interval a r n) (hz : z ∈ ball (y:ℂ) η) : ‖((speed n k-1:ℝ):ℂ)*z‖ ≤ drift r n := by sorry
theorem adjust (hn : 0 < n) (hk : k < limit r) (sk : 2*k ≤ n) (ht : 12 ≤ MovingFit.floor a r n) (le : η ≤ 1/2) (hy : y ∈ interval a r n) (hz : z ∈ ball (y:ℂ) η) (h : drift r n ≤ 1) : ‖correction n k z‖ ≤ exp 10 ∧ ‖correction n k z-1‖ ≤ 2*drift r n := by sorry
end Coupon.SplitScale
namespace Coupon.SplitGlue
open Set Filter Metric Real SplitScale SplitForm MovingFit
open scoped Topology
def coef (A B : List ℕ) (k i : ℕ) := (Late.delta A B (mesh k i):ℂ)
def surplus (k : ℕ) (F G : ℕ → ℂ → ℂ) (T U : ℂ → ℂ) (i : ℕ) (z : ℂ) := F i z - G i z + if i = 0 then Complex.exp z ^ k * (T z - U z) else 0
def shift (A B : List ℕ) (n k : ℕ) (F G : ℕ → ℂ → ℂ) (T U : ℂ → ℂ) (i : ℕ) (z : ℂ) := correction n k z ^ (2*i) * (1 + surplus k F G T U i z / coef A B k i) - 1
variable {r n k i : ℕ} {A B : List ℕ} {F G : ℕ → ℂ → ℂ} {T U : ℂ → ℂ} {z : ℂ} {H X : ℝ}
theorem counts (A B : List ℕ) (k i : ℕ) : coef A B k i = ((A.diff B).count (mesh k i):ℂ) - (B.diff A).count (mesh k i) ∧ ‖coef A B k i‖ = ((A.diff B).count (mesh k i):ℝ) + (B.diff A).count (mesh k i) := by sorry
theorem bound (hp : B.count k < A.count k) (h : ‖F i z‖ ≤ ((A.diff B).count (mesh k i):ℝ)*H) (g : ‖G i z‖ ≤ ((B.diff A).count (mesh k i):ℝ)*H) (t : ‖Complex.exp z ^ k * T z‖ ≤ X) (u : ‖Complex.exp z ^ k * U z‖ ≤ X) : ‖surplus k F G T U i z‖ ≤ ‖coef A B k i‖ * (H + 2*X) := by sorry
theorem divide {x y : ℂ} {M : ℝ} (p : 0 ≤ M) (h : ‖x‖ ≤ ‖y‖ * M) : ‖x / y‖ ≤ M ∧ y*(x/y) = x := by sorry
theorem hol {s : Set ℂ} (h : DifferentiableOn ℂ (F i) s) (g : DifferentiableOn ℂ (G i) s) (t : DifferentiableOn ℂ T s) (u : DifferentiableOn ℂ U s) : DifferentiableOn ℂ (shift A B n k F G T U i) s := by sorry
theorem cancel (n k : ℕ) (z : ℂ) : weight n k z * correction n k z = w z ∧ Complex.exp z ^ k * w z ^ k = 1 := by sorry
theorem term (h : coef A B k i * (surplus k F G T U i z / coef A B k i) = surplus k F G T U i z) (n : ℕ) : coef A B k i * weight n k z ^ (2*i) * (1+shift A B n k F G T U i z) = w z ^ (2*i) * (coef A B k i + (F i z-G i z)) + if i=0 then Complex.exp z^k * (T z-U z) else 0 := by sorry
theorem assemble (h : ∀ i, coef A B k i * (surplus k F G T U i z / coef A B k i) = surplus k F G T U i z) (n r : ℕ) : (∑ i ∈ Finset.range (r+1), coef A B k i * weight n k z ^ (2*i) * (1+shift A B n k F G T U i z)) = Complex.exp z^k * ((SplitForm.eval k r (A.diff B) F z+T z) - (SplitForm.eval k r (B.diff A) G z+U z)) := by sorry
theorem value {y : ℝ} (h : ∀ i, coef A B k i * (surplus k F G T U i y / coef A B k i) = surplus k F G T U i y) (n r : ℕ) : (∑ i ∈ Finset.range (r+1), (Late.delta A B (mesh k i):ℝ) * exp (-(i:ℝ)*(2*FarSaddle.speed n k)*y) * (1+(shift A B n k F G T U i y).re)) = exp y^k * ((SplitForm.eval k r (A.diff B) F y + T y).re - (SplitForm.eval k r (B.diff A) G y + U y).re) := by sorry
end Coupon.SplitGlue
end
