module
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Finset.Card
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
namespace Coupon.RootOrder
open Real Filter Topology
def inside {r : ℕ} (x : Fin r → ℝ) (δ : ℝ) (i : Fin r) := x i - δ * ((r:ℝ) - i.val)
end Coupon.RootOrder
namespace Coupon.LimitPolynomial
open Polynomial Filter Topology Real
def P (r : ℕ) (b : ℕ → ℝ) : ℝ[X] := ∑ i ∈ Finset.range (r+1), C (b i) * X^i
def locations {r : ℕ} (z : Fin r → ℝ) : Multiset ℝ := Finset.univ.val.map z
variable {r : ℕ} {b : ℕ → ℝ} {z : Fin r → ℝ}
def Vanishes (b : ℕ → ℝ) (z : Fin r → ℝ) : Prop := ∀ w : ℝ, ∀ j < (locations z).count w, ((deriv^[j]) (RolleZeros.poly r b)) w = 0
open RolleZeros
def Clusters (I : Domains) (f : RolleZeros.Field) (z : Fin r → ℝ) := ∀ w : ℝ, 0 < (locations z).count w → Cluster I f ((locations z).count w) w
end Coupon.LimitPolynomial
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
namespace Coupon.TailWords
open TailKernel WordSeries WordBridgeTest Unions Real
def blocks (g : List ℕ) (j r : ℕ) := List.replicate j 1 ++ TailTrace.rest g r
def clauses (g : List ℕ) := (List.finRange g.sum).map fun v => [left g v, right g v]
def hits (g : List ℕ) (P : ℕ → Prop) := Words.covered (left g) (right g) P
open TailOnto
def renumber := codeLetter (codeLetter (id : ℕ → ℕ))
end Coupon.TailWords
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
namespace Coupon.WindowGrid
open Set DrawGrid RolleZeros Filter Real
open scoped Topology Classical
def center (r n d : ℕ) := 2*(d:ℝ)/n - log n / r
def start (r n : ℕ) (a : ℝ) := ⌈(a + log n / r)*n/2⌉₊
def model (r : ℕ) (ε : Frame) (n : ℕ) (A : ℕ → ℝ) (w : ℝ) := ∑ i ∈ Finset.range (r+1), A i * w^i * (1 + ε i n w)
end Coupon.WindowGrid
namespace Coupon.LastDraw
open DrawGrid WindowGrid Finset
open scoped Classical
def Last (s : ℕ → ℝ) {r : ℕ} (x : Fin r → ℕ) : Prop := StrictMono x ∧ (∀ i, Reversal s (x i)) ∧ ∀ d, Reversal s d → (∀ i, d < x i) ∨ ∃ i, d = x i
end Coupon.LastDraw
namespace Coupon.GridLimits
end Coupon.GridLimits
namespace Coupon.ScaleLimits
open Real Filter WindowGrid DrawGrid GridLimits RolleZeros
open scoped Topology Classical
def tau (n : ℕ) (k : ℝ) := (n:ℝ)/(n-k)
def coord (r n : ℕ) (k : ℝ) (d : ℕ) := exp (log n / r - 2*tau n k*((d:ℝ)/n))
end Coupon.ScaleLimits
namespace Coupon.BoundaryLimit
end Coupon.BoundaryLimit
namespace Coupon.Diagonal
open Real Filter RootOrder
open scoped Topology Classical
variable {r : ℕ}
def Approaches (R : ℕ → (Fin r → ℝ) → Prop) (x : Fin r → ℝ) := ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, Even n → ∃ y, R n y ∧ ∀ i, |y i-x i| < δ
end Coupon.Diagonal
namespace Coupon.RoundCounts
open Filter Real Finset
open scoped Topology Classical
def scale (n r i : ℕ) := exp ((i:ℝ)/r * log n)
def entries (p : ℕ → ℝ) (n r i : ℕ) := round (p i * scale n r i)
def normalized (p : ℕ → ℝ) (n r i : ℕ) := (entries p n r i : ℝ) / scale n r i
variable {r i : ℕ} {p : ℕ → ℝ}
def total (p : ℕ → ℝ) (n r : ℕ) := ∑ i : Fin (r+1), (entries p n r i.val).natAbs * (4+2*i.val)
end Coupon.RoundCounts
namespace Coupon.FactorProduct
open Polynomial Finset Filter Real
open scoped Topology Classical
variable {r : ℕ}
def factor (x : ℝ) : ℝ[X] := 1-C (exp x)*X
def product (x : Fin r → ℝ) := ∏ i, factor (x i)
end Coupon.FactorProduct
namespace Coupon.StrictSigns
open Set Real Filter FactorProduct
open scoped Topology Classical
variable {r : ℕ}
def value (x : Fin r → ℝ) (t : ℝ) := RolleZeros.poly r (product x).coeff (exp (-t))
def other (x : Fin r → ℝ) (i : Fin r) (t : ℝ) := ∏ j ∈ Finset.univ.erase i, (1-exp (x j)*exp (-t))
end Coupon.StrictSigns
namespace Coupon.Endpoint
end Coupon.Endpoint
namespace Coupon.Attainment
end Coupon.Attainment
namespace Coupon.TwoRoots
open Filter Real FactorProduct RoundCounts
open scoped Topology Classical
def x (i : Fin 2) := if i = 0 then -log 8 else -log 2
def p := (product x).coeff
def size (m : ℕ) := (8*m)^2
end Coupon.TwoRoots
namespace Coupon.Families
open Filter Real WindowGrid ScaleLimits LastDraw DrawGrid
open scoped Topology Classical
abbrev Law := List ℕ → ℕ → ℝ
def diff (P : Law) (g h : List ℕ) (d : ℕ) := P g d - P h d
def fits (r n : ℕ) (x : Fin r → ℝ) (g h : List ℕ) := Late.valid n g ∧ Late.valid n h ∧ Late.delta g h 4 = 1 ∧ (∀ j < 4, g.count j = h.count j) ∧ ∀ i ≤ r, Late.delta g h (4+2*i) = RoundCounts.entries (FactorProduct.product x).coeff n r i
def attainable (P : Law) (r n : ℕ) (x : Fin r → ℝ) := ∃ g h, Late.valid n g ∧ Late.valid n h ∧ ∃ d : Fin r → ℕ, Last (diff P g h) d ∧ ∀ i, x i = center r n (d i)
def count (P : Law) (r : ℕ) := ∀ t : ℝ, ∀ᶠ n : ℕ in atTop, ∀ g h, Late.valid n g → Late.valid n h → ∃ S : Finset ℕ, S.card ≤ r ∧ ∀ d, d ∈ S ↔ t ≤ center r n d ∧ Reversal (diff P g h) d
def basis (P : Law) (r : ℕ) := ∀ (x : Fin r → ℝ) (g h : ℕ → List ℕ), (∀ᶠ n : ℕ in atTop, Even n → fits r n x (g n) (h n)) → ∃ ε : RolleZeros.Frame, (∀ t : ℝ, ∀ i ≤ r, Tendsto (fun n => ε i n (coord r n 4 (start r n t))) atTop (𝓝 0)) ∧ (∀ t : ℝ, ∀ᶠ n in atTop, Even n → ∃ v : ℝ, 0 < v ∧ model r ε n (RoundCounts.normalized (FactorProduct.product x).coeff n r) (coord r n 4 (start r n t)) = v*diff P (g n) (h n) (start r n t))
variable {r : ℕ} {P : Law}
def coordinates (P : Law) (r n : ℕ) (g h : List ℕ) (y : Fin r → ℝ) := ∃ d : Fin r → ℕ, Last (diff P g h) d ∧ ∀ i, y i = center r n (d i)
end Coupon.Families
namespace Coupon.PairLimit
end Coupon.PairLimit
namespace Coupon.Latest
open Families Filter Real WindowGrid LastDraw
open scoped Topology Classical
variable {r : ℕ} {P : Law}
def witness (P : Law) (n : ℕ) (D : Fin r → ℕ) := ∃ g h, Late.valid n g ∧ Late.valid n h ∧ Last (diff P g h) D
def locations (P : Law) (hr : 0 < r) (n : ℕ) := {d | ∃ D : Fin r → ℕ, witness P n D ∧ d = D ⟨0,hr⟩}
def latest (P : Law) (hr : 0 < r) (n : ℕ) := sSup (locations P hr n)
def endpoint (r : ℕ) := -log (4+2*(r:ℝ)) / r
def tight (P : Law) (hr : 0 < r) := ∀ (a : ℝ) (N : ℕ → ℕ) (D : ℕ → Fin r → ℕ), Tendsto N atTop atTop → (∀ m, witness P (N m) (D m)) → (∀ m, a ≤ center r (N m) (D m ⟨0,hr⟩)) → ∃ (φ : ℕ → ℕ) (x : Fin r → ℝ), StrictMono φ ∧ Monotone x ∧ (∑ i, x i) ≤ -log (4+2*(r:ℝ)) ∧ ∀ i, Tendsto (fun m => center r (N (φ m)) (D (φ m) i)) atTop (𝓝 (x i))
def evens := (atTop : Filter ℕ) ⊓ 𝓟 {n | Even n}
end Coupon.Latest
namespace Coupon.Sequential
open Filter Real WindowGrid ScaleLimits DrawGrid RolleZeros LastDraw Families
open scoped Topology Classical
def First (n k : ℕ) (g h : List ℕ) := Late.valid n g ∧ Late.valid n h ∧ 4 ≤ k ∧ 2*k ≤ n ∧ (∀ j < k, g.count j = h.count j) ∧ h.count k < g.count k
def coeff (r n k : ℕ) (g h : List ℕ) (i : ℕ) : ℝ := (Late.delta g h (k+2*i) : ℝ) / RoundCounts.scale n r i
def Band (P : Law) (r : ℕ) := ∀ (a : ℝ) (N K : ℕ → ℕ) (g h : ℕ → List ℕ), Tendsto N atTop atTop → (∀ m, First (N m) (K m) (g m) (h m)) → ∃ (I : Domains) (ε : Frame) (U : ℕ → ℕ) (B : ℝ), (∀ m, (I m).OrdConnected) ∧ (∀ m, ∀ y ∈ I m, 0 < y) ∧ (∀ m, ∀ y ∈ I m, y ≤ B) ∧ (∀ i ≤ r, Small I r (ε i)) ∧ (∀ t : ℝ, ∀ᶠ m in atTop, start r (N m) t ≤ U m) ∧ ∀ᶠ m in atTop, (U m:ℝ)/N m ≤ log (N m) ∧ (∀ d, U m ≤ d → 0 < diff P (g m) (h m) d) ∧ ∀ d ∈ Set.Icc (start r (N m) a) (U m), coord r (N m) (K m) d ∈ I m ∧ ∃ t : ℝ, 0 < t ∧ model r ε m (coeff r (N m) (K m) (g m) (h m)) (coord r (N m) (K m) d) = t*diff P (g m) (h m) d
variable {r n k : ℕ} {P : Law} {g h : List ℕ}
def Oriented (P : Law) := ∀ (n : ℕ) (g h : List ℕ), Late.valid n g → Late.valid n h → (∀ i, diff P g h i = 0) ∨ ∃ G H k, First n k G H ∧ ∀ d, Reversal (diff P g h) d ↔ Reversal (diff P G H) d
end Coupon.Sequential
namespace Coupon.BandLimit
open Filter Real RolleZeros Sequential Families WindowGrid ScaleLimits RoundCounts
open scoped Topology Classical
variable {P : Law} {r : ℕ} {x : Fin r → ℝ} {g h : ℕ → List ℕ}
def row (P : Law) (x : Fin r → ℝ) (g h : ℕ → List ℕ) (q n : ℕ) (E : ℕ → ℝ → ℝ) := ∀ t : ℝ, -(q:ℝ) ≤ t → t ≤ q → (∀ i ≤ r, |E i (coord r n 4 (start r n t))| ≤ 1 / ((q:ℝ)+1)) ∧ (Even n → ∃ v : ℝ, 0 < v ∧ model r (fun i _ => E i) n (normalized (FactorProduct.product x).coeff n r) (coord r n 4 (start r n t)) = v*diff P (g n) (h n) (start r n t))
end Coupon.BandLimit
namespace Coupon.GraphBand
open Real Filter Sequential Families RolleZeros ProbabilityBridge Unions WindowGrid ScaleLimits
open scoped Topology Classical
def last (n : ℕ) := ⌊(n:ℝ)*log n⌋₊
def Interpolation (r : ℕ) := ∀ (a : ℝ) (N K : ℕ → ℕ) (g h : ℕ → List ℕ), Tendsto N atTop atTop → (∀ m, First (N m) (K m) (g m) (h m)) → ∃ (I : Domains) (ε : Frame) (B : ℝ), (∀ m, (I m).OrdConnected) ∧ (∀ m, ∀ y ∈ I m, 0 < y) ∧ (∀ m, ∀ y ∈ I m, y ≤ B) ∧ (∀ i ≤ r, Small I r (ε i)) ∧ ∀ᶠ m in atTop, ∀ d ∈ Set.Icc (start r (N m) a) (last (N m)), coord r (N m) (K m) d ∈ I m ∧ ∃ t : ℝ, 0 < t ∧ model r ε m (Sequential.coeff r (N m) (K m) (g m) (h m)) (coord r (N m) (K m) d) = t*diff probability (g m) (h m) d
end Coupon.GraphBand
namespace Coupon.AfterCrossing
end Coupon.AfterCrossing
namespace Coupon.SpecialRanks
end Coupon.SpecialRanks
namespace Coupon.SplitBand
open Filter Real DrawGrid WindowGrid ScaleLimits RolleZeros Families Sequential ProbabilityBridge
open scoped Topology Classical
def swapRow {α : Type} (p : ℕ → Prop) (u v : ℕ → α) (i : ℕ) := if p i then u i else v i
def Fits (r : ℕ) (a : ℝ) (I : Domains) (ε : Frame) (m n k : ℕ) (g h : List ℕ) := ∀ d ∈ Set.Icc (start r n a) (GraphBand.last n), coord r n k d ∈ I m ∧ ∃ t : ℝ, 0 < t ∧ model r ε m (Sequential.coeff r n k g h) (coord r n k d) = t*diff probability g h d
def Piece (r : ℕ) (a : ℝ) (N K : ℕ → ℕ) (g h : ℕ → List ℕ) (p : ℕ → Prop) := ∃ (I : Domains) (ε : Frame) (B : ℝ), (∀ m, (I m).OrdConnected) ∧ (∀ m, ∀ y ∈ I m, 0 < y) ∧ (∀ m, ∀ y ∈ I m, y ≤ B) ∧ (∀ i ≤ r, Small I r (ε i)) ∧ ∀ᶠ m in atTop, p m → Fits r a I ε m (N m) (K m) (g m) (h m)
def Branch (r : ℕ) (P : ℕ → Prop) := ∀ (a : ℝ) (N K : ℕ → ℕ) (g h : ℕ → List ℕ), Tendsto N atTop atTop → (∀ m, First (N m) (K m) (g m) (h m)) → (∀ m, P (K m)) → Piece r a N K g h (fun _ => True)
end Coupon.SplitBand
namespace Coupon.EulerArc
open Filter Real Metric RolleZeros
open scoped Topology Classical
def arg (c t x : ℝ) := (c - log x) / t
def restrict (C T : ℕ → ℝ) (F : ℕ → ℂ → ℂ) : Field := fun n x => (F n (arg (C n) (T n) x)).re
variable {C T : ℕ → ℝ} {F : ℕ → ℂ → ℂ} {n : ℕ} {x : ℝ}
def Control (I : Domains) (C T : ℕ → ℝ) (F : ℕ → ℂ → ℂ) := ∃ (δ : ℝ) (M : ℕ → ℝ), 0 < δ ∧ Tendsto M atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ x ∈ I n, DifferentiableOn ℂ (F n) (ball (arg (C n) (T n) x : ℂ) (2*δ)) ∧ ∀ z ∈ ball (arg (C n) (T n) x : ℂ) (2*δ), ‖F n z‖ ≤ M n
end Coupon.EulerArc
namespace Coupon.ArcBranch
open Filter Real Set EulerArc WindowGrid ScaleLimits RolleZeros Families ProbabilityBridge Sequential
open scoped Topology Classical
def band (c u a : ℝ) := Icc ((a+c)/2) u
def domain (c t u a : ℝ) := Icc (exp (c-t*u)) (exp (c-t*((a+c)/2)))
variable {c t x a u : ℝ} {n k r d : ℕ} {g h : List ℕ}
abbrev Errors := ℕ → ℕ → ℂ → ℂ
def value (F : Errors) (m r n k : ℕ) (g h : List ℕ) (α : ℝ) := ∑ i ∈ Finset.range (r+1), (Late.delta g h (k+2*i):ℝ) * exp (-(i:ℝ)*(2*tau n k)*α) * (1+(F i m α).re)
def error (N K : ℕ → ℕ) (r : ℕ) (F : Errors) : Frame := fun i => EulerArc.restrict (fun m => log (N m)/r) (fun m => 2*tau (N m) (K m)) (F i)
def Tube (r : ℕ) (a : ℝ) (N : ℕ → ℕ) (f : ℕ → ℂ → ℂ) := ∃ (δ : ℝ) (M : ℕ → ℝ), 0 < δ ∧ Tendsto M atTop (𝓝 0) ∧ ∀ᶠ m in atTop, ∀ y ∈ band (log (N m)/r) (log (N m)) a, DifferentiableOn ℂ (f m) (Metric.ball (y:ℂ) (2*δ)) ∧ ∀ z ∈ Metric.ball (y:ℂ) (2*δ), ‖f m z‖ ≤ M m
def Data (r : ℕ) (P : ℕ → Prop) := ∀ (a : ℝ) (N K : ℕ → ℕ) (G H : ℕ → List ℕ), Tendsto N atTop atTop → (∀ m, First (N m) (K m) (G m) (H m)) → (∀ m, P (K m)) → ∃ F : Errors, (∀ i ≤ r, Tube r a N (F i)) ∧ ∀ᶠ m in atTop, ∀ d ∈ Icc (start r (N m) a) (GraphBand.last (N m)), ∃ t : ℝ, 0 < t ∧ value F m r (N m) (K m) (G m) (H m) ((d:ℝ)/N m) = t*diff probability (G m) (H m) d
end Coupon.ArcBranch
namespace Coupon.LateTheorem
open Filter Real Set WindowGrid DrawGrid RolleZeros LastDraw Families Sequential ProbabilityBridge Latest
open scoped Topology Classical
theorem interpolation {r : ℕ} (hr : 0 < r) : GraphBand.Interpolation r := by sorry
theorem band {r : ℕ} (hr : 0 < r) : Band probability r := by sorry
theorem final_positions {r : ℕ} (hr : 0 < r) : Families.count probability r ∧ (∀ᶠ n in atTop, Even n → IsGreatest (Latest.locations probability hr n) (Latest.latest probability hr n)) ∧ (∃ e : ℕ → ℝ, Tendsto e Latest.evens (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, Even n → (Latest.latest probability hr n : ℝ) = (n:ℝ)/(2*r) * (log n-log (4+2*(r:ℝ))+e n)) ∧ (∀ (N : ℕ → ℕ), Tendsto N atTop atTop → ∀ (x : Fin r → ℝ) (y : ℕ → Fin r → ℝ), (∀ i, Tendsto (fun n => y n i) atTop (𝓝 (x i))) → (∀ᶠ n in atTop, attainable probability r (N n) (y n)) → Monotone x ∧ (∑ i, x i) ≤ -log (4+2*(r:ℝ))) ∧ ∀ x : Fin r → ℝ, Monotone x → (∑ i, x i) ≤ -log (4+2*(r:ℝ)) → ∃ y : ℕ → Fin r → ℝ, (∀ᶠ n in atTop, Even n → attainable probability r n (y n)) ∧ ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (x i)) := by sorry
theorem direction (z : ℝ) : ∀ᶠ n in atTop, ∀ (g h : List ℕ) (k b : ℕ), Late.valid n g → Late.valid n h → (∀ j < k, g.count j = h.count j) → h.count k < g.count k → z ≤ center 1 n b → Reversal (diff probability g h) b → ∀ d, b ≤ d → probability h d < probability g d := by sorry
theorem one : (∀ᶠ n in atTop, Even n → IsGreatest (locations probability (show 0 < 1 by decide) n) (latest probability (show 0 < 1 by decide) n)) ∧ (∃ e : ℕ → ℝ, Tendsto e evens (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, Even n → (latest probability (show 0 < 1 by decide) n : ℝ) = (n:ℝ)/2 * (log n - log 6 + e n)) := by sorry
theorem two : (∀ᶠ n in atTop, Even n → IsGreatest (locations probability (show 0 < 2 by decide) n) (latest probability (show 0 < 2 by decide) n)) ∧ (∃ e : ℕ → ℝ, Tendsto e evens (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, Even n → (latest probability (show 0 < 2 by decide) n : ℝ) = (n:ℝ)/4 * (log n - log 8 + e n)) := by sorry
theorem square_positions : ∃ (g h : ℕ → List ℕ) (d : ℕ → Fin 2 → ℕ), (∀ᶠ m in atTop, Late.valid (TwoRoots.size m) (g m) ∧ Late.valid (TwoRoots.size m) (h m) ∧ Late.delta (g m) (h m) 4 = 1 ∧ Late.delta (g m) (h m) 6 = -5*(m:ℤ) ∧ Late.delta (g m) (h m) 8 = 4*(m:ℤ)^2 ∧ LastDraw.Last (diff probability (g m) (h m)) (d m)) ∧ (∀ i, Tendsto (fun m => center 2 (TwoRoots.size m) (d m i)) atTop (𝓝 (TwoRoots.x i))) ∧ ∀ i, Tendsto (fun m => (d m i:ℝ)/((TwoRoots.size m:ℝ)*log (TwoRoots.size m)/4)) atTop (𝓝 1) := by sorry
end Coupon.LateTheorem
end
