module
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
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
namespace Coupon.WordSeries
open Finset Real
noncomputable section
def diff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, a => f a
  | k+1, f, a => diff k f (a+1) - diff k f a
def stirling : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _+1, 0 => 0
  | d+1, k+1 => (k+1) * stirling d (k+1) + stirling d k
def CountLaw (n r : ℕ) (m W : ℕ → ℕ) : Prop :=
  ∀ d, W d = ((List.range (r+1)).map
    (fun j => m j * (n-j).factorial * stirling d (n-j))).sum
def Q (n r : ℕ) (m : ℕ → ℕ) (y : ℝ) :=
  ∑ j ∈ range (r+1), (m j:ℝ) * y^(n-j)
def probability (n : ℕ) (W : ℕ → ℕ) (d : ℕ) := (W d:ℝ) / (n:ℝ)^d
variable {n r : ℕ} {m W : ℕ → ℕ}
def atom (p : ℝ) (A M : List ℕ) : ℝ :=
  (A.map fun i => if i ∈ M then 1-p else p).prod
def event (p : ℝ) (A : List ℕ) (L : List (List ℕ)) :=
  (L.map fun M => atom p A M).sum
def hist (L : List (List ℕ)) (j : ℕ) :=
  (L.filter fun M => decide (M.length = j)).length
end
end Coupon.WordSeries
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
namespace Coupon.MixtureMoments
open Finset Real SaddleReal Filter Set MeasureTheory
open scoped Topology NNReal
noncomputable section
def poisson (t : ℝ) (d : ℕ) : ℝ := exp (-t) * (t^d / d.factorial)
def positivePoisson (t : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 0 else (t^d / d.factorial) / (exp t - 1)
variable {t : ℝ}
theorem poisson_nonneg (ht : 0 < t) (d : ℕ) : 0 ≤ poisson t d := by sorry
theorem poisson_sum (t : ℝ) : HasSum (poisson t) 1 := by sorry
theorem positive_condition (ht : 0 < t) (d : ℕ) :
    0 < 1 - poisson t 0 ∧ positivePoisson t d =
      if d = 0 then 0 else poisson t d / (1 - poisson t 0) := by sorry
theorem positive_nonneg (ht : 0 < t) (d : ℕ) : 0 ≤ positivePoisson t d := by sorry
theorem positive_pgf (t s : ℝ) :
    HasSum (fun d => positivePoisson t d * s^d) ((exp (t*s) - 1) / (exp t - 1)) := by sorry
theorem positive_sum (ht : 0 < t) : HasSum (positivePoisson t) 1 := by sorry
def convolution (t : ℝ) : ℕ → ℕ → ℝ
  | 0, d => if d = 0 then 1 else 0
  | k+1, d => ∑ j ∈ range (d+1), convolution t k j * positivePoisson t (d-j)
theorem convolution_nonneg (ht : 0 < t) (k d : ℕ) : 0 ≤ convolution t k d := by sorry
theorem convolution_pgf (t s : ℝ) (k : ℕ) :
    HasSum (fun d => convolution t k d * s^d) (((exp (t*s)-1)/(exp t-1))^k) := by sorry
theorem convolution_sum (ht : 0 < t) (k : ℕ) : HasSum (convolution t k) 1 := by sorry
variable (P : Data)
def B (t : ℝ) := Q P (exp t - 1)
theorem B_pos (ht : 0 < t) : 0 < B P t := by sorry
theorem Q_expansion (y : ℝ) :
    Q P y = ∑ i ∈ range (P.r+1), P.a i * y^(P.m+i) := by sorry
def weight (t : ℝ) (i : ℕ) := P.a i * (exp t - 1)^(P.m+i) / B P t
theorem weight_nonneg (ht : 0 < t) (i : ℕ) (hi : i ∈ range (P.r+1)) :
    0 ≤ weight P t i := by sorry
theorem weight_sum (ht : 0 < t) : ∑ i ∈ range (P.r+1), weight P t i = 1 := by sorry
theorem exponent_mean (ht : 0 < t) :
    ∑ i ∈ range (P.r+1), ((P.m+i:ℕ):ℝ) * weight P t i =
      degreeMean P (exp t - 1) := by sorry
def mass (t : ℝ) (d : ℕ) :=
  ∑ i ∈ range (P.r+1), weight P t i * convolution t (P.m+i) d
theorem mass_nonneg (ht : 0 < t) (d : ℕ) : 0 ≤ mass P t d := by sorry
theorem mixture_pgf (ht : 0 < t) (s : ℝ) :
    HasSum (fun d => mass P t d * s^d) (B P (t*s) / B P t) := by sorry
theorem mass_sum (ht : 0 < t) : HasSum (mass P t) 1 := by sorry
def coefficient (d : ℕ) : ℝ :=
  ∑ i ∈ range (P.r+1), P.a i * (((P.m+i).factorial : ℝ) *
    (WordSeries.stirling d (P.m+i) : ℝ) / d.factorial)
theorem B_series (x : ℝ) :
    HasSum (fun d => coefficient P d * x^d) (B P x) := by sorry
theorem scalar_series {a : ℕ → ℝ} {f : ℝ → ℝ}
    (hs : ∀ x, HasSum (fun d => a d * x^d) (f x)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) 0 := by sorry
theorem coefficient_taylor (d : ℕ) :
    coefficient P d = iteratedDeriv d (B P) 0 / d.factorial := by sorry
theorem mass_coefficient (ht : 0 < t) (d : ℕ) :
    mass P t d = t^d * coefficient P d / B P t := by sorry
theorem sum_integral {v : ℕ → ℝ} (hv : Integrable v Measure.count) :
    (∫ d, v d ∂Measure.count) = ∑' d, v d := by sorry
theorem tilt_deriv {p : ℕ → ℝ} {g : ℝ → ℝ}
    (hs : ∀ x : ℝ, HasSum (fun d : ℕ => p d * exp ((d:ℝ)*x)) (g x)) (z : ℝ) :
    HasSum (fun d : ℕ => p d * d * exp ((d:ℝ)*z)) (deriv g z) := by sorry
def G (t x : ℝ) := exp (psi P (log t+x) - psi P (log t))
theorem G_zero (t : ℝ) : G P t 0 = 1 := by sorry
theorem G_sum (ht : 0 < t) (x : ℝ) :
    HasSum (fun d : ℕ => mass P t d * exp ((d:ℝ)*x)) (G P t x) := by sorry
theorem G_deriv (t x : ℝ) :
    HasDerivAt (G P t) (G P t x * deriv (psi P) (log t+x)) x := by sorry
theorem psi_twice (x : ℝ) : DifferentiableAt ℝ (deriv (psi P)) x := by sorry
theorem G_first (t : ℝ) : deriv (G P t) 0 = deriv (psi P) (log t) := by sorry
theorem G_second (t : ℝ) : deriv (deriv (G P t)) 0 =
    deriv (psi P) (log t)^2 + deriv (deriv (psi P)) (log t) := by sorry
theorem tilt_moments {p : ℕ → ℝ} {g : ℝ → ℝ}
    (hs : ∀ x : ℝ, HasSum (fun d : ℕ => p d * exp ((d:ℝ)*x)) (g x)) (h₀ : g 0 = 1) :
    HasSum (fun d : ℕ => p d * d) (deriv g 0) ∧
    HasSum (fun d : ℕ => p d * (d:ℝ)^2) (deriv (deriv g) 0) ∧
    HasSum (fun d : ℕ => p d * ((d:ℝ) - deriv g 0)^2)
      (deriv (deriv g) 0 - (deriv g 0)^2) := by sorry
theorem mean_variance (ht : 0 < t) :
    HasSum (fun d : ℕ => mass P t d * d) (deriv (psi P) (log t)) ∧
    HasSum (fun d : ℕ => mass P t d * (d:ℝ)^2)
      (deriv (psi P) (log t)^2 + deriv (deriv (psi P)) (log t)) ∧
    HasSum (fun d : ℕ => mass P t d * ((d:ℝ) - deriv (psi P) (log t))^2)
      (deriv (deriv (psi P)) (log t)) := by sorry
theorem taylor_distribution (z : ℝ) :
    let p (d : ℕ) := exp z ^ d * (iteratedDeriv d (B P) 0 / d.factorial) / B P (exp z)
    (∀ d, 0 ≤ p d) ∧ HasSum p 1 ∧
    HasSum (fun d : ℕ => p d * d) (deriv (psi P) z) ∧
    HasSum (fun d : ℕ => p d * ((d:ℝ) - deriv (psi P) z)^2) (deriv (deriv (psi P)) z) := by sorry
def familyB (l : ℕ) (g : List ℕ) (x : ℝ) :=
  (exp x - 1)^l * LogSwitch.coverProduct (exp x - 1) g
theorem family_moments (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    (hn : 0 < 2*l + g.sum) (z : ℝ) :
    let p (d : ℕ) := exp z ^ d *
      (iteratedDeriv d (familyB l g) 0 / d.factorial) / familyB l g (exp z)
    (∀ d, 0 ≤ p d) ∧ HasSum p 1 ∧
    HasSum (fun d : ℕ => p d * d) (deriv (SaddleFamily.field l g) z) ∧
    HasSum (fun d : ℕ => p d * ((d:ℝ) - deriv (SaddleFamily.field l g) z)^2)
      (deriv (deriv (SaddleFamily.field l g)) z) := by sorry
def joint (t : ℝ) {k : ℕ} (v : Fin k → ℕ) :=
  ∏ i, positivePoisson t (v i)
def total {k : ℕ} (v : Fin k → ℕ) : ℕ := ∑ i, v i
theorem joint_nonneg (ht : 0 < t) {k : ℕ} (v : Fin k → ℕ) : 0 ≤ joint t v := by sorry
theorem joint_zero (t : ℝ) {k : ℕ} (v : Fin k → ℕ) (i : Fin k) (hi : v i = 0) :
    joint t v = 0 := by sorry
theorem pair_sum {ι κ : Type} {p : ι → ℝ} {q : κ → ℝ} {a b : ℝ}
    (hp : HasSum p a) (hq : HasSum q b) :
    HasSum (fun x : ι × κ => p x.1 * q x.2) (a*b) := by sorry
theorem tuple_sum {p : ℕ → ℝ} {a : ℝ} (hp : HasSum p a) (k : ℕ) :
    HasSum (fun v : Fin k → ℕ => ∏ i, p (v i)) (a^k) := by sorry
theorem joint_sum (ht : 0 < t) (k : ℕ) :
    HasSum (fun v : Fin k → ℕ => joint t v) 1 := by sorry
theorem joint_pgf (t s : ℝ) (k : ℕ) :
    HasSum (fun v : Fin k → ℕ => joint t v * s^(total v))
      (((exp (t*s)-1)/(exp t-1))^k) := by sorry
def totalMass (t : ℝ) (k d : ℕ) :=
  ∑' v : ((@total k) ⁻¹' {d}), joint t v.val
theorem totalMass_pgf (t s : ℝ) (k : ℕ) :
    HasSum (fun d => totalMass t k d * s^d) (((exp (t*s)-1)/(exp t-1))^k) := by sorry
theorem convolution_joint (t : ℝ) (k d : ℕ) :
    convolution t k d = ∑' v : ((@total k) ⁻¹' {d}), ∏ i, positivePoisson t (v.val i) := by sorry
theorem mixture_joint (ht : 0 < t) (d : ℕ) :
    t^d * (iteratedDeriv d (B P) 0 / d.factorial) / B P t =
      ∑ i ∈ range (P.r+1), weight P t i *
        ∑' v : ((@total (P.m+i)) ⁻¹' {d}), ∏ j, positivePoisson t (v.val j) := by sorry
def packetVariance (t : ℝ) := packet t * (1+t) - (packet t)^2
def degreeVariance (P : Data) (y : ℝ) :=
  mom P 2 y / mom P 0 y - (mom P 1 y / mom P 0 y)^2
theorem packetVariance_deriv (ht : 0 < t) :
    HasDerivAt packet (packetVariance t / t) t := by sorry
theorem degreeVariance_deriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt (degreeMean P) (degreeVariance P y / y) y := by sorry
theorem sum_index (ht : 0 < t) (k : ℕ) :
    ∑ i ∈ range (P.r+1), (i:ℝ)^k * weight P t i =
      mom P k (exp t - 1) / mom P 0 (exp t - 1) := by sorry
theorem degree_variance_sum (ht : 0 < t) :
    ∑ i ∈ range (P.r+1),
      weight P t i * (((P.m+i:ℕ):ℝ)-degreeMean P (exp t-1))^2 =
      degreeVariance P (exp t-1) := by sorry
theorem total_variance (ht : 0 < t) :
    deriv (deriv (psi P)) (log t) = packetVariance t * degreeMean P (exp t - 1) +
      (packet t)^2 * degreeVariance P (exp t - 1) := by sorry
theorem conditional_moments (ht : 0 < t) {k : ℕ} (hk : 0 < k) :
    HasSum (fun d : ℕ => convolution t k d * d) (k * packet t) ∧
    HasSum (fun d : ℕ => convolution t k d * ((d:ℝ) - k * packet t)^2)
      (k * packetVariance t) := by sorry
theorem positive_moments (ht : 0 < t) :
    HasSum (fun d : ℕ => positivePoisson t d * d) (packet t) ∧
    HasSum (fun d : ℕ => positivePoisson t d * ((d:ℝ) - packet t)^2)
      (packetVariance t) := by sorry
theorem packetVariance_pos (ht : 0 < t) : 0 < packetVariance t := by sorry
theorem variance_lower (ht : 0 < t) :
    (P.m : ℝ) * packetVariance t ≤ deriv (deriv (psi P)) (log t) := by sorry
theorem family_bounds (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    {n : ℕ} (hn : 0 < n) (hn' : 2*l + g.sum = n) (ht : 0 < t) :
    (n:ℝ)/2 * (t / (1-exp (-t))) ≤ deriv (SaddleFamily.field l g) (log t) ∧
    deriv (SaddleFamily.field l g) (log t) ≤ ((n:ℝ)-l) * (t / (1-exp (-t))) ∧
    (n:ℝ)/2 * packetVariance t ≤ deriv (deriv (SaddleFamily.field l g)) (log t) := by sorry
end
end Coupon.MixtureMoments
namespace Coupon.SeriesCoefficient
open ExactInterpolation
noncomputable section
variable {P Q : ℂ → ℂ} {W p q : ℕ → ℝ} {f : ℝ → ℝ} {n : ℕ}
theorem restrict_iterated (hP : Differentiable ℂ P) (hf : ∀ x : ℝ, P x = (f x:ℂ))
    (d : ℕ) (x : ℝ) :
    iteratedDeriv d P (x:ℂ) = ((iteratedDeriv d f x:ℝ):ℂ) := by sorry
theorem taylor {a : ℕ → ℝ} (hs : ∀ x : ℝ, HasSum (fun d => a d * x^d) (f x)) (d : ℕ) :
    iteratedDeriv d f 0 / d.factorial = a d := by sorry
theorem coeff_of_extension (hP : Differentiable ℂ P)
    (hs : ∀ t : ℝ, HasSum (fun d : ℕ => W d * t^d / d.factorial) (f t))
    (hf : ∀ t : ℝ, P t = (f t:ℂ)) (d : ℕ) :
    coeff P d = ((W d / d.factorial : ℝ) : ℂ) := by sorry
theorem coeff_of_series (hP : Differentiable ℂ P)
    (hs : ∀ t : ℝ, HasSum (fun d : ℕ => W d * t^d / d.factorial) (P t).re)
    (hi : ∀ t : ℝ, (P t).im = 0) (d : ℕ) :
    coeff P d = ((W d / d.factorial : ℝ) : ℂ) := by sorry
structure Represents (P : ℂ → ℂ) (n : ℕ) (p : ℕ → ℝ) : Prop where
  entire : Differentiable ℂ P
  series : ∀ t : ℝ, HasSum (fun d : ℕ => (n:ℝ)^d * p d * t^d / d.factorial) (P t).re
  real : ∀ t : ℝ, (P t).im = 0
theorem of_real (hP : Differentiable ℂ P)
    (hs : ∀ t : ℝ, HasSum (fun d : ℕ => (n:ℝ)^d * p d * t^d / d.factorial) (f t))
    (hf : ∀ t : ℝ, P t = (f t:ℂ)) :
    Represents P n p := by sorry
theorem prob_coeff (hp : Represents P n p) (d : ℕ) :
    coeff P d = (((n:ℝ)^d * p d / d.factorial : ℝ) : ℂ) := by sorry
def scale (n d : ℕ) : ℝ := (n:ℝ)^d / d.factorial
theorem scale_pos (hn : 0 < n) (d : ℕ) : 0 < scale n d := by sorry
theorem coeff_re (hp : Represents P n p) (d : ℕ) :
    (coeff P d).re = scale n d * p d := by sorry
theorem coeff_real (hp : Represents P n p) (d : ℕ) :
    coeff P d = ((coeff P d).re:ℂ) := by sorry
theorem recover (hn : 0 < n) (hp : Represents P n p) (d : ℕ) :
    (coeff P d).re / scale n d = p d := by sorry
theorem positive_iff (hn : 0 < n) (hp : Represents P n p) (d : ℕ) :
    0 < (coeff P d).re ↔ 0 < p d := by sorry
theorem rank_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) :
    (coeff P d).re < (coeff Q d).re ↔ p d < q d := by sorry
theorem tie_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) :
    coeff P d = coeff Q d ↔ p d = q d := by sorry
theorem ratio_real (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) :
    (coeff P d).re / (coeff Q d).re = p d / q d := by sorry
theorem ratio (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) :
    coeff P d / coeff Q d = ((p d / q d:ℝ):ℂ) := by sorry
theorem exp_ratio (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (ha : 0 < p d) (hb : 0 < q d) :
    Real.exp (Real.log (coeff P d).re - Real.log (coeff Q d).re) = p d / q d := by sorry
theorem axis (hp : Represents P n p) (t : ℝ) : P t = ((P t).re:ℂ) := by sorry
theorem integral_value (hn : 0 < n) (hp : Represents P n p) (d : ℕ)
    {B : ℂ → ℂ} {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (eb : B t = b) :
    IB B P n ((d:ℝ)/n) t = (((t^d * scale n d / b) * p d : ℝ):ℂ) := by sorry
theorem integral_rank_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) {B : ℂ → ℂ} {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (eb : B t = b) :
    (IB B P n ((d:ℝ)/n) t).re < (IB B Q n ((d:ℝ)/n) t).re ↔ p d < q d := by sorry
theorem integral_ratio (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) {B : ℂ → ℂ} {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (eb : B t = b) :
    IB B P n ((d:ℝ)/n) t / IB B Q n ((d:ℝ)/n) t = ((p d / q d : ℝ):ℂ) := by sorry
theorem self_positive_iff (hn : 0 < n) (hp : Represents P n p) (d : ℕ)
    {t : ℝ} (ht : 0 < t) (hb : 0 < (P t).re) :
    0 < (IB P P n ((d:ℝ)/n) t).re ↔ 0 < p d := by sorry
theorem log_probability (hn : 0 < n) (hp : Represents P n p) (d : ℕ) (z : ℝ)
    (hP : 0 < (P (Real.exp z)).re) (ha : 0 < p d) :
    LB P n ((d:ℝ)/n) z = Real.log (scale n d) + Real.log (p d) := by sorry
theorem log_gap (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re)
    (ha : 0 < p d) (hb : 0 < q d) :
    LB P n ((d:ℝ)/n) x - LB Q n ((d:ℝ)/n) y = Real.log (p d) - Real.log (q d) := by sorry
theorem log_rank_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re)
    (ha : 0 < p d) (hb : 0 < q d) :
    LB P n ((d:ℝ)/n) x < LB Q n ((d:ℝ)/n) y ↔ p d < q d := by sorry
theorem log_exp_ratio (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re)
    (ha : 0 < p d) (hb : 0 < q d) :
    Real.exp (LB P n ((d:ℝ)/n) x - LB Q n ((d:ℝ)/n) y) = p d / q d := by sorry
theorem exp_threshold_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re)
    (ha : 0 < p d) (hb : 0 < q d) (r : ℝ) :
    r < LB P n ((d:ℝ)/n) x - LB Q n ((d:ℝ)/n) y ↔ Real.exp r * q d < p d := by sorry
theorem comparison_from_integrals (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re)
    (hI : 0 < (IB P P n ((d:ℝ)/n) (Real.exp x)).re)
    (hJ : 0 < (IB Q Q n ((d:ℝ)/n) (Real.exp y)).re) :
    let α := (d:ℝ)/n
    0 < p d ∧ 0 < q d ∧
    (LB P n α x < LB Q n α y ↔ p d < q d) ∧
    Real.exp (LB P n α x - LB Q n α y) = p d / q d ∧
    ∀ r : ℝ, r < LB P n α x - LB Q n α y ↔ Real.exp r * q d < p d := by sorry
end
end Coupon.SeriesCoefficient
