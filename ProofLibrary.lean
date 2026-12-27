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
namespace Coupon.DiskEstimates
open Complex Set Metric
open scoped ContDiff
noncomputable section
theorem log_bound {w : ℂ} {d : ℝ} (hd : 0 < d) (h1 : d ≤ 1) (hw : d ≤ (1+w).re) :
    ‖log (1+w)‖ ≤ d⁻¹ * ‖w‖ := by
  let S : Set ℂ := {z | d ≤ z.re}
  have hc : Convex ℝ S := by
    intro a ha b hb u v hu hv h
    change d ≤ a.re at ha
    change d ≤ b.re at hb
    change d ≤ (u • a + v • b).re
    simp only [add_re, Complex.smul_re, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left ha hu, mul_le_mul_of_nonneg_left hb hv]
  have sl (x : ℂ) (hx : x ∈ S) : x ∈ slitPlane := Or.inl (hd.trans_le hx)
  have b (x : ℂ) (hx : x ∈ S) : ‖deriv log x‖ ≤ d⁻¹ := by
    rw [Complex.deriv_log (sl x hx),norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hd ((show d ≤ x.re from hx).trans (re_le_norm _))
  have := hc.norm_image_sub_le_of_norm_deriv_le
      (fun x h => Complex.differentiableAt_log (sl x h)) b (show (1:ℂ) ∈ S from h1)
      (show 1+w ∈ S from hw)
  simpa using this
theorem nested {x z : ℂ} {δ r : ℝ}
    (hz : ‖z-x‖ < δ/2) (hr : r ≤ δ/2) :
    closedBall z r ⊆ ball x δ := by
  intro w hw
  rw [mem_closedBall, dist_eq_norm] at hw
  rw [mem_ball, dist_eq_norm]
  rw [← dist_eq_norm]
  apply (dist_triangle w z x).trans_lt
  rw [dist_eq_norm,dist_eq_norm]
  linarith
theorem cauchy {x z : ℂ} {δ C : ℝ} {f : ℂ → ℂ} (hδ : 0 < δ)
    (hf : DifferentiableOn ℂ f (ball x δ)) (hz : ‖z-x‖ < δ/2)
    (bound : ∀ w ∈ ball x δ, ‖f w‖ ≤ C) (j : ℕ) :
    ‖iteratedDeriv j f z‖ ≤ j.factorial * C / (δ/2)^j := by
  have inc := nested hz (le_refl (δ/2))
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j (by positivity)
    (hf.diffContOnCl_ball inc)
  exact fun w h => bound w (inc (Metric.sphere_subset_closedBall h))
theorem iter_exp (j : ℕ) :
    iteratedDeriv j Complex.exp = Complex.exp := by
  induction j with
  | zero => exact iteratedDeriv_zero
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun z => (Complex.hasDerivAt_exp z).deriv
theorem long_disk {x : ℝ} {δ : ℝ} (hd : δ ≤ 1) {z : ℂ}
    (hz : ‖z - x‖ < δ) : ‖Complex.exp z‖ ≤ Real.exp 1 * Real.exp x := by
  rw [norm_exp,← Real.exp_add,Real.exp_le_exp]
  have h := Complex.re_le_norm (z-x)
  rw [sub_re,ofReal_re] at h
  linarith
theorem exp_diff {x : ℝ} {δ : ℝ} (hd : δ ≤ 1) {z w : ℂ}
    (hz : ‖z-x‖ < δ) (hw : ‖w-x‖ < δ) :
    ‖Complex.exp w - Complex.exp z‖ ≤ Real.exp 1 * Real.exp x * ‖w-z‖ := by
  have h (y : ℂ) (hy : y ∈ ball (x:ℂ) δ) :
      ‖deriv Complex.exp y‖ ≤ Real.exp 1 * Real.exp x := by
    rw [(Complex.hasDerivAt_exp y).deriv]
    exact long_disk hd (by simpa [mem_ball, dist_eq_norm] using hy)
  exact (convex_ball (x:ℂ) δ).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => Complex.differentiable_exp y) h
    (by simpa [mem_ball,dist_eq_norm] using hz) (by simpa [mem_ball,dist_eq_norm] using hw)
theorem subtract_exp {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (N : ℕ) (j : ℕ) :
    iteratedDeriv j (f - fun w => (N:ℂ) * Complex.exp w) z =
      iteratedDeriv j f z - (N:ℂ) * Complex.exp z := by
  have h : ContDiffAt ℂ (j : WithTop ℕ∞) Complex.exp z := Complex.contDiff_exp.contDiffAt
  rw [iteratedDeriv_sub hf.contDiffAt (contDiffAt_const.mul h),
    iteratedDeriv_const_mul _ h,iter_exp]
theorem tight {x : ℝ} {δ c C : ℝ} {z : ℂ} {f : ℂ → ℂ} {N : ℕ}
    (hd : δ ≤ 1) (hc : 0 < c) (hr : c/Real.exp x ≤ δ/2)
    (hsmall : Real.exp 1 * c ≤ 1) (hC : 0 ≤ C)
    (hz : ‖z-x‖ < δ/2)
    (hf : DifferentiableOn ℂ f (ball (x:ℂ) δ))
    (bound : ∀ w ∈ ball (x:ℂ) δ, ‖f w - (N:ℂ)*Complex.exp w‖ ≤
      C * Real.exp (-(Complex.exp w).re)) (j : ℕ) :
    ‖iteratedDeriv j f z - (N:ℂ)*Complex.exp z‖ ≤
      j.factorial * (C * Real.exp (1-(Complex.exp z).re)) / (c/Real.exp x)^j := by
  have inc := nested hz hr
  have zm : z ∈ ball (x:ℂ) δ := inc (mem_closedBall_self (by positivity))
  rw [← subtract_exp (hf.analyticOnNhd isOpen_ball z zm)]
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
    (by positivity) ((hf.sub ((differentiable_const (N:ℂ)).mul
      Complex.differentiable_exp).differentiableOn).diffContOnCl_ball inc) ?_
  intro w hw
  have wm := inc (sphere_subset_closedBall hw)
  have he := exp_diff (x := x) (z := z) (w := w) hd
    (by simpa [mem_ball, dist_eq_norm] using zm) (by simpa [mem_ball,dist_eq_norm] using wm)
  rw [mem_sphere,dist_eq_norm] at hw
  rw [hw,show Real.exp 1*Real.exp x*(c/Real.exp x)=Real.exp 1*c by field_simp] at he
  have lo := neg_le_abs (Complex.exp w-Complex.exp z).re
  have low := lo.trans (abs_re_le_norm _)
  rw [sub_re] at low
  exact (bound w wm).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC)
theorem restrict_deriv {f : ℂ → ℂ} {F : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℂ f (x:ℂ)) (agree : ∀ y : ℝ, f y = (F y : ℂ)) :
    deriv f (x:ℂ) = ((deriv F x:ℝ):ℂ) := by
  have hr : HasDerivAt F (deriv f x).re x := by
    simpa only [agree,ofReal_re] using hf.hasDerivAt.real_of_complex (z := x)
  have hc : HasDerivAt (fun y : ℝ => (F y:ℂ)) (deriv f x) x := by
    simpa only [agree] using hf.hasDerivAt.comp_ofReal (z := x)
  rw [hr.deriv]
  exact hc.unique hr.ofReal_comp
theorem restrict_second {f : ℂ → ℂ} {F : ℝ → ℝ}
    (hf : ∀ x : ℝ, DifferentiableOn ℂ f (ball (x:ℂ) (1/16)))
    (agree : ∀ y : ℝ, f y = (F y : ℂ)) (x : ℝ) :
    deriv (deriv f) (x:ℂ) = ((deriv (deriv F) x:ℝ):ℂ) := by
  refine restrict_deriv (((hf x).deriv isOpen_ball).differentiableAt
    (ball_mem_nhds _ (by norm_num))) ?_
  exact fun y => restrict_deriv ((hf y).differentiableAt (ball_mem_nhds _ (by norm_num))) agree
end
end Coupon.DiskEstimates
namespace Coupon.AtomStrip
noncomputable section
def atom (a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp z + Complex.log (1 + (a : ℂ) * Complex.exp (-Complex.exp z))
theorem exp_atom_of_ne (a : ℝ) (z : ℂ)
    (hd : 1 + (a : ℂ) * Complex.exp (-Complex.exp z) ≠ 0) :
    Complex.exp (atom a z) = Complex.exp (Complex.exp z) + a := by
  rw [atom, Complex.exp_add, Complex.exp_log hd, mul_add, mul_one, mul_left_comm,
      ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
theorem exp_atom (a : ℝ) (z : ℂ)
    (hd : 0 < (1 + (a : ℂ) * Complex.exp (-Complex.exp z)).re) :
    Complex.exp (atom a z) = Complex.exp (Complex.exp z) + a :=
  exp_atom_of_ne a z (Complex.ne_zero_of_re_pos hd)
theorem differentiable (a : ℝ) (z : ℂ)
    (hd : 0 < (1 + (a : ℂ) * Complex.exp (-Complex.exp z)).re) :
    DifferentiableAt ℂ (atom a) z := by
  have h : DifferentiableAt ℂ Complex.exp z := Complex.differentiable_exp z
  have hden : DifferentiableAt ℂ
      (fun w => 1 + (a : ℂ) * Complex.exp (-Complex.exp w)) z :=
    (h.neg.cexp.const_mul (a : ℂ)).const_add 1
  exact h.add (hden.clog (Complex.mem_slitPlane_iff.mpr (Or.inl hd)))
theorem atom_real (a x : ℝ) (ha : -1 ≤ a) :
    atom a x = (Real.log (Real.exp (Real.exp x) + a) : ℂ) := by
  have hp : 0 < Real.exp (Real.exp x) + a := by
    linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos x)]
  have he : 1 + a * Real.exp (-Real.exp x) =
      (Real.exp (Real.exp x) + a) / Real.exp (Real.exp x) := by
    rw [Real.exp_neg, add_div, div_self (Real.exp_pos _).ne', ← div_eq_mul_inv]
  have hd : 0 < 1 + a * Real.exp (-Real.exp x) :=
    he.symm ▸ div_pos hp (Real.exp_pos _)
  have hc : 1 + (a : ℂ) * Complex.exp (-Complex.exp x) =
      ((1 + a * Real.exp (-Real.exp x) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_exp, Complex.ofReal_neg]
  rw [atom, hc, ← Complex.ofReal_log hd.le, ← Complex.ofReal_exp,
      ← Complex.ofReal_add, he, Real.log_div hp.ne' (Real.exp_pos _).ne', Real.log_exp,
      add_sub_cancel]
theorem exp_close (x : ℝ) (z : ℂ) (h : ‖z - (x : ℂ)‖ < 1/16) :
    ‖Complex.exp z - (Real.exp x : ℂ)‖ ≤ Real.exp x / 8 := by
  have he : Complex.exp z - (Real.exp x : ℂ) =
      (Complex.exp (z - x) - 1) * Complex.exp x := by
    rw [sub_mul, one_mul, ← Complex.exp_add, sub_add_cancel, Complex.ofReal_exp]
  have hb := Complex.norm_exp_sub_one_le (x := z-x) (by linarith)
  rw [he, norm_mul, Complex.norm_exp, Complex.ofReal_re]
  have hs : ‖Complex.exp (z-x) - 1‖ ≤ 1/8 := by linarith
  linarith [mul_le_mul_of_nonneg_right hs (Real.exp_pos x).le]
theorem exp_parts (x : ℝ) (z : ℂ) (h : ‖z - (x : ℂ)‖ < 1/16) :
    7 * Real.exp x / 8 ≤ (Complex.exp z).re ∧ |(Complex.exp z).im| ≤ Real.exp x / 8 := by
  have hb := exp_close x z h
  have hr := (Complex.abs_re_le_norm _).trans hb
  have hi := (Complex.abs_im_le_norm _).trans hb
  rw [Complex.sub_re, Complex.ofReal_re, abs_le] at hr
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at hi
  exact ⟨by linarith, hi⟩
theorem denom_re (a : ℝ) (z : ℂ) :
    (1 + (a : ℂ) * Complex.exp (-Complex.exp z)).re =
      1 + a * (Complex.exp (-Complex.exp z)).re := by
  rw [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
theorem negative_bound (u a : ℝ) (z : ℂ) (ha : -1 ≤ a) (ha' : a ≤ 0)
    (hr : u/4 ≤ (Complex.exp z).re) :
    1 - Real.exp (-(u/4)) ≤ (1 + (a : ℂ) * Complex.exp (-Complex.exp z)).re := by
  have he : (Complex.exp (-Complex.exp z)).re ≤ Real.exp (-(u/4)) := by
    apply (Complex.re_le_norm _).trans
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_exp, neg_le_neg_iff]
    exact hr
  rw [denom_re]
  linarith [mul_le_mul_of_nonpos_left he ha',
    mul_le_mul_of_nonneg_right ha (Real.exp_pos (-(u/4))).le]
theorem large_bound (a : ℝ) (z : ℂ) (ha : 0 ≤ a) (ha' : a ≤ 3)
    (hr : 7 ≤ (Complex.exp z).re) :
    1/2 ≤ (1 + (a : ℂ) * Complex.exp (-Complex.exp z)).re := by
  have he : 8 ≤ Real.exp (Complex.exp z).re :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  have hn : ‖Complex.exp (-Complex.exp z)‖ ≤ 1/8 := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  have hm := (abs_le.mp ((Complex.abs_re_le_norm _).trans hn)).1
  rw [denom_re]
  linarith [mul_le_mul_of_nonneg_left hm ha]
theorem small_bound (a : ℝ) (z : ℂ) (ha : 0 ≤ a)
    (hi : |(Complex.exp z).im| ≤ 1) :
    1 ≤ (1 + (a : ℂ) * Complex.exp (-Complex.exp z)).re := by
  have hcos : 0 ≤ Real.cos (-(Complex.exp z).im) := by
    apply Real.cos_nonneg_of_mem_Icc
    rw [Set.mem_Icc]
    obtain ⟨h₁, h₂⟩ := abs_le.mp hi
    constructor <;> linarith [Real.two_le_pi]
  rw [denom_re, Complex.exp_re, Complex.neg_im]
  exact le_add_of_nonneg_right (mul_nonneg ha (mul_nonneg (Real.exp_pos _).le hcos))
theorem nonnegative_bound (a x : ℝ) (z : ℂ) (ha : 0 ≤ a) (ha' : a ≤ 3)
    (h : ‖z - (x : ℂ)‖ < 1/16) :
    1/2 ≤ (1 + (a : ℂ) * Complex.exp (-Complex.exp z)).re := by
  obtain ⟨hr, hi⟩ := exp_parts x z h
  by_cases hx : 8 ≤ Real.exp x
  · exact large_bound a z ha ha' (by linarith)
  · exact le_trans (by norm_num) (small_bound a z ha (by linarith))
theorem strip_bounds (u a x : ℝ) (z : ℂ) (ha : -1 ≤ a) (ha' : a ≤ 3)
    (hx : u ≤ Real.exp x) (h : ‖z - (x : ℂ)‖ < 1/16) :
    min (1 - Real.exp (-(u/4))) (1/2) ≤
      (1 + (a : ℂ) * Complex.exp (-Complex.exp z)).re ∧
    Real.exp x / 4 ≤ (Complex.exp z).re := by
  have hr : Real.exp x / 4 ≤ (Complex.exp z).re := by
    linarith [(exp_parts x z h).1, Real.exp_pos x]
  refine ⟨?_, hr⟩
  rcases le_total a 0 with hn|hp
  · exact (min_le_left _ _).trans (negative_bound u a z ha hn (by linarith))
  · exact (min_le_right _ _).trans (nonnegative_bound a x z hp ha' h)
theorem lower_pos (u : ℝ) (hu : 0 < u) :
    0 < min (1 - Real.exp (-(u/4))) (1/2) := by
  apply lt_min
  · rw [sub_pos, Real.exp_lt_one_iff]
    linarith
  · norm_num
theorem strip (u : ℝ) (hu : 0 < u) :
    ∃ δ d : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < d ∧ ∀ (a x : ℝ) (z : ℂ),
      -1 ≤ a → a ≤ 3 → u ≤ Real.exp x → ‖z-(x : ℂ)‖ < δ →
      d ≤ (1 + (a : ℂ)*Complex.exp (-Complex.exp z)).re ∧
      Real.exp x / 4 ≤ (Complex.exp z).re := by
  exact ⟨1/16, min (1 - Real.exp (-(u/4))) (1/2), by norm_num, by norm_num,
    lower_pos u hu, strip_bounds u⟩
theorem strip_positive (a x : ℝ) (z : ℂ) (ha : -1 ≤ a) (ha' : a ≤ 3)
    (h : ‖z - (x : ℂ)‖ < 1/16) :
    0 < (1 + (a : ℂ) * Complex.exp (-Complex.exp z)).re :=
  (lower_pos _ (Real.exp_pos x)).trans_le
    (strip_bounds (Real.exp x) a x z ha ha' le_rfl h).1
theorem strip_exp (a x : ℝ) (z : ℂ) (ha : -1 ≤ a) (ha' : a ≤ 3)
    (h : ‖z - (x : ℂ)‖ < 1/16) :
    Complex.exp (atom a z) = Complex.exp (Complex.exp z) + a :=
  exp_atom a z (strip_positive a x z ha ha' h)
theorem strip_differentiable (a x : ℝ) (z : ℂ) (ha : -1 ≤ a) (ha' : a ≤ 3)
    (h : ‖z - (x : ℂ)‖ < 1/16) :
    DifferentiableAt ℂ (atom a) z :=
  differentiable a z (strip_positive a x z ha ha' h)
theorem differentiableOn_ball (a x : ℝ) (ha : -1 ≤ a) (ha' : a ≤ 3) :
    DifferentiableOn ℂ (atom a) (Metric.ball (x : ℂ) (1/16)) := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  exact (strip_differentiable a x z ha ha' hz).differentiableWithinAt
end
end Coupon.AtomStrip
namespace Coupon.LogConjugate
open scoped ComplexConjugate
noncomputable def F (A : List ℝ) (z : ℂ) : ℂ :=
  (A.map (fun a => AtomStrip.atom a z)).sum
theorem hol (A : List ℝ) (hA : ∀ a ∈ A, -1 ≤ a ∧ a ≤ 3) (x : ℝ) :
    DifferentiableOn ℂ (F A) (Metric.ball (x : ℂ) (1/16)) := by
  induction A with
  | nil => exact differentiableOn_const _
  | cons a A ih =>
    obtain ⟨lo, hi⟩ := hA a List.mem_cons_self
    have h := ih (fun b hb => hA b (List.mem_cons_of_mem a hb))
    exact (AtomStrip.differentiableOn_ball a x lo hi).add h
theorem real_val (A : List ℝ) (hA : ∀ a ∈ A, -1 ≤ a ∧ a ≤ 3) (x : ℝ) :
    F A x = (((A.map (fun a => Real.log (Real.exp (Real.exp x) + a))).sum : ℝ) : ℂ) := by
  induction A with
  | nil => simp [F]
  | cons a A ih =>
    have h := ih (fun b hb => hA b (List.mem_cons_of_mem a hb))
    change AtomStrip.atom a x + F A x = _
    rw [AtomStrip.atom_real a x (hA a List.mem_cons_self).1, h,
      List.map_cons, List.sum_cons, Complex.ofReal_add]
theorem exp_F (A : List ℝ) (hA : ∀ a ∈ A, -1 ≤ a ∧ a ≤ 3) (x : ℝ) (z : ℂ)
    (hz : ‖z - (x : ℂ)‖ < 1/16) :
    Complex.exp (F A z) =
      (A.map (fun a : ℝ => Complex.exp (Complex.exp z) + (a : ℂ))).prod := by
  induction A with
  | nil => simp [F]
  | cons a A ih =>
    obtain ⟨lo, hi⟩ := hA a List.mem_cons_self
    have h := ih (fun b hb => hA b (List.mem_cons_of_mem a hb))
    change Complex.exp (AtomStrip.atom a z + F A z) = _
    rw [Complex.exp_add, AtomStrip.strip_exp a x z lo hi hz, h, List.map_cons, List.prod_cons]
theorem atom_conj (a x : ℝ) (z : ℂ) (ha : -1 ≤ a) (ha' : a ≤ 3)
    (hz : ‖z - (x : ℂ)‖ < 1/16) : AtomStrip.atom a (conj z) = conj (AtomStrip.atom a z) := by
  have hp := AtomStrip.strip_positive a x z ha ha' hz
  have harg := (Complex.arg_lt_pi_iff.mpr (Or.inl hp.le)).ne
  have hden : 1 + (a : ℂ) * Complex.exp (-Complex.exp (conj z)) =
      conj (1 + (a : ℂ) * Complex.exp (-Complex.exp z)) := by
    rw [map_add, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg,
      Complex.exp_conj z]
  unfold AtomStrip.atom
  rw [map_add, hden, Complex.log_conj _ harg, Complex.exp_conj]
theorem conj_val (A : List ℝ) (hA : ∀ a ∈ A, -1 ≤ a ∧ a ≤ 3) (x : ℝ) (z : ℂ)
    (hz : ‖z - (x : ℂ)‖ < 1/16) : F A (conj z) = conj (F A z) := by
  induction A with
  | nil => simp [F]
  | cons a A ih =>
    obtain ⟨lo, hi⟩ := hA a List.mem_cons_self
    have h := ih (fun b hb => hA b (List.mem_cons_of_mem a hb))
    change AtomStrip.atom a (conj z) + F A (conj z) = conj (AtomStrip.atom a z + F A z)
    rw [map_add, atom_conj a x z lo hi hz, h]
theorem deriv_conj (A : List ℝ) (hA : ∀ a ∈ A, -1 ≤ a ∧ a ≤ 3) (x : ℝ) (z : ℂ)
    (hz : ‖z - (x : ℂ)‖ < 1/16) : deriv (F A) (conj z) = conj (deriv (F A) z) := by
  have hm : z ∈ Metric.ball (x : ℂ) (1/16) := by rwa [Metric.mem_ball, dist_eq_norm]
  have hc : conj z ∈ Metric.ball (x : ℂ) (1/16) := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.conj_ofReal x, ← map_sub, Complex.norm_conj]
    exact hz
  have hd := (hol A hA x).differentiableAt (Metric.isOpen_ball.mem_nhds hm)
  apply HasDerivAt.deriv
  apply hd.hasDerivAt.conj_conj.congr_of_eventuallyEq
  filter_upwards [Metric.isOpen_ball.mem_nhds hc] with w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  simp only [Function.comp_apply, conj_val A hA x w hw, starRingEnd_self_apply]
end Coupon.LogConjugate
namespace Coupon.FamilyLog
open Metric DiskEstimates LogConjugate
noncomputable section
def floorD (u : ℝ) := min (1-Real.exp (-(u/4))) (1/2)
theorem floor_pos {u : ℝ} (hu : 0 < u) : 0 < floorD u := AtomStrip.lower_pos _ hu
theorem remainder {u x : ℝ} (hu : 0 < u) (hx : u ≤ Real.exp x)
    (A : List ℝ) (ha : ∀ a ∈ A, -1 ≤ a ∧ a ≤ 3)
    {z : ℂ} (hz : ‖z-x‖ < 1/16) :
    ‖F A z - (A.length:ℂ)*Complex.exp z‖ ≤
      (A.length:ℝ)*(floorD u)⁻¹*3 * Real.exp (-(Complex.exp z).re) := by
  induction A with
  | nil => simp [F]
  | cons a A ih =>
    obtain ⟨al,ah⟩ := ha a List.mem_cons_self
    have hd := (AtomStrip.strip_bounds u a x z al ah hx hz).1
    have b := log_bound (floor_pos hu)
      (show floorD u ≤ 1 from (min_le_right _ _).trans (by norm_num)) hd
    rw [norm_mul,Complex.norm_exp,Complex.neg_re,Complex.norm_real,Real.norm_eq_abs] at b
    have p := floor_pos hu
    have ba : ‖Complex.log (1+(a:ℂ)*Complex.exp (-Complex.exp z))‖ ≤
        (floorD u)⁻¹*(3*Real.exp (-(Complex.exp z).re)) := by
      apply b.trans
      have : |a| ≤ 3 := abs_le.mpr ⟨by linarith,ah⟩
      gcongr
    have h := ih (fun i hi => ha i (List.mem_cons_of_mem a hi))
    rw [show F (a::A) z = AtomStrip.atom a z + F A z by rfl,AtomStrip.atom,
      List.length_cons,Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one]
    rw [show Complex.exp z + Complex.log (1+(a:ℂ)*Complex.exp (-Complex.exp z)) + F A z -
        ((A.length:ℂ)+1)*Complex.exp z = Complex.log (1+(a:ℂ)*Complex.exp (-Complex.exp z)) +
        (F A z - (A.length:ℂ)*Complex.exp z) by ring]
    apply (norm_add_le _ _).trans
    linarith
def amplitude (u : ℝ) := Real.exp 1 + (floorD u)⁻¹*3/u
theorem amp_pos {u : ℝ} (hu : 0 < u) : 0 < amplitude u := by
  have := floor_pos hu
  unfold amplitude
  positivity
theorem growth {u x : ℝ} (hu : 0 < u) (hx : u ≤ Real.exp x)
    (A : List ℝ) (ha : ∀ a ∈ A, -1 ≤ a ∧ a ≤ 3)
    {z : ℂ} (hz : ‖z-x‖ < 1/16) :
    ‖F A z‖ ≤ amplitude u*A.length*Real.exp x := by
  have h := remainder hu hx A ha hz
  have hp := floor_pos hu
  have hl := (AtomStrip.strip_bounds u 0 x z (by norm_num) (by norm_num) hx hz).2
  have he : Real.exp (-(Complex.exp z).re) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [Real.exp_pos x])
  have he' := long_disk (by norm_num : (1:ℝ)/16 ≤ 1) hz
  have top : ‖(A.length:ℂ)*Complex.exp z‖ ≤ (A.length:ℝ)*(Real.exp 1*Real.exp x) := by
    rw [norm_mul,Complex.norm_natCast]
    gcongr
  have g : (floorD u)⁻¹*3 ≤ (floorD u)⁻¹*3/u*Real.exp x := by
    conv_lhs => rw [← div_mul_cancel₀ ((floorD u)⁻¹*3) hu.ne']
    gcongr
  have hb := mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ (A.length:ℝ)*(floorD u)⁻¹*3 by positivity)
  have hh := norm_sub_norm_le (F A z) ((A.length:ℂ)*Complex.exp z)
  unfold amplitude
  linarith [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℝ) A.length)]
theorem cauchy_bound {u x : ℝ} (hu : 0 < u) (hx : u ≤ Real.exp x)
    (A : List ℝ) (ha : ∀ a ∈ A, -1 ≤ a ∧ a ≤ 3)
    {z : ℂ} (hz : ‖z-x‖ < 1/32) (j : ℕ) :
    ‖iteratedDeriv j (F A) z‖ ≤
      j.factorial * (amplitude u*A.length*Real.exp x) / (1/32)^j := by
  rw [show (1:ℝ)/32 = (1/16)/2 by norm_num] at hz ⊢
  apply cauchy (by norm_num) (hol A ha x) hz
  intro w hw
  exact growth hu hx A ha (by simpa [mem_ball,dist_eq_norm] using hw)
def radius (u : ℝ) := min (u/32) (Real.exp 1)⁻¹
theorem radius_pos {u : ℝ} (hu : 0 < u) : 0 < radius u := by
  unfold radius
  positivity
theorem asymptotic {u x : ℝ} (hu : 0 < u) (hx : u ≤ Real.exp x)
    (A : List ℝ) (ha : ∀ a ∈ A, -1 ≤ a ∧ a ≤ 3)
    {z : ℂ} (hz : ‖z-x‖ < 1/32) (j : ℕ) :
    ‖iteratedDeriv j (F A) z - (A.length:ℂ) * Complex.exp z‖ ≤
      (j.factorial * ((floorD u)⁻¹ * 3 * Real.exp 1) / radius u ^ j) *
        A.length * Real.exp x ^ j * Real.exp (-(Complex.exp z).re) := by
  have he : Real.exp 1 * radius u ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos 1).le).trans_eq
      (mul_inv_cancel₀ (Real.exp_pos 1).ne')
  have hr : radius u / Real.exp x ≤ (1/16)/2 := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    exact (show radius u ≤ u/32 from min_le_left _ _).trans (by linarith)
  have hp := floor_pos hu
  have h := tight (N := A.length) (C := A.length*(floorD u)⁻¹*3)
    (by norm_num : (1:ℝ)/16 ≤ 1) (radius_pos hu) hr he (by positivity)
    (by linarith : ‖z-(x:ℂ)‖ < 1/16/2) (hol A ha x)
    (fun _ hw => remainder hu hx A ha (by simpa [mem_ball,dist_eq_norm] using hw)) j
  apply h.trans_eq
  rw [sub_eq_add_neg 1, Real.exp_add, div_pow, div_div_eq_mul_div]
  ring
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
theorem kernel_periodic (P : ℂ → ℂ) (d : ℕ) (t : ℝ) :
    Function.Periodic (kernel P d t) (2 * π) := by
  intro θ
  simp only [kernel, deriv_circleMap, periodic_circleMap 0 t θ]
theorem kernel_integral (P : ℂ → ℂ) (hP : Differentiable ℂ P) (d : ℕ) {t : ℝ}
    (ht : 0 < t) :
    (∫ θ : ℝ in -π..π, kernel P d t θ) =
      (2 * (π : ℂ) * I / d.factorial) * iteratedDeriv d P 0 := by
  have he := (kernel_periodic P d t).intervalIntegral_add_eq (-π) 0
  rw [show -π + 2*π = π by ring, zero_add] at he
  rw [he]
  have hc := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul
    (c := 0) ht d hP.differentiableOn
  simpa only [circleIntegral, sub_zero, smul_eq_mul, kernel] using hc
theorem kernel_phase (B P : ℂ → ℂ) (d : ℕ) {t : ℝ} (ht : 0 < t)
    (hb : B t ≠ 0) (θ : ℝ) :
    P ((t : ℂ) * Complex.exp ((θ : ℂ) * I)) / B t *
        Complex.exp (-(d : ℂ) * ((θ : ℂ) * I)) =
      ((t : ℂ)^d / (I * B t)) * kernel P d t θ := by
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  have hp := Complex.exp_ne_zero ((θ : ℂ) * I)
  have hi := Complex.I_ne_zero
  rw [neg_mul, Complex.exp_neg, Complex.exp_natCast_mul, kernel, deriv_circleMap,
      circleMap_zero, pow_succ, mul_pow]
  field_simp
theorem extract (B P : ℂ → ℂ) (hP : Differentiable ℂ P) (n d : ℕ)
    {α t : ℝ} (hd : (n : ℝ) * α = d) (ht : 0 < t) (hb : B t ≠ 0) :
    IB B P n α t = (t : ℂ)^d * coeff P d / B t := by
  unfold IB
  simp only [hd, Complex.ofReal_natCast, kernel_phase B P d ht hb]
  rw [intervalIntegral.integral_const_mul, kernel_integral P hP d ht, coeff]
  have hpi := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hi := Complex.I_ne_zero
  have hf : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  field_simp
theorem ratio (B P : ℂ → ℂ) (hB : Differentiable ℂ B) (hP : Differentiable ℂ P)
    (n d : ℕ) {α t : ℝ} (hd : (n : ℝ) * α = d) (ht : 0 < t)
    (hb : B t ≠ 0) (hc : coeff B d ≠ 0) :
    IB B P n α t / IB B B n α t = coeff P d / coeff B d := by
  rw [extract B P hP n d hd ht hb, extract B B hB n d hd ht hb]
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp
def psi (B : ℂ → ℂ) (z : ℝ) : ℝ := Real.log (B (Real.exp z)).re
def LB (B : ℂ → ℂ) (n : ℕ) (α z : ℝ) : ℝ :=
  psi B z - (n : ℝ) * α * z + Real.log (IB B B n α (Real.exp z)).re
theorem self_integral (B : ℂ → ℂ) (hB : Differentiable ℂ B) (n d : ℕ)
    {α t b c : ℝ} (hd : (n : ℝ) * α = d) (ht : 0 < t)
    (hb : 0 < b) (hc : 0 < c) (eb : B t = b) (ec : coeff B d = c) :
    IB B B n α t = ((t^d * c / b : ℝ) : ℂ) ∧ 0 < (IB B B n α t).re := by
  have hb' : B t ≠ 0 := by rw [eb]; exact Complex.ofReal_ne_zero.mpr hb.ne'
  rw [extract B B hB n d hd ht hb', eb, ec, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  exact ⟨rfl, div_pos (mul_pos (pow_pos ht d) hc) hb⟩
theorem log_identity (B : ℂ → ℂ) (hB : Differentiable ℂ B) (n d : ℕ)
    {α z b c : ℝ} (hd : (n : ℝ) * α = d) (hb : 0 < b) (hc : 0 < c)
    (eb : B (Real.exp z) = b) (ec : coeff B d = c) :
    LB B n α z = Real.log c := by
  have ht := Real.exp_pos z
  have hp := pow_pos ht d
  rw [LB, psi, (self_integral B hB n d hd ht hb hc eb ec).1, eb, hd,
      Complex.ofReal_re, Complex.ofReal_re, Real.log_div (mul_pos hp hc).ne' hb.ne',
      Real.log_mul hp.ne' hc.ne', Real.log_pow, Real.log_exp]
  ring
theorem interpolation (B P : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hP : Differentiable ℂ P) (n d : ℕ) (hn : 0 < n)
    {z b c : ℝ} (hb : 0 < b) (hc : 0 < c) (eb : B (Real.exp z) = b)
    (ec : coeff B d = c) :
    let α : ℝ := (d : ℝ) / n
    let t := Real.exp z
    LB B n α z = Real.log c ∧ IB B P n α t / IB B B n α t = coeff P d / coeff B d := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd : (n : ℝ) * ((d : ℝ) / n) = d := mul_div_cancel₀ _ hn'
  have hb' : B (Real.exp z) ≠ 0 := by rw [eb]; exact Complex.ofReal_ne_zero.mpr hb.ne'
  have hc' : coeff B d ≠ 0 := by rw [ec]; exact Complex.ofReal_ne_zero.mpr hc.ne'
  exact ⟨log_identity B hB n d hd hb hc eb ec,
    ratio B P hB hP n d hd (Real.exp_pos z) hb' hc'⟩
theorem coeff_of_self_integral (B : ℂ → ℂ) (hB : Differentiable ℂ B) (n d : ℕ)
    {α t b a : ℝ} (hd : (n : ℝ) * α = d) (ht : 0 < t)
    (hb : 0 < b) (ha : 0 < a) (eb : B t = b) (ea : IB B B n α t = a) :
    coeff B d = ((a*b/t^d : ℝ) : ℂ) ∧ 0 < a*b/t^d := by
  have hb' : B t ≠ 0 := by rw [eb]; exact Complex.ofReal_ne_zero.mpr hb.ne'
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  refine ⟨?_, div_pos (mul_pos ha hb) (pow_pos ht d)⟩
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul, ← ea,
      extract B B hB n d hd ht hb', ← eb]
  field_simp
theorem interpolation_from_integral (B P : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hP : Differentiable ℂ P) (n d : ℕ) (hn : 0 < n)
    {z b a : ℝ} (hb : 0 < b) (ha : 0 < a) (eb : B (Real.exp z) = b)
    (ea : IB B B n ((d : ℝ)/n) (Real.exp z) = a) :
    let α : ℝ := (d : ℝ) / n
    let t := Real.exp z
    0 < (coeff B d).re ∧ (coeff B d).im = 0 ∧
      LB B n α z = Real.log (coeff B d).re ∧
      IB B P n α t / IB B B n α t = coeff P d / coeff B d := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd : (n : ℝ) * ((d : ℝ) / n) = d := mul_div_cancel₀ _ hn'
  obtain ⟨ec, hc⟩ := coeff_of_self_integral B hB n d hd (Real.exp_pos z) hb ha eb ea
  obtain ⟨hl, hr⟩ := interpolation B P hB hP n d hn hb hc eb ec
  refine ⟨?_, ?_, ?_, hr⟩
  · rw [ec, Complex.ofReal_re]; exact hc
  · rw [ec, Complex.ofReal_im]
  · rw [ec, Complex.ofReal_re]; exact hl
end
end Coupon.ExactInterpolation
namespace Coupon.LocalGaussian
open Set MeasureTheory
noncomputable def quad (b : ℂ) (θ : ℝ) : ℂ := -b * (θ : ℂ)^2 / 2
theorem quad_re (b : ℂ) (θ : ℝ) : (quad b θ).re = -b.re * θ^2 / 2 := by
  rw [quad, ← Complex.ofReal_pow, Complex.div_ofNat_re, Complex.mul_re,
      Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
theorem gaussian_decay {b : ℂ} {c R : ℝ} (hb : c*R ≤ b.re) (θ : ℝ) :
    ‖Complex.exp (quad b θ)‖ ≤ Real.exp (-(c*R) * θ^2 / 2) := by
  rw [Complex.norm_exp, quad_re, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg θ)]
theorem exp_difference (z w : ℂ) :
    ‖Complex.exp z - Complex.exp w‖ ≤ ‖z-w‖ * Real.exp (w.re + ‖z-w‖) := by
  have h : ‖Complex.exp (z-w) - 1‖ ≤ ‖z-w‖ * Real.exp ‖z-w‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (z-w) 1
  have e : Complex.exp z - Complex.exp w = (Complex.exp (z-w) - 1) * Complex.exp w := by
    rw [sub_mul, ← Complex.exp_add, sub_add_cancel, one_mul]
  rw [e, norm_mul, Complex.norm_exp, add_comm w.re, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
theorem exponent_bound {b z : ℂ} {c C R θ : ℝ} (hR : 0 ≤ R) (hb : c*R ≤ b.re)
    (hz : ‖z - quad b θ‖ ≤ C*R*|θ|^3) (hs : C*|θ| ≤ c/4) :
    (quad b θ).re + ‖z - quad b θ‖ ≤ -(c*R) * θ^2 / 4 := by
  have h := mul_le_mul_of_nonneg_right hs (show 0 ≤ R*θ^2 by positivity)
  have h' := mul_le_mul_of_nonneg_right hb (sq_nonneg θ)
  rw [pow_succ, sq_abs] at hz
  rw [quad_re]
  linarith
theorem perturbed_decay {b z : ℂ} {c C R θ : ℝ} (hR : 0 ≤ R) (hb : c*R ≤ b.re)
    (hz : ‖z - quad b θ‖ ≤ C*R*|θ|^3) (hs : C*|θ| ≤ c/4) :
    ‖Complex.exp z‖ ≤ Real.exp (-(c*R) * θ^2 / 4) := by
  rw [Complex.norm_exp, Real.exp_le_exp]
  have h := Complex.re_le_norm (z - quad b θ)
  rw [Complex.sub_re] at h
  linarith [exponent_bound hR hb hz hs]
theorem local_error {b z : ℂ} {c C R θ : ℝ} (hR : 0 ≤ R) (hb : c*R ≤ b.re)
    (hz : ‖z - quad b θ‖ ≤ C*R*|θ|^3) (hs : C*|θ| ≤ c/4) :
    ‖Complex.exp z - Complex.exp (quad b θ)‖ ≤
      C*R*|θ|^3 * Real.exp (-(c*R) * θ^2 / 4) := by
  apply (exp_difference z (quad b θ)).trans
  exact mul_le_mul hz (Real.exp_le_exp.mpr (exponent_bound hR hb hz hs))
    (Real.exp_pos _).le ((norm_nonneg _).trans hz)
theorem primitive (a x : ℝ) :
    HasDerivAt (fun u : ℝ => -(1+a*u^2) * Real.exp (-(a*u^2)))
      (2*a^2 * (x^3 * Real.exp (-(a*x^2)))) x := by
  have h : HasDerivAt (fun u : ℝ => u^2) (2*x) x := by
    simpa only [sq, one_mul, mul_one, two_mul, Pi.mul_apply] using! (hasDerivAt_id' x).mul (hasDerivAt_id' x)
  have hh := h.const_mul a
  convert ((hh.const_add 1).neg.mul hh.neg.exp) using 1
  simp only [Pi.neg_apply]
  ring
theorem half_integral (a δ : ℝ) :
    2*a^2 * (∫ x : ℝ in 0..δ, x^3 * Real.exp (-(a*x^2))) =
      1 - (1+a*δ^2) * Real.exp (-(a*δ^2)) := by
  rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => primitive a x)
        (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring
theorem moment {a δ : ℝ} (ha : 0 < a) (hd : 0 ≤ δ) :
    (∫ x : ℝ in -δ..δ, |x|^3 * Real.exp (-(a*x^2))) ≤ 1/a^2 := by
  let f := fun x : ℝ => |x|^3 * Real.exp (-(a*x^2))
  have hf : Continuous f := by unfold f; fun_prop
  have side : (∫ x in -δ..0, f x) = ∫ x in 0..δ, f x := by
    have he := intervalIntegral.integral_comp_neg (a := 0) (b := δ) f
    simpa only [f, neg_zero, abs_neg, neg_sq] using he.symm
  have hplus : (∫ x in 0..δ, f x) = ∫ x in 0..δ, x^3 * Real.exp (-(a*x^2)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hd]
    intro x hx
    simp only [f, abs_of_nonneg hx.1]
  change (∫ x in -δ..δ, f x) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-δ) 0) (hf.intervalIntegrable 0 δ), side, hplus,
    le_div_iff₀ (by positivity : 0 < a^2)]
  have hpos : 0 ≤ (1+a*δ^2) * Real.exp (-(a*δ^2)) := by positivity
  linarith [half_integral a δ]
theorem integrated_envelope {c C R δ : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hR : 0 < R) (hd : 0 ≤ δ) :
    (∫ x : ℝ in -δ..δ, C*R*|x|^3 * Real.exp (-(c*R)*x^2/4)) ≤
      16*C/(c^2*R) := by
  have he (x : ℝ) : -(c*R)*x^2/4 = -((c*R/4)*x^2) := by ring
  simp only [he, mul_assoc (C*R)]
  rw [intervalIntegral.integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (moment (a := c*R/4) (by positivity) hd)
    (show 0 ≤ C*R by positivity)).trans
  apply le_of_eq
  field_simp
  ring
theorem integral_error {b : ℂ} {c C R δ : ℝ} {z : ℝ → ℂ}
    (hc : 0 < c) (hC : 0 ≤ C) (hR : 0 < R) (hd : 0 ≤ δ)
    (hb : c*R ≤ b.re) (hs : C*δ ≤ c/4)
    (hz : ∀ x ∈ Icc (-δ) δ, ‖z x - quad b x‖ ≤ C*R*|x|^3)
    (hcont : ContinuousOn z (Icc (-δ) δ)) :
    ‖∫ x : ℝ in -δ..δ, Complex.exp (z x) - Complex.exp (quad b x)‖ ≤
      16*C/(c^2*R) := by
  have hle : -δ ≤ δ := by linarith
  have hq : Continuous (quad b) := by unfold quad; fun_prop
  have hi : ContinuousOn (fun x => ‖Complex.exp (z x) - Complex.exp (quad b x)‖)
      (uIcc (-δ) δ) := by
    rw [uIcc_of_le hle]
    exact ((Complex.continuous_exp.comp_continuousOn hcont).sub
      (Complex.continuous_exp.comp hq).continuousOn).norm
  refine (intervalIntegral.norm_integral_le_integral_norm hle).trans
    (le_trans ?_ (integrated_envelope hc hC hR hd))
  apply intervalIntegral.integral_mono_on hle hi.intervalIntegrable
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro x hx
  have hu := abs_le.mpr hx
  exact local_error hR.le hb (hz x hx) ((mul_le_mul_of_nonneg_left hu hC).trans hs)
end Coupon.LocalGaussian
namespace Coupon.CubicTaylor
open Complex Metric Set LocalGaussian
theorem segment_estimate {g g' : ℂ → ℂ} {z h : ℂ} {M : ℝ}
    (hd : ∀ w ∈ segment ℝ z (z+h), HasDerivAt g (g' w) w)
    (hb : ∀ w ∈ segment ℝ z (z+h), ‖g' w‖ ≤ M)
    {y : ℂ} (hy : y ∈ segment ℝ z (z+h)) :
    ‖g y - g z‖ ≤ M * ‖h‖ := by
  have hz := left_mem_segment ℝ z (z+h)
  have hm := (norm_nonneg _).trans (hb z hz)
  have hs := (convex_segment z (z+h) (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (hd w hw).hasDerivWithinAt) hb hz hy
  have hh := norm_sub_le_of_mem_segment hy
  rw [add_sub_cancel_left] at hh
  exact hs.trans (mul_le_mul_of_nonneg_left hh hm)
theorem second_uniform {f : ℂ → ℂ} {z h : ℂ} {M : ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) (hseg : segment ℝ z (z+h) ⊆ s)
    (hb : ∀ w ∈ segment ℝ z (z+h), ‖deriv (deriv f) w‖ ≤ M)
    {y : ℂ} (hy : y ∈ segment ℝ z (z+h)) :
    ‖f y - f z - deriv f z * (y-z)‖ ≤ M * ‖h‖^2 := by
  have h₁ (w : ℂ) (hw : w ∈ segment ℝ z (z+h)) :
      ‖deriv f w - deriv f z‖ ≤ M * ‖h‖ :=
    segment_estimate (g := deriv f)
      (fun v hv => ((hf.deriv hs).differentiableAt (hs.mem_nhds (hseg hv))).hasDerivAt) hb hw
  have hd (w : ℂ) (hw : w ∈ segment ℝ z (z+h)) :
      HasDerivAt (fun v => f v - deriv f z * (v-z)) (deriv f w - deriv f z) w := by
    have e := ((hasDerivAt_id' w).sub_const z).const_mul (deriv f z)
    rw [mul_one] at e
    exact (hf.differentiableAt (hs.mem_nhds (hseg hw))).hasDerivAt.sub e
  have e := segment_estimate hd h₁ hy
  rw [sub_self, mul_zero, sub_zero, sub_right_comm, mul_assoc, ← sq] at e
  exact e
theorem second {f : ℂ → ℂ} {z h : ℂ} {M : ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) (hseg : segment ℝ z (z+h) ⊆ s)
    (hb : ∀ w ∈ segment ℝ z (z+h), ‖deriv (deriv f) w‖ ≤ M) :
    ‖f (z+h) - f z - deriv f z*h‖ ≤ M*‖h‖^2 := by
  simpa only [add_sub_cancel_left] using
    second_uniform hs hf hseg hb (right_mem_segment ℝ z (z+h))
theorem quadratic_derivative (b z w : ℂ) :
    HasDerivAt (fun v : ℂ => b * (v-z)^2 / 2) (b * (w-z)) w := by
  have e := (hasDerivAt_id' w).sub_const z
  have d := ((e.mul e).const_mul b).div_const 2
  simp only [Pi.mul_apply, one_mul, mul_one] at d
  rw [show b * (w-z) = b * ((w-z)+(w-z)) / 2 by ring]
  simpa only [sq] using! d
theorem third {f : ℂ → ℂ} {z h : ℂ} {M : ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) (hseg : segment ℝ z (z+h) ⊆ s)
    (hb : ∀ w ∈ segment ℝ z (z+h), ‖deriv (deriv (deriv f)) w‖ ≤ M) :
    ‖f (z+h) - f z - deriv f z*h - deriv (deriv f) z*h^2/2‖ ≤ M*‖h‖^3 := by
  have h₂ (w : ℂ) (hw : w ∈ segment ℝ z (z+h)) :
      ‖deriv f w - deriv f z - deriv (deriv f) z * (w-z)‖ ≤ M*‖h‖^2 :=
    second_uniform hs (hf.deriv hs) hseg hb hw
  have hd (w : ℂ) (hw : w ∈ segment ℝ z (z+h)) :
      HasDerivAt (fun v => f v - f z - deriv f z*(v-z) - deriv (deriv f) z*(v-z)^2/2)
        (deriv f w - deriv f z - deriv (deriv f) z * (w-z)) w := by
    have e := ((hasDerivAt_id' w).sub_const z).const_mul (deriv f z)
    rw [mul_one] at e
    have d := (hf.differentiableAt (hs.mem_nhds (hseg hw))).hasDerivAt
    exact ((d.sub_const (f z)).sub e).sub (quadratic_derivative _ _ _)
  have h₃ := segment_estimate hd h₂ (right_mem_segment ℝ z (z+h))
  rw [mul_assoc, ← pow_succ] at h₃
  simpa using h₃
theorem segment_ball {z h : ℂ} {r : ℝ} (hr : ‖h‖ < r) :
    segment ℝ z (z+h) ⊆ ball z r := by
  intro w hw
  rw [mem_ball, dist_eq_norm]
  have hh := norm_sub_le_of_mem_segment hw
  rw [add_sub_cancel_left] at hh
  exact hh.trans_lt hr
theorem second_ball {f : ℂ → ℂ} {z h : ℂ} {M r : ℝ}
    (hf : DifferentiableOn ℂ f (ball z r)) (hr : ‖h‖ < r)
    (hb : ∀ w ∈ segment ℝ z (z+h), ‖deriv (deriv f) w‖ ≤ M) :
    ‖f (z+h) - f z - deriv f z*h‖ ≤ M*‖h‖^2 :=
  second isOpen_ball hf (segment_ball hr) hb
theorem third_ball {f : ℂ → ℂ} {z h : ℂ} {M r : ℝ}
    (hf : DifferentiableOn ℂ f (ball z r)) (hr : ‖h‖ < r)
    (hb : ∀ w ∈ segment ℝ z (z+h), ‖deriv (deriv (deriv f)) w‖ ≤ M) :
    ‖f (z+h) - f z - deriv f z*h - deriv (deriv f) z*h^2/2‖ ≤ M*‖h‖^3 :=
  third isOpen_ball hf (segment_ball hr) hb
noncomputable def phase (f : ℂ → ℂ) (z : ℂ) (θ : ℝ) : ℂ :=
  f (z + I*θ) - f z - deriv f z*(I*θ)
theorem norm_shift (θ : ℝ) : ‖I*(θ : ℂ)‖ = |θ| := by
  rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
theorem arc_remainder {f : ℂ → ℂ} {z : ℂ} {M r θ : ℝ}
    (hf : DifferentiableOn ℂ f (ball z r)) (hr : |θ| < r)
    (hb : ∀ w ∈ segment ℝ z (z+I*θ), ‖deriv (deriv (deriv f)) w‖ ≤ M) :
    ‖phase f z θ - quad (deriv (deriv f) z) θ‖ ≤ M*|θ|^3 := by
  have h := third_ball hf (show ‖I*(θ:ℂ)‖ < r by rwa [norm_shift]) hb
  rw [norm_shift, mul_pow, Complex.I_sq, ← mul_assoc (deriv (deriv f) z), mul_neg_one] at h
  exact h
theorem arc_second {f : ℂ → ℂ} {z : ℂ} {M r θ : ℝ}
    (hf : DifferentiableOn ℂ f (ball z r)) (hr : |θ| < r)
    (hb : ∀ w ∈ segment ℝ z (z+I*θ), ‖deriv (deriv f) w‖ ≤ M) :
    ‖phase f z θ‖ ≤ M*|θ|^2 := by
  have h := second_ball hf (show ‖I*(θ:ℂ)‖ < r by rwa [norm_shift]) hb
  rw [norm_shift] at h
  exact h
theorem phase_continuous {f : ℂ → ℂ} {z : ℂ} {r δ : ℝ}
    (hf : DifferentiableOn ℂ f (ball z r)) (hr : δ < r) :
    ContinuousOn (phase f z) (Icc (-δ) δ) := by
  have hs : Continuous (fun θ : ℝ => z + I*θ) := by fun_prop
  have hm : MapsTo (fun θ : ℝ => z + I*θ) (Icc (-δ) δ) (ball z r) := by
    intro θ hθ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_shift]
    exact lt_of_le_of_lt (abs_le.mpr hθ) hr
  have hc : ContinuousOn (fun θ : ℝ => f (z + I*θ)) (Icc (-δ) δ) :=
    hf.continuousOn.comp hs.continuousOn hm
  exact (hc.sub continuousOn_const).sub (Continuous.continuousOn (by fun_prop))
theorem integrated_error {f : ℂ → ℂ} {z : ℂ} {c C R δ r : ℝ}
    (hf : DifferentiableOn ℂ f (ball z r))
    (hc : 0 < c) (hC : 0 ≤ C) (hR : 0 < R) (hd : 0 ≤ δ) (hr : δ < r)
    (hb : c*R ≤ (deriv (deriv f) z).re) (hs : C*δ ≤ c/4)
    (h₃ : ∀ w ∈ closedBall z δ, ‖deriv (deriv (deriv f)) w‖ ≤ C*R) :
    ‖∫ θ : ℝ in -δ..δ, Complex.exp (phase f z θ) -
       Complex.exp (quad (deriv (deriv f) z) θ)‖ ≤ 16*C/(c^2*R) := by
  apply LocalGaussian.integral_error hc hC hR hd hb hs _ (phase_continuous hf hr)
  intro θ hθ
  have ht := abs_le.mpr hθ
  apply arc_remainder hf (ht.trans_lt hr)
  intro w hw
  apply h₃
  rw [mem_closedBall, dist_eq_norm]
  have hw' := norm_sub_le_of_mem_segment hw
  rw [add_sub_cancel_left, norm_shift] at hw'
  exact hw'.trans ht
theorem normalized_error {f : ℂ → ℂ} {z : ℂ} {c C R δ r : ℝ}
    (hf : DifferentiableOn ℂ f (ball z r))
    (hc : 0 < c) (hC : 0 ≤ C) (hR : 0 < R) (hd : 0 ≤ δ) (hr : δ < r)
    (hb : c*R ≤ (deriv (deriv f) z).re) (hs : C*δ ≤ c/4)
    (h₃ : ∀ w ∈ closedBall z δ, ‖deriv (deriv (deriv f)) w‖ ≤ C*R) :
    ‖(∫ θ : ℝ in -δ..δ, Complex.exp (phase f z θ)) / (2 * (Real.pi : ℂ)) -
     (∫ θ : ℝ in -δ..δ, Complex.exp (quad (deriv (deriv f) z) θ)) /
       (2 * (Real.pi : ℂ))‖ ≤ (16*C/(c^2*R)) / (2*Real.pi) := by
  have hi : ContinuousOn (fun θ => Complex.exp (phase f z θ)) (uIcc (-δ) δ) := by
    rw [uIcc_of_le (by linarith : -δ ≤ δ)]
    exact Complex.continuous_exp.comp_continuousOn (phase_continuous hf hr)
  have hj : Continuous (fun θ => Complex.exp (quad (deriv (deriv f) z) θ)) := by
    unfold quad
    fun_prop
  have hn : ‖2 * (Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [← sub_div, ← intervalIntegral.integral_sub hi.intervalIntegrable
    (hj.intervalIntegrable _ _), norm_div, hn]
  exact div_le_div_of_nonneg_right (integrated_error hf hc hC hR hd hr hb hs h₃)
    (by positivity)
end Coupon.CubicTaylor
namespace Coupon.GaussianTail
open Set MeasureTheory LocalGaussian
noncomputable def gauss (b : ℂ) (x : ℝ) := Complex.exp (quad b x)
theorem gauss_eq (b : ℂ) (x : ℝ) :
    gauss b x = Complex.exp (-(b/2) * (x : ℂ)^2) := by
  rw [gauss, quad]
  congr 1
  ring
theorem half_re {b : ℂ} (hb : 0 < b.re) : 0 < (b/2).re := by
  rw [Complex.div_ofNat_re]
  exact half_pos hb
theorem integrable {b : ℂ} (hb : 0 < b.re) : Integrable (gauss b) := by
  rw [funext (gauss_eq b)]
  exact integrable_cexp_neg_mul_sq (half_re hb)
theorem whole {b : ℂ} (hb : 0 < b.re) :
    (∫ x : ℝ, gauss b x) = ((Real.pi : ℂ) / (b/2))^(1/2 : ℂ) := by
  rw [funext (gauss_eq b)]
  exact integral_gaussian_complex (half_re hb)
theorem twice_half {b : ℂ} (hb : 0 < b.re) :
    (∫ x : ℝ, gauss b x) = 2 * ∫ x : ℝ in Ioi 0, gauss b x := by
  rw [whole hb, funext (gauss_eq b), integral_gaussian_complex_Ioi (half_re hb),
    mul_div_cancel₀ _ two_ne_zero]
theorem symmetric_window (b : ℂ) (δ : ℝ) :
    (∫ x : ℝ in -δ..δ, gauss b x) = 2 * ∫ x : ℝ in 0..δ, gauss b x := by
  have hc : Continuous (gauss b) := by unfold gauss quad; fun_prop
  have h : (∫ x : ℝ in -δ..0, gauss b x) = ∫ x : ℝ in 0..δ, gauss b x := by
    have he := intervalIntegral.integral_comp_neg (a := 0) (b := δ) (gauss b)
    simpa only [gauss, quad, neg_zero, Complex.ofReal_neg, neg_sq] using he.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-δ) 0) (hc.intervalIntegrable 0 δ), h, two_mul]
theorem tail_eq {b : ℂ} {δ : ℝ} (hb : 0 < b.re) (hd : 0 ≤ δ) :
    (∫ x : ℝ in -δ..δ, gauss b x) - (∫ x : ℝ, gauss b x) =
      -(2 * ∫ x : ℝ in Ioi δ, gauss b x) := by
  rw [symmetric_window, twice_half hb, ← intervalIntegral.integral_Ioi_sub_Ioi
    (integrable hb).integrableOn hd]
  ring
theorem tangent {b : ℂ} {a : ℝ} (ha : 0 < a) (hb : a ≤ b.re) (x δ : ℝ) :
    ‖gauss b x‖ ≤ Real.exp (a*δ^2/2) * Real.exp (-(a*δ)*x) := by
  have h := gaussian_decay (c := a) (R := 1) (by simpa using hb) x
  apply h.trans
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_nonneg ha.le (sq_nonneg (x-δ))]
theorem one_tail {b : ℂ} {a δ : ℝ} (ha : 0 < a) (hb : a ≤ b.re) (hd : 0 < δ) :
    ‖∫ x : ℝ in Ioi δ, gauss b x‖ ≤ 1/(a*δ) * Real.exp (-a*δ^2/2) := by
  have hneg : -(a*δ) < 0 := neg_neg_of_pos (mul_pos ha hd)
  have hf : IntegrableOn (fun x => ‖gauss b x‖) (Ioi δ) :=
    (integrable (ha.trans_le hb)).norm.integrableOn
  have hg : IntegrableOn (fun x => Real.exp (a*δ^2/2) * Real.exp (-(a*δ)*x)) (Ioi δ) :=
    (integrableOn_exp_mul_Ioi hneg δ).integrable.const_mul _
  refine (norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_on hf hg measurableSet_Ioi (fun x _ => tangent ha hb x δ)).trans ?_)
  rw [integral_const_mul, integral_exp_mul_Ioi hneg, neg_div_neg_eq,
    ← mul_div_assoc, ← Real.exp_add, show a*δ^2/2 + -(a*δ)*δ = -a*δ^2/2 by ring]
  apply le_of_eq
  ring
theorem truncation {b : ℂ} {c R δ : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hd : 0 < δ) (hb : c*R ≤ b.re) :
    ‖(∫ x : ℝ in -δ..δ, gauss b x) - (∫ x : ℝ, gauss b x)‖ ≤
      2 / (δ*c*R) * Real.exp (-(c*R)*δ^2/2) := by
  have ha := mul_pos hc hR
  rw [tail_eq (ha.trans_le hb) hd.le, norm_neg, norm_mul,
    show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact (mul_le_mul_of_nonneg_left (one_tail ha hb hd) (by norm_num : (0 : ℝ) ≤ 2)).trans
    (le_of_eq (by ring))
theorem principal_normalization {b : ℂ} (hb : 0 < b.re) :
    ((Real.pi : ℂ) / (b/2))^(1/2 : ℂ) / (2*(Real.pi : ℂ)) =
      1 / ((2*(Real.pi : ℂ)*b)^(1/2 : ℂ)) := by
  let p : ℝ := 2*Real.pi
  have hp : 0 < p := by unfold p; positivity
  have hp' : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hb' := Complex.ne_zero_of_re_pos hb
  have ha : b.arg ≠ Real.pi := fun e => (not_lt.mpr hb.le) (Complex.arg_eq_pi_iff.mp e).1
  have e : (2 : ℂ) * Real.pi = (p : ℂ) := by simp [p]
  have u : (Real.pi : ℂ) / (b/2) = (p : ℂ) * b⁻¹ := by
    rw [← e]
    field_simp
  have hs : ((p : ℂ)^(1/2 : ℂ)) * ((p : ℂ)^(1/2 : ℂ)) = p := by
    rw [← Complex.cpow_add _ _ hp', show (1/2 : ℂ) + 1/2 = 1 by ring, Complex.cpow_one]
  have hn : ((p : ℂ)^(1/2 : ℂ)) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hs
    exact hp' hs.symm
  have hn' : b^(1/2 : ℂ) ≠ 0 := by
    intro hz
    have hm := Complex.cpow_add (1/2 : ℂ) (1/2 : ℂ) hb'
    rw [hz, zero_mul, show (1/2 : ℂ) + 1/2 = 1 by ring, Complex.cpow_one] at hm
    exact hb' hm
  rw [e, u, Complex.ofReal_mul_cpow hp.le, Complex.ofReal_mul_cpow hp.le,
    Complex.inv_cpow _ _ ha]
  field_simp
  exact (sq _).trans hs
theorem normalized_whole {b : ℂ} (hb : 0 < b.re) :
    (∫ x : ℝ, gauss b x) / (2 * (Real.pi : ℂ)) =
      1 / ((2*(Real.pi : ℂ)*b)^(1/2 : ℂ)) := by
  rw [whole hb, principal_normalization hb]
theorem normalized_truncation {b : ℂ} {c R δ : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hd : 0 < δ) (hb : c*R ≤ b.re) :
    ‖(∫ x : ℝ in -δ..δ, Complex.exp (quad b x)) / (2 * (Real.pi : ℂ)) -
      1 / ((2*(Real.pi : ℂ)*b)^(1/2 : ℂ))‖ ≤
      1 / (Real.pi*δ*c*R) * Real.exp (-(c*R)*δ^2/2) := by
  have hpos := (mul_pos hc hR).trans_le hb
  have hn : ‖2 * (Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [← normalized_whole hpos, ← sub_div, norm_div, hn]
  refine (div_le_div_of_nonneg_right (truncation hc hR hd hb) (by positivity : 0 ≤ 2*Real.pi)).trans ?_
  apply le_of_eq
  ring
theorem central_arc {f : ℂ → ℂ} {z : ℂ} {c C R δ r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball z r))
    (hc : 0 < c) (hC : 0 ≤ C) (hR : 0 < R) (hd : 0 < δ) (hr : δ < r)
    (hb : c*R ≤ (deriv (deriv f) z).re) (hs : C*δ ≤ c/4)
    (h₃ : ∀ w ∈ Metric.closedBall z δ, ‖deriv (deriv (deriv f)) w‖ ≤ C*R) :
    ‖(∫ θ : ℝ in -δ..δ, Complex.exp (CubicTaylor.phase f z θ)) / (2 * (Real.pi : ℂ)) -
      1 / ((2*(Real.pi : ℂ)*deriv (deriv f) z)^(1/2 : ℂ))‖ ≤
      (16*C/(c^2*R))/(2*Real.pi) +
      1 / (Real.pi*δ*c*R) * Real.exp (-(c*R)*δ^2/2) := by
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (CubicTaylor.normalized_error hf hc hC hR hd.le hr hb hs h₃)
      (normalized_truncation hc hR hd hb))
end Coupon.GaussianTail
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
theorem approximation (h : Controlled f z₀ a r) :
    ApproximatesLinearOn f (linear a) (ball z₀ r) (halfNorm a) := by
  have d : ∀ z ∈ ball z₀ r, HasDerivWithinAt (fun t => f t - a*t)
      (deriv f z - a) (ball z₀ r) z := by
    intro z hz
    have e := (h z hz).1.hasDerivAt.sub ((hasDerivAt_id' z).const_mul a)
    rw [mul_one] at e
    exact e.hasDerivWithinAt
  intro x hx y hy
  have e := (convex_ball z₀ r).norm_image_sub_le_of_norm_hasDerivWithin_le d
    (fun z hz => (h z hz).2) hy hx
  change ‖f x - f y - a*(x-y)‖ ≤ ‖a‖ / 2 * ‖x-y‖
  rw [show f x - f y - a*(x-y) = f x - a*x - (f y - a*y) by ring]
  exact e
theorem derivative_lower (h : Controlled f z₀ a r) {z : ℂ} (hz : z ∈ ball z₀ r) :
    ‖a‖/2 ≤ ‖deriv f z‖ := by
  have m := norm_sub_norm_le a (deriv f z)
  rw [norm_sub_rev] at m
  linarith [(h z hz).2]
theorem separation (h : Controlled f z₀ a r) {x y : ℂ}
    (hx : x ∈ ball z₀ r) (hy : y ∈ ball z₀ r) :
    ‖a‖/2 * ‖x-y‖ ≤ ‖f x - f y‖ := by
  have e : ‖f x - f y - a*(x-y)‖ ≤ ‖a‖/2 * ‖x-y‖ := approximation h x hx y hy
  have m := norm_sub_norm_le (a*(x-y)) (f x - f y)
  rw [norm_sub_rev (a*(x-y)), norm_mul] at m
  linarith
theorem inverse_bound (ha : a ≠ 0) (h : Controlled f z₀ a r) {x y : ℂ}
    (hx : x ∈ ball z₀ r) (hy : y ∈ ball z₀ r) :
    ‖x-y‖ ≤ 2 * ‖f x - f y‖ / ‖a‖ := by
  rw [le_div_iff₀ (norm_pos_iff.mpr ha)]
  linarith [separation h hx hy]
theorem injective (ha : a ≠ 0) (h : Controlled f z₀ a r) :
    InjOn f (ball z₀ r) := by
  intro x hx y hy eq
  have e := inverse_bound ha h hx hy
  rw [eq, sub_self, norm_zero, mul_zero, zero_div] at e
  exact sub_eq_zero.mp (norm_le_zero_iff.mp e)
theorem onto (ha : a ≠ 0) (h : Controlled f z₀ a r) :
    SurjOn f (ball z₀ r) (ball (f z₀) (r * ‖a‖ / 2)) := by
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw
  let s := 2 * ‖w - f z₀‖ / ‖a‖
  have hp := norm_pos_iff.mpr ha
  have hs : 0 ≤ s := by unfold s; positivity
  have lt : s < r := (div_lt_iff₀ hp).mpr (by linarith)
  have sub : closedBall z₀ s ⊆ ball z₀ r := closedBall_subset_ball lt
  have onto' := (approximation h).surjOn_closedBall_of_nonlinearRightInverse
    (rightInverse ha) hs sub
  have e : (((rightInverse ha).nnNorm : ℝ)⁻¹ - (halfNorm a : ℝ)) * s = ‖w - f z₀‖ := by
    change (‖a⁻¹‖⁻¹ - ‖a‖/2) * (2*‖w - f z₀‖ / ‖a‖) = _
    rw [norm_inv, inv_inv]
    field_simp
    ring
  rw [e] at onto'
  obtain ⟨z,hz,hf⟩ := onto' (show w ∈ closedBall (f z₀) ‖w - f z₀‖ by
    rw [mem_closedBall, dist_eq_norm])
  exact ⟨z, sub hz, hf⟩
theorem exists_unique (ha : a ≠ 0) (h : Controlled f z₀ a r) (w : ℂ)
    (hw : ‖w - f z₀‖ < r * ‖a‖ / 2) :
    ∃! z, z ∈ ball z₀ r ∧ f z = w := by
  obtain ⟨z,hz,he⟩ := onto ha h (show w ∈ ball (f z₀) (r*‖a‖/2) by
    rwa [mem_ball, dist_eq_norm])
  exact ⟨z, ⟨hz,he⟩, fun y hy => injective ha h hy.1 hz (hy.2.trans he.symm)⟩
theorem inverse_disk (hr : 0 < r) (ha : a ≠ 0) (h : Controlled f z₀ a r) :
    ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (ball (f z₀) (r * ‖a‖ / 2)) ∧
      g (f z₀) = z₀ ∧
      (∀ w ∈ ball (f z₀) (r * ‖a‖ / 2),
        g w ∈ ball z₀ r ∧ f (g w) = w ∧
        (∀ z ∈ ball z₀ r, f z = w → z = g w) ∧
        ‖g w - z₀‖ ≤ 2 * ‖w - f z₀‖ / ‖a‖ ∧
        HasDerivAt g (deriv f (g w))⁻¹ w ∧ ‖deriv g w‖ ≤ 2 / ‖a‖) ∧
      (∀ w ∈ ball (f z₀) (r * ‖a‖ / 2), ∀ v ∈ ball (f z₀) (r * ‖a‖ / 2),
        ‖g w - g v‖ ≤ 2 * ‖w-v‖ / ‖a‖) := by
  let D := ball (f z₀) (r * ‖a‖ / 2)
  have hp := norm_pos_iff.mpr ha
  have h₀ : z₀ ∈ ball z₀ r := mem_ball_self hr
  have h₁ : f z₀ ∈ D := mem_ball_self (by positivity)
  have sol (w : ℂ) : ∃ z, w ∈ D → z ∈ ball z₀ r ∧ f z = w := by
    by_cases hw : w ∈ D
    · obtain ⟨z,hz,e⟩ := onto ha h hw
      exact ⟨z,fun _ => ⟨hz,e⟩⟩
    · exact ⟨z₀, fun hw' => (hw hw').elim⟩
  choose g hg using sol
  have bound (w : ℂ) (hw : w ∈ D) (v : ℂ) (hv : v ∈ D) :
      ‖g w - g v‖ ≤ 2 * ‖w-v‖ / ‖a‖ := by
    have e := inverse_bound ha h (hg w hw).1 (hg v hv).1
    rwa [(hg w hw).2,(hg v hv).2] at e
  have lip : LipschitzOnWith ⟨2 / ‖a‖, by positivity⟩ g D := by
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro w hw v hv
    change ‖g w - g v‖ ≤ (2 / ‖a‖) * ‖w-v‖
    rw [div_mul_eq_mul_div]
    exact bound w hw v hv
  have d (w : ℂ) (hw : w ∈ D) : HasDerivAt g (deriv f (g w))⁻¹ w := by
    have nh : D ∈ 𝓝 w := isOpen_ball.mem_nhds hw
    have p : 0 < ‖deriv f (g w)‖ :=
      lt_of_lt_of_le (by positivity) (derivative_lower h (hg w hw).1)
    exact HasDerivAt.of_local_left_inverse (lip.continuousOn.continuousAt nh)
      (h _ (hg w hw).1).1.hasDerivAt (norm_pos_iff.mp p)
      (Eventually.mono nh fun v hv => (hg v hv).2)
  have diff : DifferentiableOn ℂ g D :=
    fun w hw => (d w hw).differentiableAt.differentiableWithinAt
  have center := injective ha h (hg _ h₁).1 h₀ (hg _ h₁).2
  refine ⟨g,diff.analyticOnNhd isOpen_ball,center,?_,bound⟩
  intro w hw
  obtain ⟨mem,eq⟩ := hg w hw
  refine ⟨mem,eq,fun z hz e => injective ha h hz mem (e.trans eq.symm),?_,d w hw,?_⟩
  · simpa only [center] using bound w hw _ h₁
  · rw [(d w hw).deriv, norm_inv, ← one_div]
    have lo := derivative_lower h mem
    exact (div_le_div_iff₀ (by linarith : 0 < ‖deriv f (g w)‖) hp).mpr (by linarith)
theorem controlled_of_second {L : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball z₀ r))
    (hd : DifferentiableOn ℂ (deriv f) (ball z₀ r))
    (hL : ∀ z ∈ ball z₀ r, ‖deriv (deriv f) z‖ ≤ L)
    (nonneg : 0 ≤ L) (small : L*r ≤ ‖deriv f z₀‖/2) :
    Controlled f z₀ (deriv f z₀) r := by
  intro z hz
  refine ⟨(hf z hz).differentiableAt (isOpen_ball.mem_nhds hz), ?_⟩
  have m := (convex_ball z₀ r).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hd t ht).differentiableAt (isOpen_ball.mem_nhds ht)) hL
    (mem_ball_self hr) hz
  rw [mem_ball, dist_eq_norm] at hz
  exact m.trans ((mul_le_mul_of_nonneg_left hz.le nonneg).trans small)
theorem scaled_inverse {n A δ c C : ℝ} {α₀ : ℂ}
    (hn : 0 < n) (hA : 1 ≤ A) (hδ : 0 < δ) (hc : 0 < c) (hC : 0 ≤ C)
    (small : 2*C*δ ≤ c) (center : f z₀ = (n:ℂ)*α₀)
    (hf : DifferentiableOn ℂ f (ball z₀ (δ/A)))
    (slope : c*n*A ≤ ‖deriv f z₀‖)
    (upper : ∀ z ∈ ball z₀ (δ/A), ‖deriv (deriv f) z‖ ≤ C*n*A) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball α₀ (δ*c/2)) ∧ g α₀ = z₀ ∧
      ∀ α ∈ ball α₀ (δ*c/2),
        g α ∈ ball z₀ (δ/A) ∧ f (g α) = (n:ℂ)*α ∧
        (∀ z ∈ ball z₀ (δ/A), f z = (n:ℂ)*α → z = g α) ∧
        ‖g α - z₀‖ ≤ 2 * ‖α-α₀‖ / (c*A) ∧
        HasDerivAt g ((n:ℂ) / deriv f (g α)) α := by
  have Apos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hp : 0 < ‖deriv f z₀‖ := lt_of_lt_of_le (by positivity) slope
  have sz : C*n*A*(δ/A) ≤ ‖deriv f z₀‖ / 2 := by
    calc
      _ = (2*C*δ)*n/2 := by field_simp
      _ ≤ c*n/2 := by gcongr
      _ ≤ c*n*A/2 := by
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hA) (by norm_num)
      _ ≤ _ := by gcongr
  have h := controlled_of_second (div_pos hδ Apos) hf (hf.deriv isOpen_ball) upper
    (by positivity) sz
  obtain ⟨G,H,base,solution,_⟩ := inverse_disk (div_pos hδ Apos) (norm_pos_iff.mp hp) h
  have scale (α : ℂ) : ‖(n:ℂ)*α - f z₀‖ = n*‖α-α₀‖ := by
    rw [center, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]
  have t : MapsTo (fun α : ℂ => (n:ℂ)*α) (ball α₀ (δ*c/2))
      (ball (f z₀) (δ/A*‖deriv f z₀‖/2)) := by
    intro α hα
    rw [mem_ball, dist_eq_norm] at hα ⊢
    rw [scale]
    calc
      _ < n*(δ*c/2) := mul_lt_mul_of_pos_left hα hn
      _ = δ/A*(c*n*A)/2 := by field_simp
      _ ≤ _ := by gcongr
  have an : AnalyticOnNhd ℂ (fun α : ℂ => (n:ℂ)*α) (ball α₀ (δ*c/2)) := by
    intro α _
    exact (analyticAt_const (v := (n:ℂ))).mul analyticAt_id
  refine ⟨G ∘ (fun α => (n:ℂ)*α), H.comp an t, ?_, ?_⟩
  · simpa only [Function.comp_apply, ← center] using base
  intro α hα
  obtain ⟨mem,eq,uniq,bound,d,_⟩ := solution _ (t hα)
  refine ⟨mem,eq,uniq,?_,?_⟩
  · rw [scale] at bound
    refine bound.trans ?_
    calc
      _ ≤ 2 * (n * ‖α-α₀‖) / (c*n*A) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) slope
      _ = _ := by field_simp
  · have e := d.comp α ((hasDerivAt_id' α).const_mul (n:ℂ))
    rw [mul_one, mul_comm] at e
    rw [div_eq_mul_inv]
    exact e
open scoped ComplexConjugate
theorem real_disk {b ρ : ℝ} {w : ℂ} (hw : w ∈ ball (b:ℂ) ρ) :
    conj w ∈ ball (b:ℂ) ρ ∧ (w.re:ℂ) ∈ ball (b:ℂ) ρ := by
  rw [mem_ball, dist_eq_norm] at hw
  constructor
  · rw [mem_ball, dist_eq_norm, ← Complex.conj_ofReal b, ← map_sub, Complex.norm_conj]
    exact hw
  · rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact lt_of_le_of_lt (Complex.abs_re_le_norm (w - b)) hw
def Branch (f g : ℂ → ℂ) (n x b R ρ : ℝ) : Prop :=
  AnalyticOnNhd ℂ g (ball (b:ℂ) ρ) ∧
  (∀ z ∈ ball (x:ℂ) R, f (conj z) = conj (f z)) ∧
  ∀ α ∈ ball (b:ℂ) ρ, g α ∈ ball (x:ℂ) R ∧ f (g α) = (n:ℂ)*α ∧
    ∀ z ∈ ball (x:ℂ) R, f z = (n:ℂ)*α → z = g α
theorem branch_real {g : ℂ → ℂ} {n x b R ρ t : ℝ}
    (h : Branch f g n x b R ρ) (ht : (t:ℂ) ∈ ball (b:ℂ) ρ) :
    (g t).im = 0 := by
  obtain ⟨mem,eq,uniq⟩ := h.2.2 _ ht
  apply Complex.conj_eq_iff_im.mp
  apply uniq _ (real_disk mem).1
  rw [h.2.1 _ mem, eq, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
theorem overlap {g h : ℂ → ℂ} {n x y b d R S ρ σ : ℝ}
    (g₁ : Branch f g n x b R ρ) (g₂ : Branch f h n y d S σ)
    (real_unique : InjOn f {z | z.im = 0}) :
    EqOn g h (ball (b:ℂ) ρ ∩ ball (d:ℂ) σ) := by
  intro w hw
  let t := (w.re:ℂ)
  have h₁ : t ∈ ball (b:ℂ) ρ := (real_disk hw.1).2
  have h₂ : t ∈ ball (d:ℂ) σ := (real_disk hw.2).2
  have hg := g₁.2.2 t h₁
  have hh := g₂.2.2 t h₂
  have e : g t = h t := real_unique (branch_real g₁ h₁) (branch_real g₂ h₂)
    (hg.2.1.trans hh.2.1.symm)
  have hgt : g t ∈ ball (y:ℂ) S := e.symm ▸ hh.1
  have near : ∀ᶠ α in 𝓝 t, g α ∈ ball (y:ℂ) S :=
    (g₁.1 t h₁).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hgt)
  have local_eq : g =ᶠ[𝓝 t] h := by
    filter_upwards [near, isOpen_ball.mem_nhds h₁, isOpen_ball.mem_nhds h₂] with α ha hb hd
    exact (g₂.2.2 α hd).2.2 (g α) ha (g₁.2.2 α hb).2.1
  exact (g₁.1.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (g₂.1.mono inter_subset_right) ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    ⟨h₁,h₂⟩ local_eq hw
theorem glue {ι : Type*} (D : ι → Set ℂ) (g : ι → ℂ → ℂ)
    (hopen : ∀ i, IsOpen (D i)) (han : ∀ i, AnalyticOnNhd ℂ (g i) (D i))
    (compat : ∀ i j, EqOn (g i) (g j) (D i ∩ D j)) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (⋃ i, D i) ∧ ∀ i, EqOn G (g i) (D i) := by
  have pick (w : ℂ) : ∃ v : ℂ, ∀ i, w ∈ D i → v = g i w := by
    by_cases hw : w ∈ ⋃ i, D i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hw
      exact ⟨g i w, fun j hj => compat i j ⟨hi,hj⟩⟩
    · exact ⟨0, fun i hi => (hw (mem_iUnion.mpr ⟨i,hi⟩)).elim⟩
  choose G hG using pick
  have eq (i : ι) : EqOn G (g i) (D i) := fun w hw => hG w i hw
  refine ⟨G,?_,eq⟩
  intro w hw
  obtain ⟨i,hi⟩ := mem_iUnion.mp hw
  exact ((han i).congr (hopen i) (eq i).symm) w hi
theorem slope_real {n A δ c C : ℝ}
    (hn : 0 < n) (hA : 1 ≤ A) (hδ : 0 < δ) (hc : 0 < c) (hC : 0 ≤ C)
    (small : 2*C*δ ≤ c) (hf : DifferentiableOn ℂ f (ball z₀ (δ/A)))
    (slope : c*n*A ≤ (deriv f z₀).re)
    (upper : ∀ z ∈ ball z₀ (δ/A), ‖deriv (deriv f) z‖ ≤ C*n*A)
    (z : ℂ) (hz : z ∈ ball z₀ (δ/A)) :
    c*n*A/2 ≤ (deriv f z).re ∧ ‖deriv f z‖ ≤ ‖deriv f z₀‖ + c*n*A/2 := by
  have Ap : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have d := hf.deriv isOpen_ball
  have m := (convex_ball z₀ (δ/A)).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (d t ht).differentiableAt (isOpen_ball.mem_nhds ht)) upper
    (mem_ball_self (div_pos hδ Ap)) hz
  rw [mem_ball, dist_eq_norm] at hz
  have osc : ‖deriv f z - deriv f z₀‖ ≤ c*n*A/2 := by
    calc
      _ ≤ C*n*A * ‖z-z₀‖ := m
      _ ≤ C*n*A*(δ/A) := mul_le_mul_of_nonneg_left hz.le (by positivity)
      _ = (2*C*δ)*n/2 := by field_simp
      _ ≤ c*n/2 := by gcongr
      _ ≤ _ := div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hA)
        (by norm_num)
  have e : |(deriv f z).re - (deriv f z₀).re| ≤ c*n*A/2 :=
    (Complex.abs_re_le_norm (deriv f z - deriv f z₀)).trans osc
  exact ⟨by linarith [(abs_le.mp e).1], by linarith [norm_sub_norm_le (deriv f z) (deriv f z₀)]⟩
def tube {ι : Type*} (b : ι → ℝ) (ε : ℝ) : Set ℂ := ⋃ i, ball (b i:ℂ) ε
theorem tube_open {ι : Type*} (b : ι → ℝ) (ε : ℝ) : IsOpen (tube b ε) :=
  isOpen_iUnion fun _ => isOpen_ball
theorem saddle_tube {ι : Type*} (ψ : ℂ → ℂ) (b x A : ι → ℝ) {n δ c C : ℝ}
    (hn : 0 < n) (hA : ∀ i, 1 ≤ A i) (hδ : 0 < δ) (hc : 0 < c) (hC : 0 ≤ C)
    (small : 2*C*δ ≤ c)
    (center : ∀ i, deriv ψ (x i) = (n:ℂ)*(b i:ℂ))
    (hol : ∀ i, DifferentiableOn ℂ ψ (ball (x i:ℂ) (δ/A i)))
    (slope : ∀ i, c*n*A i ≤ (deriv (deriv ψ) (x i)).re)
    (upper : ∀ i, ∀ z ∈ ball (x i:ℂ) (δ/A i),
      ‖deriv (deriv (deriv ψ)) z‖ ≤ C*n*A i)
    (symm : ∀ i, ∀ z ∈ ball (x i:ℂ) (δ/A i), deriv ψ (conj z) = conj (deriv ψ z))
    (real_unique : InjOn (deriv ψ) {z | z.im = 0}) :
    ∃ Z : ℂ → ℂ, AnalyticOnNhd ℂ Z (tube b (δ*c/2)) ∧
      ∀ i, Z (b i) = (x i:ℂ) ∧ ∀ α ∈ ball (b i:ℂ) (δ*c/2),
        Z α ∈ ball (x i:ℂ) (δ/A i) ∧ deriv ψ (Z α) = (n:ℂ)*α ∧
        (∀ z ∈ ball (x i:ℂ) (δ/A i), deriv ψ z = (n:ℂ)*α → z = Z α) ∧
        ‖Z α - (x i:ℂ)‖ ≤ 2*‖α-(b i:ℂ)‖ / (c*A i) ∧
        |(Z α).im| ≤ 2*‖α-(b i:ℂ)‖ / (c*A i) ∧
        HasDerivAt Z ((n:ℂ) / deriv (deriv ψ) (Z α)) α ∧
        c*n*A i/2 ≤ (deriv (deriv ψ) (Z α)).re ∧
        ‖deriv (deriv ψ) (Z α)‖ ≤ ‖deriv (deriv ψ) (x i)‖ + c*n*A i/2 := by
  have loc (i : ι) := scaled_inverse hn (hA i) hδ hc hC small (center i)
    ((hol i).deriv isOpen_ball)
    ((slope i).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))) (upper i)
  choose g hg using loc
  have br (i : ι) : Branch (deriv ψ) (g i) n (x i) (b i) (δ/A i) (δ*c/2) := by
    refine ⟨(hg i).1,symm i,?_⟩
    intro α hα
    obtain ⟨mem,eq,uniq,_⟩ := (hg i).2.2 α hα
    exact ⟨mem,eq,uniq⟩
  obtain ⟨Z,an,eq⟩ := glue (fun i => ball (b i:ℂ) (δ*c/2)) g (fun _ => isOpen_ball)
    (fun i => (hg i).1) (fun i j => overlap (br i) (br j) real_unique)
  refine ⟨Z,an,?_⟩
  intro i
  have base : (b i:ℂ) ∈ ball (b i:ℂ) (δ*c/2) := mem_ball_self (by positivity)
  refine ⟨(eq i base).trans (hg i).2.1, ?_⟩
  intro α hα
  obtain ⟨mem,sol,uniq,bound,d⟩ := (hg i).2.2 α hα
  rw [eq i hα]
  refine ⟨mem,sol,uniq,bound,?_,?_,?_⟩
  · have e := (Complex.abs_im_le_norm (g i α - (x i:ℂ))).trans bound
    simpa using e
  · apply d.congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hα] with w hw
    exact eq i hw
  · exact slope_real hn (hA i) hδ hc hC small ((hol i).deriv isOpen_ball) (slope i)
      (upper i) _ mem
end
end Coupon.QuantInverse
namespace Coupon.ArcBound
open Real
theorem odd_bound (z : ℂ) :
    ‖Complex.exp z - Complex.exp (-z)‖ ≤ exp ‖z‖ - exp (-‖z‖) := by
  rw [Complex.exp_eq_exp_ℂ, Real.exp_eq_exp_ℝ]
  apply ((NormedSpace.expSeries_div_hasSum_exp z).sub
    (NormedSpace.expSeries_div_hasSum_exp (-z))).norm_le_of_bounded
      ((NormedSpace.expSeries_div_hasSum_exp ‖z‖).sub
        (NormedSpace.expSeries_div_hasSum_exp (-‖z‖)))
  intro n
  rcases Nat.even_or_odd n with h|h
  · simp [h.neg_pow]
  · rw [h.neg_pow, h.neg_pow, neg_div,neg_div,sub_neg_eq_add,sub_neg_eq_add]
    simpa only [norm_div,norm_pow,Complex.norm_natCast] using
      (norm_add_le (z^n/(n.factorial:ℂ)) (z^n/(n.factorial:ℂ)))
theorem uniform_cap (z : ℂ) :
    ‖Complex.exp z-1‖ ≤ (exp ‖z‖-1)*exp ((z.re-‖z‖)/2) := by
  have e : Complex.exp z-1 = Complex.exp (z/2) * (Complex.exp (z/2) - Complex.exp (-(z/2))) := by
    rw [mul_sub,← Complex.exp_add,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,
      show z/2+z/2=z by ring]
  rw [e,norm_mul,Complex.norm_exp]
  apply (mul_le_mul_of_nonneg_left (odd_bound (z/2)) (exp_pos _).le).trans
  rw [norm_div,show ‖(2:ℂ)‖ = 2 by norm_num,show (z/2).re=z.re/2 by simp,
    mul_sub,sub_mul,one_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  apply le_of_eq
  congr 2 <;> ring
theorem cosine_drop (θ : ℝ) (hθ : |θ| ≤ π) :
    (cos θ-1)/2 ≤ -(θ^2/π^2) := by
  have h := Real.mul_le_sin (show 0 ≤ |θ|/2 by positivity) (by linarith)
  have q := pow_le_pow_left₀ (by positivity) h 2
  have he := Real.cos_two_mul' (|θ|/2)
  rw [show 2*(|θ|/2)=|θ| by ring,Real.cos_abs] at he
  rw [show (2/π*(|θ|/2))^2 = θ^2/π^2 by
    rw [show 2/π*(|θ|/2) = |θ|/π by ring,div_pow,sq_abs]] at q
  linarith [Real.sin_sq_add_cos_sq (|θ|/2)]
noncomputable def ray (R θ : ℝ) : ℂ := R * Complex.exp (θ * Complex.I)
theorem drop (R θ : ℝ) (hR : 0 ≤ R) (hθ : |θ| ≤ π) :
    ‖Complex.exp (ray R θ)-1‖ ≤ (exp R-1) * exp (-R*θ^2/π^2) := by
  have h := uniform_cap (ray R θ)
  have nm : ‖ray R θ‖ = R := by simp [ray,abs_of_nonneg hR]
  have re : (ray R θ).re = R*cos θ := by simp [ray, Complex.exp_ofReal_mul_I_re]
  rw [nm,re] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hR))
  apply exp_le_exp.mpr
  convert mul_le_mul_of_nonneg_left (cosine_drop θ hθ) hR using 1 <;> ring
theorem positive_sum (R θ : ℝ) (hR : 0 ≤ R) (hθ : |θ| ≤ π)
    (m : ℕ) (s : Finset ℕ) (p : ℕ → ℝ) (hp : ∀ j ∈ s, 0 ≤ p j)
    (hm : ∀ j ∈ s, m ≤ j) :
    ‖∑ j ∈ s, (p j:ℂ) * (Complex.exp (ray R θ)-1)^j‖ ≤
      (∑ j ∈ s, p j * (exp R-1)^j) * exp (-(m:ℝ)*R*θ^2/π^2) := by
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  have hp' := hp j hj
  have h : 0 ≤ exp R-1 := sub_nonneg.mpr (one_le_exp_iff.mpr hR)
  rw [norm_mul,norm_pow, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp']
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (drop R θ hR hθ) j) hp').trans
  rw [mul_pow,← Real.exp_natCast_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [show (j:ℝ)*(-R*θ^2/π^2) = -(j:ℝ)*R*θ^2/π^2 by ring]
  have hj' : (m:ℝ) ≤ j := by exact_mod_cast hm j hj
  gcongr
theorem shifted (R A θ φ : ℝ) (hA : 0 ≤ A) (hR : A ≤ R)
    (hθ : |θ|/2 ≤ |φ|) (hφ : |φ| ≤ π)
    (m : ℕ) (s : Finset ℕ) (p : ℕ → ℝ) (hp : ∀ j ∈ s, 0 ≤ p j)
    (hm : ∀ j ∈ s, m ≤ j) :
    ‖∑ j ∈ s, (p j:ℂ) * (Complex.exp (ray R φ)-1)^j‖ ≤
      (∑ j ∈ s, p j * (exp R-1)^j) * exp (-(m:ℝ)*A*θ^2/(4*π^2)) := by
  have hr := hA.trans hR
  have hy := sub_nonneg.mpr (one_le_exp_iff.mpr hr)
  apply (positive_sum R φ hr hφ m s p hp hm).trans
  have hsum : 0 ≤ ∑ j ∈ s, p j*(exp R-1)^j :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hp j hj) (pow_nonneg hy j)
  apply mul_le_mul_of_nonneg_left _ hsum
  rw [Real.exp_le_exp]
  have sq := pow_le_pow_left₀ (by positivity) hθ 2
  rw [div_pow,sq_abs,sq_abs] at sq
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul hR sq (by positivity) hr) (Nat.cast_nonneg (α := ℝ) m)
  field_simp
  linarith
theorem absorption {n A δ β k ε a θ : ℝ} (hn : 0 ≤ n) (hA : 0 < A)
    (hd : 0 < δ) (hb : 0 < β) (ht : δ ≤ A*|θ|)
    (he : ε ≤ β*δ/4) (hk : k*ε^2 ≤ β*δ^2/4) (ha : |a| ≤ ε) :
    -n*β*A*θ^2 + n*a*θ + n*k*ε^2/A ≤ -n*β*A*θ^2/2 := by
  have u := (abs_le.mp (show |a*θ| ≤ β*δ/4*|θ| by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ha.trans he) (abs_nonneg θ))).2
  have v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hb.le) (abs_nonneg θ)
  have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le ht 2) hb.le
  rw [mul_pow,sq_abs] at w
  have hh : a*θ ≤ β*A*θ^2/4 := by
    rw [mul_assoc β, mul_assoc β,mul_assoc A,← sq, sq_abs] at v
    linarith
  have h2 : k*ε^2/A ≤ β*A*θ^2/4 := by
    rw [div_le_iff₀ hA]
    linarith
  rw [show n*k*ε^2/A = n*(k*ε^2/A) by ring]
  linarith [mul_le_mul_of_nonneg_left hh hn,mul_le_mul_of_nonneg_left h2 hn]
theorem phase (m : ℕ) (α : ℂ) (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (2*(m:ℂ)) * α * θ)‖ =
      exp (2*(m:ℝ)*α.im*θ) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im]
theorem combine {Z D : ℂ} {P Q u v : ℝ} (hP : 0 ≤ P) (hQ : 0 < Q)
    (hD : D ≠ 0) (hZ : ‖Z‖ ≤ P * exp u) (hd : Q ≤ ‖D‖ * exp v) :
    ‖Z / D‖ ≤ P / Q * exp (u+v) := by
  rw [norm_div,exp_add]
  apply (div_le_div_of_nonneg_right hZ (norm_nonneg _)).trans
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (norm_pos_iff.mpr hD) hQ).mpr
  convert mul_le_mul_of_nonneg_left hd (show 0 ≤ P * exp u by positivity) using 1
  ring
theorem outer_arc {R A θ φ b δ k ε Q : ℝ} {D α : ℂ}
    (hA : 0 < A) (hb : 0 < b) (hR : b*A ≤ R)
    (hθ : |θ|/2 ≤ |φ|) (hφ : |φ| ≤ π)
    (m : ℕ) (s : Finset ℕ) (p : ℕ → ℝ) (hp : ∀ j ∈ s, 0 ≤ p j)
    (hm : ∀ j ∈ s, m ≤ j) (hQ : 0 < Q) (hD : D ≠ 0)
    (hr : Q ≤ ‖D‖ * exp (2*(m:ℝ)*k*ε^2/A))
    (hd : 0 < δ) (ht : δ ≤ A*|θ|) (ha : |α.im| ≤ ε)
    (he : ε ≤ b/(8*π^2)*δ/4) (hk : k*ε^2 ≤ b/(8*π^2)*δ^2/4) :
    ‖(∑ j ∈ s, (p j:ℂ) * (Complex.exp (ray R φ)-1)^j) / D *
      Complex.exp (-Complex.I * (2*(m:ℂ)) * α * θ)‖ ≤
      (∑ j ∈ s, p j * (exp R-1)^j) / Q *
        exp (-(2*(m:ℝ))*(b/(8*π^2))*A*θ^2/2) := by
  have hr0 := (mul_pos hb hA).le.trans hR
  have hy := sub_nonneg.mpr (one_le_exp_iff.mpr hr0)
  have hsum : 0 ≤ ∑ j ∈ s, p j*(exp R-1)^j :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hp j hj) (pow_nonneg hy j)
  have h := combine hsum hQ hD (shifted R _ θ φ (mul_pos hb hA).le hR hθ hφ m s p hp hm) hr
  rw [norm_mul,phase]
  apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hsum hQ.le)
  apply Real.exp_le_exp.mpr
  convert absorption (by positivity : (0:ℝ) ≤ 2*m) hA hd
    (by positivity : 0 < b/(8*π^2)) ht he hk ha using 1
  ring
end Coupon.ArcBound
namespace Coupon.RelativeError
open Real
noncomputable section
theorem cube (x : ℝ) (hx : 0 ≤ x) : x^3 * Real.exp (-x) ≤ 27 := by
  have q : x/3 ≤ Real.exp (x/3) := by linarith [Real.add_one_le_exp (x/3)]
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ x/3) q 3
  rw [← Real.exp_natCast_mul, show (↑(3:ℕ):ℝ)*(x/3) = x by push_cast; ring] at h
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith
theorem log_bound {n C H : ℝ} (hn : 1 ≤ n) (hC : 0 ≤ C)
    (hH : H ≤ 1+C*Real.log n) :
    H ≤ (1+2*C)*Real.sqrt n := by
  have p : 0 < n := by linarith
  have q : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hn
  have t := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 p)
  rw [Real.log_sqrt p.le] at t
  linarith [mul_le_mul_of_nonneg_left t hC]
theorem tail {n H k L : ℝ} (hn : 0 < n) (hH : 0 < H)
    (hk : 0 < k) (h : H ≤ L*Real.sqrt n) :
    Real.exp (-(k*n/H)) ≤ (27*L^4/k^3)/(n*H) := by
  have h₄ : H^4 ≤ L^4*n^2 := by
    have t := pow_le_pow_left₀ hH.le h 4
    rw [mul_pow, show Real.sqrt n^4 = n^2 by
      rw [show (4:ℕ)=2*2 by rfl, pow_mul,Real.sq_sqrt hn.le]] at t
    exact t
  have b := cube (k*n/H) (by positivity)
  apply le_trans _ (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (show 27*(H^4/n^2) ≤ 27*L^4 from
       mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr h₄) (by norm_num))
       (by positivity : 0 ≤ k^3)) (by positivity : 0 ≤ n*H))
  rw [← mul_le_mul_iff_right₀ (show 0 < (k*n/H)^3 by positivity)]
  apply b.trans_eq
  field_simp
def budget (C b : ℝ) := 27*(1+2*C)^4/b^3
theorem exponential {n H b d C : ℝ} (hn : 1 ≤ n) (hH : 0 < H)
    (hC : 0 ≤ C) (h : H ≤ 1+C*Real.log n) (hb : 0 < b) (hd : 0 < d) :
    Real.exp (-(b*(n*H))*(d/H)^2/2) ≤ budget C (b*d^2/2) / (n*H) := by
  have e : -(b*(n*H))*(d/H)^2/2 = -(b*d^2/2*n/H) := by field_simp
  rw [e]
  exact tail (by linarith) hH (by positivity) (log_bound hn hC h)
def total (C b d v M : ℝ) :=
  budget C (b*d^2/2) + (16*M/v^2/(2*π) + 1/(π*d*v)*budget C (v*d^2/2))
theorem absolute {n H b d C v : ℝ} (hn : 1 ≤ n) (hH : 0 < H)
    (hC : 0 ≤ C) (h : H ≤ 1+C*Real.log n) (hb : 0 < b)
    (hd : 0 < d) (hl : 0 < v) (M : ℝ) :
    let R := n*H
    let D := d/H
    Real.exp (-(b*R)*D^2/2) + ((16*M/(v^2*R))/(2*π) +
      1 / (π*D*v*R) * Real.exp (-(v*R)*D^2/2)) ≤ total C b d v M / R := by
  intro R D
  have np : 0 < n := by linarith
  have h₁ : 1/(π*D*v*R) ≤ 1/(π*d*v) := by
    apply one_div_le_one_div_of_le (by positivity)
    have e : π*D*v*R = π*d*v*n := by unfold D R; field_simp
    rw [e]
    exact le_mul_of_one_le_right (by positivity) hn
  have h₂ := mul_le_mul h₁ (exponential hn hH hC h hl hd)
    (Real.exp_pos _).le (by positivity)
  apply (add_le_add (exponential hn hH hC h hb hd) (add_le_add le_rfl h₂)).trans_eq
  unfold R total
  ring
theorem relative {I G : ℂ} {V K R : ℝ} (hR : 0 < R)
    (hK : 0 ≤ K) (hV : 0 < V)
    (hg : G ≠ 0) (hb : ‖G^2‖ ≤ V*R) (he : ‖I - 1/G‖ ≤ K/R) :
    ‖I*G-1‖ ≤ K*√V/√R := by
  have h : ‖G‖ ≤ √V*√R := by
    rw [← Real.sqrt_mul hV.le]
    rw [norm_pow] at hb
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hb
  rw [show I*G-1 = (I-1/G)*G by field_simp, norm_mul]
  apply (mul_le_mul he h (norm_nonneg _) (by positivity)).trans_eq
  field_simp
  rw [Real.sq_sqrt hR.le]
theorem width {c d b k : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hb : 0 < b) (hk : 0 < k) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ c*d/4 ∧ ε ≤ b*d/4 ∧ k*ε^2 ≤ b*d^2/4 ∧ ε ≤ 1/2 := by
  let ε := min (min (c*d/4) (b*d/4)) (min (b*d^2/4/k) (1/2))
  have p : 0 < ε := by unfold ε; positivity
  have q : ε ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,p,(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),?_,q⟩
  rw [← le_div_iff₀' hk]
  exact (show ε^2 ≤ ε from by nlinarith).trans
    ((min_le_right _ _).trans (min_le_left _ _))
theorem strict {I G : ℂ} {K V n H : ℝ} (hn : 1 ≤ n) (hH : 1 ≤ H)
    (hV : 0 < V) (hg : G ≠ 0) (hb : ‖G^2‖ ≤ V*(n*H))
    (he : ‖I - 1/G‖ ≤ K/(n*H)) (hlarge : (|K| * √V)^2 < n) :
    ‖I*G-1‖ ≤ |K| * √V/√(n*H) ∧ |K| * √V/√(n*H) < 1 := by
  have np : 0 < n := by linarith
  have hp : 0 < H := by linarith
  refine ⟨relative (by positivity) (abs_nonneg K) hV hg hb
    (he.trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))),?_⟩
  rw [div_lt_one (by positivity)]
  exact (Real.lt_sqrt (by positivity)).mpr
    (hlarge.trans_le (le_mul_of_one_le_right np.le hH))
theorem contour {I G : ℂ} {n H b d C v M V : ℝ} (hn : 1 ≤ n) (hH : 1 ≤ H)
    (hC : 0 ≤ C) (h : H ≤ 1+C*Real.log n) (hb : 0 < b)
    (hd : 0 < d) (hl : 0 < v) (hV : 0 < V)
    (hg : G ≠ 0) (hG : ‖G^2‖ ≤ V*(n*H))
    (he : ‖I - 1/G‖ ≤ Real.exp (-(b*(n*H))*(d/H)^2/2) +
      ((16*M/(v^2*(n*H)))/(2*π) + 1 / (π*(d/H)*v*(n*H)) *
        Real.exp (-(v*(n*H))*(d/H)^2/2)))
    (hlarge : (|total C b d v M| * √V)^2 < n) :
    ‖I*G-1‖ ≤ |total C b d v M| * √V/√(n*H) ∧
      |total C b d v M| * √V/√(n*H) < 1 :=
  strict hn hH hV hg hG (he.trans (absolute hn (by linarith) hC h hb hd hl M)) hlarge
end
end Coupon.RelativeError
namespace Coupon.LogSwitch
open Real Finset
noncomputable section
def F (u v : ℝ) (G : List ℕ) : ℝ :=
  (G.map fun l => u^l + v^l).prod
def A (j : ℕ) : List ℕ := [2*j, 2*j, 2*(2*(j+1))]
def B (j : ℕ) : List ℕ := [2*(2*j), 2*(j+1), 2*(j+1)]
def f (w : ℝ) : ℝ := 2 * log (1+w) - log (1+w^2)
theorem log_remainder {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ w - log (1+w) ∧ w - log (1+w) ≤ w^2/2 := by
  have p : 0 < 2+w := by linarith
  have pos : 0 < 1+w := by linarith
  have low : 0 ≤ w/(2+w) := div_nonneg hw p.le
  have high : w/(2+w) < 1 := (div_lt_one p).mpr (by linarith)
  have e : (1+w/(2+w))/(1-w/(2+w)) = 1+w := by
    rw [div_eq_iff (by linarith : 1-w/(2+w) ≠ 0)]
    field_simp
    ring
  have s := Real.sum_range_le_log_div low high 1
  rw [e] at s
  simp at s
  have t : w - w^2/2 ≤ 2 * (w/(2+w)) := by
    rw [← mul_div_assoc, le_div_iff₀ p]
    nlinarith [show 0 ≤ w^3 by positivity]
  constructor
  · linarith [Real.log_le_sub_one_of_pos pos]
  · linarith
theorem f_error {w : ℝ} (hw : 0 ≤ w) :
    |f w - 2*w| ≤ 2*w^2 := by
  obtain ⟨e₁,e₂⟩ := log_remainder hw
  have t := (log_remainder (sq_nonneg w)).1
  have q := Real.log_nonneg (show 1 ≤ 1+w^2 by linarith [sq_nonneg w])
  unfold f
  rw [abs_le]
  constructor <;> linarith [sq_nonneg w]
theorem adjacent_error {x : ℝ} (hx : 0 < x) (hx' : x < 1) (j : ℕ) :
    |f (x^j) - f (x^(j+1)) - 2*(1-x)*x^j| ≤ 4*x^(2*j) := by
  have e (k : ℕ) : |f (x^k) - 2*x^k| ≤ 2*x^(2*k) := by
    rw [Nat.mul_comm 2 k, pow_mul]
    exact f_error (pow_nonneg hx.le k)
  have a := abs_le.mp (e j)
  have b := abs_le.mp (e (j+1))
  have c : x^(2*(j+1)) ≤ x^(2*j) := pow_le_pow_of_le_one hx.le hx'.le (by omega)
  rw [abs_le]
  rw [pow_succ x j] at b ⊢
  constructor <;> linarith
variable {u v x : ℝ}
theorem even_factor (hu : 0 < u) (hx : x = (v/u)^2) (i : ℕ) :
    u^(2*i) + v^(2*i) = u^(2*i) * (1+x^i) := by
  rw [hx, ← pow_mul, div_pow]
  field_simp
theorem even_pos (hu : 0 < u) (v : ℝ) (i : ℕ) :
    0 < u^(2*i) + v^(2*i) := by
  rw [even_factor hu (rfl : (v/u)^2 = _)]
  positivity
theorem even_log (hu : 0 < u) (hx : x = (v/u)^2) (i : ℕ) :
    log (u^(2*i) + v^(2*i)) = (2:ℝ)*i*log u + log (1+x^i) := by
  have x0 : 0 ≤ x := hx.symm ▸ sq_nonneg (v/u)
  rw [even_factor hu hx, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  rfl
theorem pos_A (hu : 0 < u) (v : ℝ) (j : ℕ) : 0 < F u v (A j) := by
  simp only [F, A, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact mul_pos (even_pos hu v _) (mul_pos (even_pos hu v _) (even_pos hu v _))
theorem pos_B (hu : 0 < u) (v : ℝ) (j : ℕ) : 0 < F u v (B j) := by
  simp only [F, B, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact mul_pos (even_pos hu v _) (mul_pos (even_pos hu v _) (even_pos hu v _))
theorem triple_log (hu : 0 < u) (hx : x = (v/u)^2) (a b c : ℕ) :
    log (F u v [2*a,2*b,2*c]) =
      2*((a:ℝ)+b+c)*log u + log (1+x^a) + log (1+x^b) + log (1+x^c) := by
  simp only [F, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Real.log_mul (even_pos hu v a).ne' (mul_pos (even_pos hu v b) (even_pos hu v c)).ne',
      Real.log_mul (even_pos hu v b).ne' (even_pos hu v c).ne',
      even_log hu hx a, even_log hu hx b, even_log hu hx c]
  ring
theorem slot_identity (hu : 0 < u) (hx : x = (v/u)^2) (j : ℕ) :
    log (F u v (A j) / F u v (B j)) = f (x^j) - f (x^(j+1)) := by
  rw [Real.log_div (pos_A hu v j).ne' (pos_B hu v j).ne']
  unfold A B f
  rw [triple_log hu hx, triple_log hu hx, Nat.mul_comm 2 (j+1), Nat.mul_comm 2 j,
    pow_mul x (j+1) 2, pow_mul x j 2]
  push_cast
  ring
theorem slot_error (hu : 0 < u) (hx : x = (v/u)^2) (hp : 0 < x) (hl : x < 1) (j : ℕ) :
    |log (F u v (A j) / F u v (B j)) - 2*(1-x)*x^j| ≤ 4*x^(2*j) := by
  rw [slot_identity hu hx]
  exact adjacent_error hp hl j
def Legal (h : ℕ) (G : List ℕ) : Prop := ∀ j ∈ G, 2*h ≤ j ∧ j % 2 = 0
theorem legal_append {G H : List ℕ} {h : ℕ} (p : Legal h G) (q : Legal h H) :
    Legal h (G ++ H) := by
  intro j hj
  rcases List.mem_append.mp hj with hj | hj
  · exact p j hj
  · exact q j hj
def copies (G : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => copies G n ++ G
theorem legal_copies {G : List ℕ} {h : ℕ} (p : Legal h G) (n : ℕ) :
    Legal h (copies G n) := by
  induction n with
  | zero => simp [copies, Legal]
  | succ n ih => exact legal_append ih p
theorem sizes_copies (G : List ℕ) (n : ℕ) :
    (copies G n).sum = G.sum * n ∧ (copies G n).length = G.length * n := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, ih.1, ih.2, Nat.mul_succ]
theorem F_append (u v : ℝ) (G H : List ℕ) :
    F u v (G ++ H) = F u v G * F u v H := by
  simp [F]
theorem F_copies (u v : ℝ) (G : List ℕ) (n : ℕ) :
    F u v (copies G n) = (F u v G)^n := by
  induction n with
  | zero => simp [copies, F]
  | succ n ih => rw [copies, F_append, ih, pow_succ]
variable {σ : Type} [Fintype σ] [Nonempty σ] (a : σ → ℕ → ℤ)
def low (i : ℕ) : ℤ :=
  (univ.image fun s => a s i).min' (univ_nonempty.image _)
def high (i : ℕ) : ℤ :=
  (univ.image fun s => a s i).max' (univ_nonempty.image _)
theorem between (s : σ) (i : ℕ) : low a i ≤ a s i ∧ a s i ≤ high a i := by
  have m : a s i ∈ (univ.image fun t => a t i) := mem_image.mpr ⟨s, mem_univ s, rfl⟩
  exact ⟨min'_le _ _ m, le_max' _ _ m⟩
def width (i : ℕ) := (high a i - low a i).toNat
def nA (s : σ) (i : ℕ) := (a s i - low a i).toNat
def nB (s : σ) (i : ℕ) := (high a i - a s i).toNat
theorem counts (s : σ) (i : ℕ) : nA a s i + nB a s i = width a i := by
  have := between a s i
  unfold nA nB width
  omega
theorem cast_count {p q : ℤ} (h : q ≤ p) :
    ((p-q).toNat : ℝ) = (p : ℝ) - q := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_sub]
def slots (K : ℕ) (s : σ) (i : ℕ) : List ℕ :=
  copies (A (K+i)) (nA a s i) ++ copies (B (K+i)) (nB a s i)
theorem slots_legal {K h : ℕ} (hk : h ≤ K) (s : σ) (i : ℕ) :
    Legal h (slots a K s i) := by
  apply legal_append <;> apply legal_copies
  · simp [Legal, A]
    omega
  · simp [Legal, B]
    omega
theorem slots_sizes (K : ℕ) (s : σ) (i : ℕ) :
    (slots a K s i).sum = (8*(K+i)+4) * width a i ∧
    (slots a K s i).length = 3 * width a i := by
  have eA : (A (K+i)).sum = 8*(K+i)+4 := by simp [A]; omega
  have eB : (B (K+i)).sum = 8*(K+i)+4 := by simp [B]; omega
  unfold slots
  rw [List.sum_append, List.length_append, (sizes_copies _ _).1, (sizes_copies _ _).1,
    (sizes_copies _ _).2, (sizes_copies _ _).2, eA, eB, ← counts a s i, Nat.mul_add (8*(K+i)+4),
    Nat.mul_add 3]
  exact ⟨rfl,rfl⟩
theorem slots_F (K : ℕ) (s : σ) (i : ℕ) :
    F u v (slots a K s i) =
      (F u v (A (K+i)))^(nA a s i) * (F u v (B (K+i)))^(nB a s i) := by
  rw [slots, F_append, F_copies, F_copies]
theorem slots_pos (hu : 0 < u) (v : ℝ) (K : ℕ) (s : σ) (i : ℕ) :
    0 < F u v (slots a K s i) := by
  rw [slots_F]
  exact mul_pos (pow_pos (pos_A hu v _) _) (pow_pos (pos_B hu v _) _)
theorem slots_log (hu : 0 < u) (v : ℝ) (K : ℕ) (s : σ) (i : ℕ) :
    log (F u v (slots a K s i)) =
      ((a s i : ℝ) - low a i) * log (F u v (A (K+i))) +
      ((high a i : ℝ) - a s i) * log (F u v (B (K+i))) := by
  rw [slots_F, Real.log_mul (pow_pos (pos_A hu v _) _).ne' (pow_pos (pos_B hu v _) _).ne',
    Real.log_pow, Real.log_pow, nA, nB, cast_count (between a s i).1, cast_count (between a s i).2]
theorem slots_diff (hu : 0 < u) (v : ℝ) (K : ℕ) (s l : σ) (i : ℕ) :
    log (F u v (slots a K s i)) - log (F u v (slots a K l i)) =
      ((a s i : ℝ) - a l i) * log (F u v (A (K+i)) / F u v (B (K+i))) := by
  rw [slots_log a hu, slots_log a hu, Real.log_div (pos_A hu v _).ne' (pos_B hu v _).ne']
  ring
def graph (K : ℕ) (s : σ) : ℕ → List ℕ
  | 0 => []
  | m+1 => graph K s m ++ slots a K s m
theorem graph_legal {K h : ℕ} (hk : h ≤ K) (s : σ) (m : ℕ) :
    Legal h (graph a K s m) := by
  induction m with
  | zero => simp [Legal, graph]
  | succ m ih => exact legal_append ih (slots_legal a hk s m)
theorem graph_sizes (K : ℕ) (s : σ) (m : ℕ) :
    (graph a K s m).sum = ∑ i ∈ range m, (8*(K+i)+4) * width a i ∧
    (graph a K s m).length = 3 * ∑ i ∈ range m, width a i := by
  induction m with
  | zero => simp [graph]
  | succ m ih =>
    rw [graph, List.sum_append, List.length_append, ih.1, ih.2, (slots_sizes a K s m).1,
      (slots_sizes a K s m).2, sum_range_succ, sum_range_succ, Nat.mul_add 3]
    exact ⟨rfl,rfl⟩
theorem graph_pos (hu : 0 < u) (v : ℝ) (K : ℕ) (s : σ) (m : ℕ) :
    0 < F u v (graph a K s m) := by
  induction m with
  | zero => simp [graph, F]
  | succ m ih =>
    rw [graph, F_append]
    exact mul_pos ih (slots_pos a hu v K s m)
theorem graph_log (hu : 0 < u) (v : ℝ) (K : ℕ) (s l : σ) (m : ℕ) :
    log (F u v (graph a K s m) / F u v (graph a K l m)) =
      ∑ i ∈ range m, ((a s i : ℝ) - a l i) * log (F u v (A (K+i)) / F u v (B (K+i))) := by
  rw [Real.log_div (graph_pos a hu v K s m).ne' (graph_pos a hu v K l m).ne']
  induction m with
  | zero => simp [graph]
  | succ m ih =>
    rw [graph, graph, F_append, F_append,
      Real.log_mul (graph_pos a hu v K s m).ne' (slots_pos a hu v K s m).ne',
      Real.log_mul (graph_pos a hu v K l m).ne' (slots_pos a hu v K l m).ne',
      sum_range_succ, ← ih, ← slots_diff a hu v K s l m]
    ring
def poly (s : σ) (m : ℕ) (x : ℝ) := ∑ i ∈ range m, (a s i : ℝ) * x^i
def distance (s l : σ) (m : ℕ) := ∑ i ∈ range m, |(a s i : ℝ) - a l i|
theorem graph_error (hu : 0 < u) (hx : x = (v/u)^2) (hp : 0 < x) (hl : x < 1)
    (K : ℕ) (s l : σ) (m : ℕ) :
    |log (F u v (graph a K s m) / F u v (graph a K l m)) -
      2*(1-x)*x^K*(poly a s m x - poly a l m x)| ≤ 4*x^(2*K) * distance a s l m := by
  unfold poly distance
  rw [graph_log a hu, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  have cmp : x^(2*(K+i)) ≤ x^(2*K) := pow_le_pow_of_le_one hp.le hl.le (by omega)
  have d := slot_error hu hx hp hl (K+i)
  rw [pow_add x K i] at d
  have e := mul_le_mul_of_nonneg_left
    (d.trans (mul_le_mul_of_nonneg_left cmp (by norm_num))) (abs_nonneg ((a s i : ℝ) - a l i))
  rw [← abs_mul, mul_comm |(a s i : ℝ) - a l i|] at e
  convert e using 2
  ring
def U (y : ℝ) := (y + √(y^2 + 4*y))/2
def V (y : ℝ) := (y - √(y^2 + 4*y))/2
def X (y : ℝ) := (V y / U y)^2
theorem root_bounds {y : ℝ} (hy : 0 < y) :
    0 < U y ∧ V y < 0 ∧ 0 < X y ∧ X y < 1 := by
  have h : y < √(y^2 + 4*y) := by
    have e := Real.sq_sqrt (show 0 ≤ y^2 + 4*y by positivity)
    nlinarith [Real.sqrt_nonneg (y^2 + 4*y)]
  have p : 0 < U y := by unfold U; linarith
  have q : V y < 0 := by unfold V; linarith
  have r : -U y < V y := by unfold U V; linarith
  have neg := div_neg_of_neg_of_pos q p
  have low : -1 < V y / U y := (lt_div_iff₀ p).mpr (by linarith)
  have high := sq_lt_sq' low (show V y / U y < 1 by linarith)
  rw [one_pow] at high
  exact ⟨p,q,sq_pos_of_ne_zero neg.ne,high⟩
theorem root_relations {y : ℝ} (hy : 0 < y) :
    U y + V y = y ∧ U y * V y = -y ∧ y = (1 - √(X y))^2 / √(X y) := by
  have e := Real.sq_sqrt (show 0 ≤ y^2 + 4*y by positivity)
  have sum : U y + V y = y := by unfold U V; ring
  have prod : U y * V y = -y := by unfold U V; nlinarith
  obtain ⟨p,q,_⟩ := root_bounds hy
  refine ⟨sum,prod,?_⟩
  rw [X, Real.sqrt_sq_eq_abs, abs_of_neg (div_neg_of_neg_of_pos q p)]
  have z : V y ≠ 0 := q.ne
  field_simp
  nlinarith [congrArg (fun t : ℝ => t^2) sum, congrArg (fun t : ℝ => t*y) prod]
theorem lemma5 (K h r : ℕ) (hk : h ≤ K) :
    ∃ G : σ → List ℕ, (∀ s, Legal h (G s) ∧
      (G s).sum = ∑ i ∈ range (r+1), (8*(K+i)+4) * width a i ∧
      (G s).length = 3 * ∑ i ∈ range (r+1), width a i) ∧
    ∀ y : ℝ, 0 < y → ∀ s l : σ,
      |log (F (U y) (V y) (G s) / F (U y) (V y) (G l)) -
        2*(1-X y)*X y^K*(poly a s (r+1) (X y) - poly a l (r+1) (X y))| ≤
          4*X y^(2*K) * distance a s l (r+1) := by
  refine ⟨fun s => graph a K s (r+1), fun s =>
    ⟨graph_legal a hk s _, graph_sizes a K s _⟩, ?_⟩
  intro y hy s l
  obtain ⟨p,_,hp,hl⟩ := root_bounds hy
  exact graph_error a p (show X y = (V y / U y)^2 from rfl) hp hl K s l _
def transfer (y : ℝ) : ℕ → Bool → Bool → ℝ
  | 0, b, c => if b = c then 1 else 0
  | n+1, b, c => y * transfer y n false c + (if b then 0 else 1) * transfer y n true c
def trace (y : ℝ) (n : ℕ) := transfer y n false false + transfer y n true true
theorem transfer_step (y : ℝ) (n : ℕ) (b c : Bool) :
    transfer y (n+2) b c = y * (transfer y (n+1) b c + transfer y n b c) := by
  cases b <;> simp [transfer]
  ring
theorem trace_step (y : ℝ) (n : ℕ) :
    trace y (n+2) = y * (trace y (n+1) + trace y n) := by
  unfold trace
  rw [transfer_step, transfer_step]
  ring
theorem trace_roots {y : ℝ} (hy : 0 < y) (n : ℕ) :
    trace y n = U y^n + V y^n := by
  obtain ⟨sum,prod,_⟩ := root_relations hy
  have e₁ : U y^2 = y*U y+y := by
    nlinarith [congrArg (fun t : ℝ => t * U y) sum]
  have e₂ : V y^2 = y*V y+y := by
    nlinarith [congrArg (fun t : ℝ => t * V y) sum]
  induction n using Nat.twoStepInduction with
  | zero => simp [trace, transfer]
  | one => simp [trace, transfer, sum]
  | more n ih₁ ih₂ =>
    rw [trace_step, ih₂, ih₁, pow_add (U y) n 2, pow_add (V y) n 2, e₁, e₂,
      pow_succ (U y) n, pow_succ (V y) n]
    ring
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)
theorem words_mem (n : ℕ) (w : List Bool) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]
theorem words_nodup (n : ℕ) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.Nodup, List.pairwise_map]
      exact ih.imp fun h he => h (List.cons.inj he).2
    · rw [List.Nodup, List.pairwise_map]
      exact ih.imp fun h he => h (List.cons.inj he).2
    · simp
def valid (b c : Bool) : List Bool → Bool
  | [] => !(b && c)
  | d::w => !(b && d) && valid d c w
def cyclic : List Bool → Bool
  | [] => true
  | b :: w => valid b b w
theorem valid_iff (l r : Bool) (w : List Bool) :
    valid l r w = true ↔
      ∀ i, i ≤ w.length → ¬ ((l::w)[i]? = some true ∧ (w ++ [r])[i]? = some true) := by
  induction w generalizing l with
  | nil => cases l <;> cases r <;> simp [valid]
  | cons b w ih =>
    rw [valid, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, hw⟩ i hi
      cases i with
      | zero => cases l <;> cases b <;> simp_all
      | succ i =>
        simp only [List.getElem?_cons_succ, List.cons_append]
        exact hw i (Nat.le_of_succ_le_succ hi)
    · intro h
      constructor
      · have h0 := h 0 (Nat.zero_le _)
        cases l <;> cases b <;> simp at h0 ⊢
      · intro i hi
        exact h (i+1) (Nat.succ_le_succ hi)
theorem next_bit (b : Bool) (w : List Bool) (i : Nat) (hi : i < (b::w).length) :
    (w ++ [b])[i]? = (b::w)[(i+1) % (b::w).length]? := by
  rw [List.length_cons] at hi ⊢
  by_cases h : i < w.length
  · rw [List.getElem?_append_left h, Nat.mod_eq_of_lt (Nat.succ_lt_succ h)]
    rfl
  · rw [show i = w.length by omega, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, Nat.mod_self]
    rfl
theorem cyclic_iff (w : List Bool) :
    cyclic w = true ↔
      ∀ i, i < w.length → ¬ (w[i]? = some true ∧ w[(i+1) % w.length]? = some true) := by
  cases w with
  | nil => simp [cyclic]
  | cons b w =>
    rw [cyclic, valid_iff]
    constructor
    · intro h i hi
      rw [← next_bit b w i hi]
      exact h i (Nat.le_of_lt_succ hi)
    · intro h i hi
      rw [next_bit b w i (Nat.lt_succ_of_le hi)]
      exact h i (Nat.lt_succ_of_le hi)
def weight (y : ℝ) (b c : Bool) (w : List Bool) : ℝ :=
  if valid b c w then y^(w.count false) else 0
def interval (y : ℝ) (n : ℕ) (b c : Bool) : ℝ :=
  ((words n).map (weight y b c)).sum
theorem weight_false (y : ℝ) (b c : Bool) :
    weight y b c ∘ (false :: ·) = fun w => y * weight y false c w := by
  funext w
  cases h : valid false c w <;> simp [weight, valid, h, pow_succ, mul_comm]
theorem weight_true (y : ℝ) (b c : Bool) :
    weight y b c ∘ (true :: ·) = fun w => (if b then 0 else 1) * weight y true c w := by
  funext w
  cases b <;> simp [weight, valid]
theorem interval_step (y : ℝ) (n : ℕ) (b c : Bool) :
    interval y (n+1) b c =
      y * interval y n false c + (if b then 0 else 1) * interval y n true c := by
  unfold interval
  rw [words, List.map_append, List.sum_append, List.map_map, List.map_map,
    weight_false, weight_true, List.sum_map_mul_left, List.sum_map_mul_left]
theorem transfer_interval (y : ℝ) (n : ℕ) (b c : Bool) :
    transfer y (n+1) b c = (if c then 1 else y) * interval y n b c := by
  induction n generalizing b with
  | zero => cases b <;> cases c <;> simp [transfer, interval, words, weight, valid]
  | succ n ih =>
    rw [transfer, interval_step, ih, ih]
    ring
def cycle (y : ℝ) : ℕ → ℝ
  | 0 => 2
  | n+1 => y * interval y n false false + interval y n true true
def cyclicWeight (y : ℝ) (w : List Bool) : ℝ :=
  if cyclic w then y^(w.count false) else 0
theorem cycle_sum (y : ℝ) (n : ℕ) :
    cycle y (n+1) = ((words (n+1)).map (cyclicWeight y)).sum := by
  have a : cyclicWeight y ∘ (false :: ·) = fun w => y * weight y false false w := by
    funext w
    cases h : valid false false w <;> simp [cyclicWeight,cyclic,weight,h,pow_succ,mul_comm]
  have b : cyclicWeight y ∘ (true :: ·) = weight y true true := by
    funext w
    simp [cyclicWeight,cyclic,weight]
  rw [words, List.map_append, List.sum_append, List.map_map, List.map_map,
    a, b, List.sum_map_mul_left, cycle, interval, interval]
theorem cycle_trace (y : ℝ) (n : ℕ) : cycle y n = trace y n := by
  cases n with
  | zero => norm_num [cycle, trace, transfer]
  | succ n => simp [cycle, trace, transfer_interval]
def coverProduct (y : ℝ) (G : List ℕ) : ℝ := (G.map (cycle y)).prod
theorem cover_eq_F {y : ℝ} (hy : 0 < y) (G : List ℕ) :
    coverProduct y G = F (U y) (V y) G := by
  have c : cycle y = fun n => U y^n + V y^n := by
    funext n
    rw [cycle_trace, trace_roots hy]
  rw [coverProduct, c, F]
theorem switch {t : ℝ} (ht : 0 < t) (j : ℕ) :
    let y := exp t - 1
    let x := X y
    let D := log (coverProduct y (A j) / coverProduct y (B j))
    (A j).sum = 8*j+4 ∧ (B j).sum = 8*j+4 ∧
    (A j).length = 3 ∧ (B j).length = 3 ∧
    D = f (x^j) - f (x^(j+1)) ∧ |D - 2*(1-x)*x^j| ≤ 4*x^(2*j) := by
  have p : 0 < exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  obtain ⟨u0,_,x0,x1⟩ := root_bounds p
  dsimp only
  rw [cover_eq_F p, cover_eq_F p]
  exact ⟨by simp [A]; omega, by simp [B]; omega, rfl, rfl,
    slot_identity u0 rfl j, slot_error u0 rfl x0 x1 j⟩
def coeff (z : σ → List ℤ) (s : σ) (i : ℕ) := (z s)[i]?.getD 0
def columns (z : σ → List ℤ) := univ.sup fun s => (z s).length
def evalList (w : List ℤ) (x : ℝ) :=
  ∑ i ∈ range w.length, ((w[i]?.getD 0 : ℤ) : ℝ) * x^i
omit [Nonempty σ] in
theorem eval_padded (z : σ → List ℤ) (s : σ) (x : ℝ) :
    evalList (z s) x = poly (coeff z) s (columns z) x := by
  unfold evalList poly coeff
  have len : (z s).length ≤ columns z := le_sup (f := fun j => (z j).length) (mem_univ s)
  refine sum_subset (range_mono len) ?_
  intro i _ h
  simp [List.getElem?_eq_none (show (z s).length ≤ i by simpa using h)]
theorem lemma5_lists (z : σ → List ℤ) (K h : ℕ) (hmin : 2 ≤ h) (hk : h ≤ K) :
    ∃ G : σ → List ℕ,
    (∀ s, (∀ j ∈ G s, 2*h ≤ j ∧ j % 2 = 0 ∧ 4 ≤ j) ∧
      (G s).sum = ∑ i ∈ range (columns z), (8*(K+i)+4) * width (coeff z) i ∧
      (G s).length = 3 * ∑ i ∈ range (columns z), width (coeff z) i) ∧
    ∀ t : ℝ, 0 < t →
      let y := exp t - 1
      let x := X y
      (∀ s, 0 < coverProduct y (G s)) ∧
      ∀ s l : σ,
       |log (coverProduct y (G s) / coverProduct y (G l)) -
         2*(1-x)*x^K*(evalList (z s) x - evalList (z l) x)| ≤
           4*x^(2*K) * ∑ i ∈ range (columns z), |(coeff z s i : ℝ) - coeff z l i| := by
  refine ⟨fun s => graph (coeff z) K s (columns z), ?_, ?_⟩
  · intro s
    refine ⟨?_,graph_sizes _ _ _ _⟩
    intro j hj
    obtain ⟨lo,even⟩ := graph_legal (coeff z) hk s (columns z) j hj
    exact ⟨lo,even,by omega⟩
  · intro t ht
    have p : 0 < exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
    obtain ⟨u0,_,x0,x1⟩ := root_bounds p
    dsimp only
    constructor
    · intro s
      rw [cover_eq_F p]
      exact graph_pos _ u0 _ _ _ _
    · intro s l
      rw [cover_eq_F p, cover_eq_F p, eval_padded z s, eval_padded z l]
      exact graph_error (coeff z) u0 rfl x0 x1 K s l _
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
theorem pos_base (hy : 0 ≤ y) : 0 < mom P 0 y := by
  apply Finset.sum_pos'
  · intro i hi
    have h := P.an i (by simpa using Finset.mem_range.mp hi)
    positivity
  · exact ⟨0, by simp, by simpa using P.a0⟩
theorem mom_nonneg (j : ℕ) (hy : 0 ≤ y) : 0 ≤ mom P j y := by
  apply Finset.sum_nonneg
  intro i hi
  have h := P.an i (by simpa using Finset.mem_range.mp hi)
  positivity
theorem mom_deriv (j : ℕ) (hy : 0 < y) :
    HasDerivAt (mom P j) (mom P (j+1) y / y) y := by
  unfold mom
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply HasDerivAt.fun_sum
  intro i _
  have he : (i:ℝ)^(j+1) * P.a i * y^i * y⁻¹ =
      (i:ℝ)^j * P.a i * ((i:ℝ) * y^(i-1)) := by
    cases i with
    | zero => simp
    | succ i =>
      rw [pow_succ, pow_succ y, Nat.add_sub_cancel]
      field_simp
  rw [he]
  exact (hasDerivAt_pow i y).const_mul _
theorem variance (hy : 0 < y) :
    0 ≤ mom P 2 y * mom P 0 y - (mom P 1 y)^2 := by
  let u := mom P 1 y / mom P 0 y
  have h : 0 ≤ mom P 2 y - 2*u * mom P 1 y + u^2 * mom P 0 y := by
    unfold mom
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i hi
    have ha := P.an i (by simpa using Finset.mem_range.mp hi)
    convert mul_nonneg (sq_nonneg ((i:ℝ)-u)) (mul_nonneg ha (pow_nonneg hy.le i)) using 1
    ring
  have h0 := pos_base P hy.le
  have e : (mom P 2 y - 2*u * mom P 1 y + u^2 * mom P 0 y) * mom P 0 y =
      mom P 2 y * mom P 0 y - (mom P 1 y)^2 := by
    unfold u
    field_simp
    ring
  rw [← e]
  exact mul_nonneg h h0.le
theorem degree_deriv (hy : 0 < y) :
    ∃ D, HasDerivAt (degreeMean P) D y ∧ 0 ≤ D := by
  have h0 := pos_base P hy.le
  refine ⟨_, ((mom_deriv P 1 hy).fun_div (mom_deriv P 0 hy) h0.ne').const_add (P.m:ℝ), ?_⟩
  apply div_nonneg _ (sq_nonneg _)
  have h : 0 ≤ (mom P 2 y * mom P 0 y - (mom P 1 y)^2) / y :=
    div_nonneg (variance P hy) hy.le
  convert h using 1
  ring
theorem degree_bounds (hy : 0 ≤ y) :
    (P.m:ℝ) ≤ degreeMean P y ∧ degreeMean P y ≤ (P.m:ℝ) + P.r := by
  have h0 := pos_base P hy
  unfold degreeMean
  refine ⟨le_add_of_nonneg_right (div_nonneg (mom_nonneg P 1 hy) h0.le),
    add_le_add_right ?_ _⟩
  rw [div_le_iff₀ h0]
  unfold mom
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have le : i ≤ P.r := by simpa using Finset.mem_range.mp hi
  have hr : (i:ℝ) ≤ (P.r:ℝ) := by exact_mod_cast le
  simpa only [pow_one, pow_zero, one_mul, mul_assoc] using
    mul_le_mul_of_nonneg_right hr (mul_nonneg (P.an i le) (pow_nonneg hy i))
theorem pos_y (ht : 0 < t) : 0 < exp t - 1 := by linarith [Real.add_one_le_exp t]
theorem packet_bounds (ht : 0 < t) : t ≤ packet t ∧ packet t ≤ exp t := by
  have hy := pos_y ht
  unfold packet
  rw [le_div_iff₀ hy, div_le_iff₀ hy]
  exact ⟨by linarith, by nlinarith [Real.add_one_le_exp t, exp_pos t]⟩
theorem packet_deriv (ht : 0 < t) :
    ∃ D, HasDerivAt packet D t ∧ 0 < D := by
  have hy := pos_y ht
  refine ⟨_, ((hasDerivAt_id' t).fun_mul (hasDerivAt_exp t)).fun_div
    ((hasDerivAt_exp t).sub_const 1) hy.ne', ?_⟩
  apply div_pos _ (sq_pos_of_pos hy)
  have he := mul_pos (exp_pos t) (sub_pos.mpr (Real.add_one_lt_exp ht.ne'))
  linarith
theorem mean_deriv (ht : 0 < t) : ∃ D, HasDerivAt (mean P) D t ∧ 0 < D := by
  obtain ⟨d, hd, hd'⟩ := degree_deriv P (pos_y ht)
  obtain ⟨p, hp, hp'⟩ := packet_deriv ht
  have hg : 0 < degreeMean P (exp t - 1) :=
    lt_of_lt_of_le (by exact_mod_cast P.mpos) (degree_bounds P (pos_y ht).le).1
  have der := hd.comp t ((hasDerivAt_exp t).sub_const 1)
  refine ⟨_, hp.fun_mul der, ?_⟩
  exact add_pos_of_pos_of_nonneg (mul_pos hp' hg)
    (mul_nonneg (ht.le.trans (packet_bounds ht).1) (mul_nonneg hd' (exp_pos t).le))
theorem mean_strict : StrictMonoOn (mean P) (Ioi (0:ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro x hx
    obtain ⟨_, h, _⟩ := mean_deriv P hx
    exact h.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨d, h, hd⟩ := mean_deriv P (interior_subset hx)
    rwa [h.deriv]
theorem mean_bounds (ht : 0 < t) :
    (P.m:ℝ) * packet t ≤ mean P t ∧ mean P t ≤ ((P.m:ℝ)+P.r) * packet t := by
  have hp := ht.le.trans (packet_bounds ht).1
  have h := degree_bounds P (pos_y ht).le
  rw [mean, mul_comm (packet t)]
  exact ⟨mul_le_mul_of_nonneg_right h.1 hp, mul_le_mul_of_nonneg_right h.2 hp⟩
theorem mean_ge (ht : 0 < t) : t ≤ mean P t := by
  have hm : 1 ≤ (P.m:ℝ) := by exact_mod_cast P.mpos
  have h := (packet_bounds ht).1
  exact h.trans ((le_mul_of_one_le_left (ht.le.trans h) hm).trans (mean_bounds P ht).1)
theorem degree_zero : degreeMean P 0 = (P.m:ℝ) := by
  have h : mom P 1 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    cases i <;> simp
  simp [degreeMean, h]
theorem degree_cont : ContinuousAt (degreeMean P) 0 := by
  have cont (j : ℕ) : Continuous (mom P j) := by
    unfold mom
    fun_prop
  exact continuousAt_const.add (((cont 1).continuousAt).div
    (cont 0).continuousAt (pos_base P le_rfl).ne')
theorem mean_small {u : ℝ} (hu : (P.m:ℝ) < u) :
    ∃ t, 0 < t ∧ mean P t < u := by
  have hc : ContinuousAt (fun x => exp x * degreeMean P (exp x - 1)) 0 := by
    have e : ContinuousAt (degreeMean P) (exp 0 - 1) := by simpa using degree_cont P
    have d : ContinuousAt (fun x => exp x - 1) 0 := by fun_prop
    have ec : ContinuousAt (degreeMean P ∘ (fun x => exp x - 1)) 0 := e.comp (f := fun x => exp x - 1) (x := 0) d
    exact continuous_exp.continuousAt.mul ec
  have h0 : exp 0 * degreeMean P (exp 0 - 1) < u := by simpa [degree_zero] using hu
  have h := (hc.eventually (gt_mem_nhds h0))
  have hx : ∀ᶠ x in nhdsWithin 0 (Ioi (0:ℝ)), exp x * degreeMean P (exp x-1) < u :=
    h.filter_mono nhdsWithin_le_nhds
  obtain ⟨x, hp, hb⟩ := (Filter.Eventually.and
    (show ∀ᶠ x in nhdsWithin 0 (Ioi (0:ℝ)), 0 < x from self_mem_nhdsWithin) hx).exists
  have hg := (degree_bounds P (pos_y hp).le).1
  exact ⟨x, hp, lt_of_le_of_lt (mul_le_mul_of_nonneg_right (packet_bounds hp).2
    ((Nat.cast_nonneg _).trans hg)) hb⟩
theorem mean_unique {u : ℝ} (hu : (P.m:ℝ) < u) : ∃! t, 0 < t ∧ mean P t = u := by
  obtain ⟨l, hl, hlow⟩ := mean_small P hu
  have hu' := (mean_ge P hl).trans hlow.le
  have hhi := mean_ge P (hl.trans_le hu')
  have hc : ContinuousOn (mean P) (Icc l u) := by
    intro x hx
    obtain ⟨_, hd, _⟩ := mean_deriv P (hl.trans_le hx.1)
    exact hd.continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hu' hc (show u ∈ Icc _ _ from ⟨hlow.le, hhi⟩)
  have ht' := hl.trans_le ht.1
  exact ⟨t, ⟨ht', he⟩, fun v hv => (mean_strict P).injOn hv.1 ht' (hv.2.trans he.symm)⟩
theorem Q_deriv (hy : 0 < y) :
    HasDerivAt (Q P) (Q P y * degreeMean P y / y) y := by
  have h0 := pos_base P hy.le
  have he : y^(P.m-1) * y = y^P.m := by
    rw [← pow_succ, Nat.sub_add_cancel P.mpos]
  have eq : Q P y * degreeMean P y / y =
      (↑P.m * y^(P.m-1)) * mom P 0 y + y^P.m * (mom P 1 y / y) := by
    unfold Q degreeMean
    rw [← he]
    field_simp
  rw [eq]
  exact (hasDerivAt_pow P.m y).fun_mul (mom_deriv P 0 hy)
theorem psi_deriv (z : ℝ) : HasDerivAt (psi P) (mean P (exp z)) z := by
  have hy := pos_y (exp_pos z)
  have hp : 0 < Q P (exp (exp z)-1) := mul_pos (pow_pos hy _) (pos_base P hy.le)
  have h1 := ((hasDerivAt_exp (exp z)).comp z (hasDerivAt_exp z)).sub_const 1
  have h2 := (Q_deriv P hy).comp z h1
  have h3 := h2.log hp.ne'
  have eq : mean P (exp z) =
      (Q P (exp (exp z)-1) * degreeMean P (exp (exp z)-1) / (exp (exp z)-1) *
        (exp (exp z) * exp z)) / Q P (exp (exp z)-1) := by
    unfold mean packet
    field_simp
  rw [eq]
  exact h3
theorem psi_second_pos (z : ℝ) : 0 < deriv (deriv (psi P)) z := by
  have he : deriv (psi P) = mean P ∘ exp := funext fun x => (psi_deriv P x).deriv
  obtain ⟨D, hd, hp⟩ := mean_deriv P (exp_pos z)
  rw [he, (hd.comp z (hasDerivAt_exp z)).deriv]
  exact mul_pos hp (exp_pos z)
theorem saddle_unique {u : ℝ} (hu : (P.m:ℝ) < u) : ∃! z, deriv (psi P) z = u := by
  obtain ⟨t, ⟨ht, he⟩, huniq⟩ := mean_unique P hu
  refine ⟨log t, ?_, ?_⟩
  · change deriv (psi P) (log t) = u
    rw [(psi_deriv P _).deriv, Real.exp_log ht, he]
  · intro z hz
    rw [(psi_deriv P _).deriv] at hz
    exact exp_injective ((huniq (exp z) ⟨exp_pos z, hz⟩).trans (exp_log ht).symm)
end Coupon.SaddleReal
namespace Coupon.VarianceLower
open Real Coupon.SaddleReal
variable {t t₀ : ℝ}
noncomputable def factor (t : ℝ) := 1 - (1 + t) * exp (-t)
theorem factor_pos (ht : 0 < t) : 0 < factor t := by
  rw [factor, exp_neg, ← div_eq_mul_inv, sub_pos, div_lt_iff₀ (exp_pos t)]
  linarith [add_one_lt_exp ht.ne']
theorem factor_mono (h₀ : 0 < t₀) (ht : t₀ ≤ t) : factor t₀ ≤ factor t := by
  have h : 1+t ≤ (1+t₀) * exp (t-t₀) := by
    have e := mul_le_mul_of_nonneg_left (add_one_le_exp (t-t₀)) (by linarith : 0 ≤ 1+t₀)
    nlinarith [mul_nonneg h₀.le (sub_nonneg.mpr ht)]
  rw [exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos t₀)] at h
  unfold factor
  rw [exp_neg, exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv]
  exact sub_le_sub_left ((div_le_div_iff₀ (exp_pos t) (exp_pos t₀)).mpr h) 1
theorem packet_exact (ht : 0 < t) :
    HasDerivAt packet (factor t * (exp t / (exp t - 1))^2) t := by
  have hy := pos_y ht
  have he : factor t * (exp t / (exp t - 1))^2 =
      ((1 * exp t + t * exp t) * (exp t - 1) - t * exp t * exp t) / (exp t - 1)^2 := by
    rw [factor, exp_neg]
    have hp := exp_pos t
    field_simp
    ring
  rw [he]
  exact ((hasDerivAt_id' t).fun_mul (hasDerivAt_exp t)).fun_div
    ((hasDerivAt_exp t).sub_const 1) hy.ne'
theorem packet_lower (h₀ : 0 < t₀) (ht : t₀ ≤ t) :
    factor t₀ ≤ deriv packet t := by
  have hp := h₀.trans_le ht
  have h : 1 ≤ exp t / (exp t - 1) := by
    rw [le_div_iff₀ (pos_y hp)]
    linarith
  rw [(packet_exact hp).deriv]
  exact (factor_mono h₀ ht).trans (le_mul_of_one_le_right (factor_pos hp).le
    (one_le_pow₀ h))
variable (P : Data)
theorem mean_lower (h₀ : 0 < t₀) (ht : t₀ ≤ t) :
    (P.m : ℝ) * factor t₀ ≤ deriv (mean P) t := by
  have hp := h₀.trans_le ht
  obtain ⟨d, hd, hd'⟩ := degree_deriv P (pos_y hp)
  have der := hd.comp t ((hasDerivAt_exp t).sub_const 1)
  have hpacket := (packet_exact hp).differentiableAt.hasDerivAt
  have he : HasDerivAt (mean P)
      (deriv packet t * degreeMean P (exp t - 1) + packet t * (d * exp t)) t :=
    hpacket.fun_mul der
  rw [he.deriv, mul_comm (P.m:ℝ)]
  refine le_add_of_le_of_nonneg ?_ ?_
  · exact mul_le_mul (packet_lower h₀ ht) (degree_bounds P (pos_y hp).le).1
      (Nat.cast_nonneg _) ((factor_pos h₀).le.trans (packet_lower h₀ ht))
  · exact mul_nonneg (hp.le.trans (packet_bounds hp).1) (mul_nonneg hd' (exp_pos t).le)
theorem psi_lower (z : ℝ) (h₀ : 0 < t₀) (ht : t₀ ≤ exp z) :
    (P.m : ℝ) * exp z * (1 - (1 + t₀) * exp (-t₀)) ≤ deriv (deriv (psi P)) z := by
  have he : deriv (psi P) = mean P ∘ exp := funext fun x => (psi_deriv P x).deriv
  obtain ⟨D, hd, _⟩ := mean_deriv P (exp_pos z)
  have h := mean_lower P h₀ ht
  rw [hd.deriv] at h
  rw [he, (hd.comp z (hasDerivAt_exp z)).deriv, mul_right_comm]
  exact mul_le_mul_of_nonneg_right h (exp_pos z).le
theorem variance_lower (h₀ : 0 < t₀) (ht : t₀ ≤ t) :
    (P.m : ℝ) * t * (1 - (1 + t₀) * exp (-t₀)) ≤ deriv (deriv (psi P)) (log t) := by
  have hp := h₀.trans_le ht
  simpa only [exp_log hp] using psi_lower P (log t) h₀ (by rwa [exp_log hp])
end Coupon.VarianceLower
namespace Coupon.SaddleFamily
open Polynomial Real
noncomputable section
def pair : ℕ → Polynomial ℕ × Polynomial ℕ
  | 0 => (2,1)
  | j+1 => let e := X * (pair j).2 + (pair j).1
           (e,e+(pair j).2)
def ev (p : Polynomial ℕ) (y : ℝ) := p.eval₂ (Nat.castRingHom ℝ) y
theorem nonzero (p : Polynomial ℕ) (h : 0 < p.eval 0) : p ≠ 0 := by
  intro e
  simp [e] at h
theorem pair_shape (j : ℕ) :
    (pair j).1.natDegree = j ∧ (pair j).2.natDegree = j ∧
    (pair j).1.eval 0 = 2 ∧ 0 < (pair j).2.eval 0 := by
  induction j with
  | zero => norm_num [pair]
  | succ j ih =>
    obtain ⟨d,e,h,k⟩ := ih
    have t : (X * (pair j).2).natDegree = j+1 := by
      rw [natDegree_X_mul (nonzero _ k),e]
    have q : (X * (pair j).2 + (pair j).1).natDegree = j+1 := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by omega), t]
    have r : (X * (pair j).2 + (pair j).1 + (pair j).2).natDegree = j+1 := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by omega), q]
    refine ⟨q,r,?_,?_⟩ <;> simp [pair,h]
theorem cycle_formula (j : ℕ) (y : ℝ) :
    LogSwitch.cycle y (2*j) = y^j * ev (pair j).1 y ∧
    LogSwitch.cycle y (2*j+1) = y^(j+1) * ev (pair j).2 y := by
  simp only [LogSwitch.cycle_trace]
  induction j with
  | zero => norm_num [LogSwitch.trace,LogSwitch.transfer,ev,pair]
  | succ j ih =>
    obtain ⟨he,ho⟩ := ih
    have hr := LogSwitch.trace_step y (2*j+1)
    rw [show 2*j+1+1=2*j+2 by omega,LogSwitch.trace_step y (2*j),ho,he] at hr
    rw [Nat.mul_succ,show 2*j+2+1=2*j+1+2 by omega,hr,LogSwitch.trace_step,ho,he]
    simp only [pair,ev,eval₂_add,eval₂_mul,eval₂_X,pow_succ]
    constructor <;> ring
def factors (g : List ℕ) := (g.map fun j => (pair (j/2)).1).prod
def even (g : List ℕ) := ∀ j ∈ g, j % 2 = 0 ∧ 2 ≤ j
theorem factors_shape (g : List ℕ) (hg : even g) :
    g.sum % 2 = 0 ∧ (factors g).natDegree = g.sum / 2 ∧
    (factors g).eval 0 = 2 ^ g.length ∧
    ∀ y : ℝ, LogSwitch.coverProduct y g = y^(g.sum/2) * ev (factors g) y := by
  induction g with
  | nil => simp [factors, LogSwitch.coverProduct, ev]
  | cons j g ih =>
    obtain ⟨hj,_⟩ := hg j List.mem_cons_self
    obtain ⟨he,d,h,f⟩ := ih (fun k hk => hg k (List.mem_cons_of_mem j hk))
    obtain ⟨dk,_,hk,_⟩ := pair_shape (j/2)
    have nz := nonzero (factors g) (by rw [h]; positivity)
    have nk := nonzero (pair (j/2)).1 (by rw [hk]; decide)
    rw [List.sum_cons,show (j+g.sum)/2=j/2+g.sum/2 by omega]
    change _ ∧ ((pair (j/2)).1 * factors g).natDegree = _ ∧
      ((pair (j/2)).1 * factors g).eval 0 = _ ∧ _
    rw [natDegree_mul nk nz,dk,d,eval_mul,hk,h,List.length_cons,pow_succ,mul_comm 2]
    refine ⟨by omega,rfl,rfl,?_⟩
    intro y
    have q := (cycle_formula (j/2) y).1
    rw [show 2*(j/2)=j by omega] at q
    change LogSwitch.cycle y j * LogSwitch.coverProduct y g =
      y^(j/2+g.sum/2) * ev ((pair (j/2)).1 * factors g) y
    rw [q,f,pow_add]
    simp only [ev,eval₂_mul]
    ring
def field (l : ℕ) (g : List ℕ) (z : ℝ) :=
  let y := exp (exp z)-1
  log (y^l * LogSwitch.coverProduct y g)
theorem data (l : ℕ) (g : List ℕ) (hg : even g) (hn : 0 < 2*l + g.sum) :
    ∃ P : SaddleReal.Data, P.m=l+g.sum/2 ∧ P.r=g.sum/2 ∧
      (∀ y, SaddleReal.Q P y = y^l * LogSwitch.coverProduct y g) ∧
      SaddleReal.psi P = field l g := by
  obtain ⟨he,d,h,f⟩ := factors_shape g hg
  let P : SaddleReal.Data :=
    ⟨l+g.sum/2, (factors g).natDegree, fun i => ((factors g).coeff i:ℝ),
      by omega, by rw [coeff_zero_eq_eval_zero,h]; positivity, fun _ _ => by positivity⟩
  have q (y : ℝ) : SaddleReal.Q P y = y^l * LogSwitch.coverProduct y g := by
    rw [f]
    simp only [SaddleReal.Q,SaddleReal.mom,P,ev,eval₂_eq_sum_range,
      pow_zero,one_mul,pow_add,mul_assoc]
    rfl
  exact ⟨P,rfl,d,q,funext fun z => congrArg log (q (exp (exp z)-1))⟩
theorem real_axis (l : ℕ) (g : List ℕ) (hg : even g) {n : ℕ}
    (hn : 0 < n) (hn' : 2*l+g.sum=n) :
    (∀ α : ℝ, 1/2 < α → ∃! z, deriv (field l g) z = n*α) ∧
    (∀ z, 0 < deriv (deriv (field l g)) z) ∧ StrictMono (deriv (field l g)) ∧
    ∀ z, (n:ℝ)/2 * SaddleReal.packet (exp z) ≤ deriv (field l g) z ∧
      deriv (field l g) z ≤ ((n:ℝ)-l) * SaddleReal.packet (exp z) := by
  obtain ⟨P,m,r,_,q⟩ := data l g hg (by omega)
  have he := (factors_shape g hg).1
  have a : (P.m:ℝ) = (n:ℝ)/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast (show P.m*2=n by omega)
  have b : (P.m:ℝ)+P.r = (n:ℝ)-l := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show P.m+P.r+l=n by omega)
  rw [← q]
  refine ⟨fun α ha => SaddleReal.saddle_unique P ?_,SaddleReal.psi_second_pos P,?_,?_⟩
  · rw [a,div_eq_mul_one_div]
    exact mul_lt_mul_of_pos_left ha (by positivity)
  · intro x y hxy
    rw [(SaddleReal.psi_deriv P x).deriv,(SaddleReal.psi_deriv P y).deriv]
    exact SaddleReal.mean_strict P (exp_pos x) (exp_pos y) (exp_lt_exp.mpr hxy)
  · intro z
    rw [(SaddleReal.psi_deriv P z).deriv,← a,← b]
    exact SaddleReal.mean_bounds P (exp_pos z)
theorem root_cap (y : ℝ) (hy : 0 < y) :
    LogSwitch.U y ≤ √y * exp (√y) := by
  have h := Real.sq_sqrt hy.le
  have k : √(y^2+4*y) ≤ y+2*√y := by
    have s := Real.sq_sqrt (show 0 ≤ y^2+4*y by positivity)
    nlinarith [Real.sqrt_nonneg y, show 0 ≤ y*√y by positivity]
  unfold LogSwitch.U
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (√y)) (Real.sqrt_nonneg y)]
theorem single_cap (t : ℝ) (ht : 0 < t) (j : ℕ) :
    2*t^j ≤ LogSwitch.cycle (exp t-1) (2*j) ∧
    LogSwitch.cycle (exp t-1) (2*j) ≤ 2*t^j * exp ((j:ℝ)*(t+2*√(exp t-1))) := by
  let y := exp t-1
  have hy : 0 < y := SaddleReal.pos_y ht
  have hty : t ≤ y := by unfold y; linarith [Real.add_one_le_exp t]
  have hyv : y ≤ t * exp t := by
    have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at e
    unfold y
    linarith
  obtain ⟨hu,hv,_,_⟩ := LogSwitch.root_bounds hy
  obtain ⟨sum,prod,_⟩ := LogSwitch.root_relations hy
  rw [LogSwitch.cycle_trace,LogSwitch.trace_roots hy]
  let u := LogSwitch.U y
  let v := -LogSwitch.V y
  have vp : 0 < v := neg_pos.mpr hv
  have vu : v ≤ u := by unfold v u; linarith
  have eq : u*v=y := by unfold u v; rw [mul_neg,prod,neg_neg]
  have ht' : 2*t^j ≤ 2*y^j := by gcongr
  have vv : LogSwitch.V y^(2*j)=v^(2*j) := by unfold v; rw [pow_mul,pow_mul,neg_sq]
  rw [vv]
  constructor
  · apply ht'.trans
    change 2*y^j ≤ u^(2*j)+v^(2*j)
    rw [← eq,mul_pow,mul_comm 2 j,pow_mul,pow_mul]
    nlinarith [sq_nonneg (u^j-v^j)]
  · have he : u^2 ≤ t * exp (t+2*√y) := by
      have hh := pow_le_pow_left₀ hu.le (root_cap y hy) 2
      rw [mul_pow,Real.sq_sqrt hy.le,← Real.exp_natCast_mul] at hh
      norm_num at hh
      exact hh.trans (by rw [Real.exp_add t, ← mul_assoc]; gcongr)
    have hp := pow_le_pow_left₀ (sq_nonneg u) he j
    rw [← pow_mul,mul_pow,← Real.exp_natCast_mul] at hp
    have hq := pow_le_pow_left₀ vp.le vu (2*j)
    change u^(2*j)+v^(2*j) ≤ 2*t^j * exp ((j:ℝ)*(t+2*√y))
    linarith
def remTerm (t : ℝ) := t+2*√(exp t-1)
theorem mono_low (l : ℕ) (t : ℝ) (ht : 0 < t) :
    t^l ≤ (exp t-1)^l ∧ (exp t-1)^l ≤ t^l*exp ((l:ℝ)*remTerm t) := by
  have h : t ≤ exp t-1 := by linarith [Real.add_one_le_exp t]
  have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at e
  have k : exp t-1 ≤ t * exp (remTerm t) := by
    apply le_trans (b := t*exp t) (by linarith)
    apply mul_le_mul_of_nonneg_left _ ht.le
    exact exp_le_exp.mpr (by unfold remTerm; linarith [Real.sqrt_nonneg (exp t-1)])
  rw [Real.exp_natCast_mul,← mul_pow]
  exact ⟨pow_le_pow_left₀ ht.le h l,pow_le_pow_left₀ (ht.le.trans h) k l⟩
theorem global_cap (l : ℕ) (g : List ℕ) (hg : even g) (t : ℝ) (ht : 0 < t) :
    let m := l + g.sum/2
    let A := (2:ℝ)^g.length * t^m
    let B := (exp t-1)^l * LogSwitch.coverProduct (exp t-1) g
    A ≤ B ∧ B ≤ A * exp ((m:ℝ)*remTerm t) := by
  dsimp only
  induction g with
  | nil => simpa [LogSwitch.coverProduct] using mono_low l t ht
  | cons j g ih =>
    have he := (hg j List.mem_cons_self).1
    obtain ⟨lo,hi⟩ := ih (fun k hk => hg k (List.mem_cons_of_mem j hk))
    have hc := single_cap t ht (j/2)
    rw [show 2*(j/2)=j by omega] at hc
    rw [List.sum_cons,List.length_cons,show l+(j+g.sum)/2=j/2+(l+g.sum/2) by omega,
      Nat.cast_add,add_mul,Real.exp_add,pow_add,pow_succ]
    have hB := (show (0:ℝ) ≤ 2^g.length * t^(l+g.sum/2) by positivity).trans lo
    have hC := (show (0:ℝ) ≤ 2*t^(j/2) by positivity).trans hc.1
    change _ ≤ (exp t-1)^l * (LogSwitch.cycle (exp t-1) j * LogSwitch.coverProduct (exp t-1) g) ∧
      (exp t-1)^l * (LogSwitch.cycle (exp t-1) j * LogSwitch.coverProduct (exp t-1) g) ≤ _
    constructor
    · convert mul_le_mul hc.1 lo (by positivity) hC using 1 <;> ring
    · unfold remTerm at *
      convert mul_le_mul hc.2 hi hB (by positivity) using 1 <;> ring
theorem field_cap (l : ℕ) (g : List ℕ) (hg : even g) (z : ℝ) :
    let m := ((l+g.sum/2:ℕ):ℝ)
    let s := g.length * log 2 + m*z
    s ≤ field l g z ∧ field l g z ≤ s + m * remTerm (exp z) := by
  dsimp only
  obtain ⟨lo,hi⟩ := global_cap l g hg (exp z) (exp_pos _)
  have pos : (0:ℝ) < 2^g.length * exp z^(l+g.sum/2) := by positivity
  have h := Real.log_le_log pos lo
  have k := Real.log_le_log (pos.trans_le lo) hi
  rw [Real.log_mul pos.ne' (exp_pos _).ne', Real.log_exp] at k
  rw [Real.log_mul (by positivity : (2:ℝ)^g.length ≠ 0) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_exp] at h k
  exact ⟨h,k⟩
theorem upper_mean (l : ℕ) (g : List ℕ) (hg : even g) {n : ℕ}
    (hn : 0 < n) (hn' : 2*l+g.sum=n) (z : ℝ) :
    deriv (field l g) z ≤ (n:ℝ)/2 * (1+remTerm (exp z * exp 1)) := by
  obtain ⟨P,_,_,_,e⟩ := data l g hg (by omega)
  have df : Differentiable ℝ (field l g) := by
    rw [← e]
    exact fun z => (SaddleReal.psi_deriv P z).differentiableAt
  obtain ⟨c,hc,hv⟩ := exists_deriv_eq_slope (field l g)
    (show z < z+1 by linarith) df.continuous.continuousOn df.differentiableOn
  have lt := (real_axis l g hg hn hn').2.2.1 hc.1
  rw [show z+1-z=1 by ring,div_one] at hv
  have he := (factors_shape g hg).1
  have hm : ((l+g.sum/2:ℕ):ℝ) = (n:ℝ)/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast (show (l+g.sum/2)*2=n by omega)
  have lo := (field_cap l g hg z).1
  have hi := (field_cap l g hg (z+1)).2
  rw [hm] at lo hi
  rw [exp_add] at hi
  linarith
theorem uniformly_positive {a : ℝ} (ha : 1/2 < a) :
    ∃ u : ℝ, 0 < u ∧ ∀ (l : ℕ) (g : List ℕ), even g → ∀ n : ℕ, 0 < n → 2*l+g.sum=n →
    ∀ z : ℝ, n*a ≤ deriv (field l g) z → u ≤ exp z := by
  have cont : Continuous (fun t : ℝ => 1 + remTerm (t * exp 1)) := by unfold remTerm; fun_prop
  have lim := cont.continuousAt (x := 0)
  have h0 : 1 + remTerm (0 * exp 1) < 2*a := by
    simp only [zero_mul,remTerm,exp_zero,sub_self,Real.sqrt_zero,mul_zero,add_zero]
    linarith
  obtain ⟨u,hu,hl⟩ := (Filter.Eventually.and
    (show ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t from self_mem_nhdsWithin)
    ((lim.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h0))).exists
  refine ⟨u,hu,?_⟩
  intro l g hg n hn hn' z hz
  by_contra! hlt
  have hu' := log_lt_log (exp_pos z) hlt
  rw [log_exp] at hu'
  have ht := (real_axis l g hg hn hn').2.2.1 hu'
  have hm := upper_mean l g hg hn hn' (log u)
  rw [exp_log hu] at hm
  change 1 + remTerm (u*exp 1) < 2*a at hl
  linarith [mul_lt_mul_of_pos_left hl (by positivity : (0:ℝ)<n)]
theorem packet_linear {t : ℝ} (ht : 0 < t) : SaddleReal.packet t ≤ 1+t := by
  rw [SaddleReal.packet,div_le_iff₀ (SaddleReal.pos_y ht)]
  linarith [Real.add_one_le_exp t]
theorem compare_t (l : ℕ) (g : List ℕ) (hg : even g) {n : ℕ}
    (hn : 0 < n) (hn' : 2*l+g.sum=n) {z α : ℝ} (hz : deriv (field l g) z = n*α) :
    α ≤ 1+exp z ∧ exp z ≤ 2*α := by
  obtain ⟨lo,hi⟩ := (real_axis l g hg hn hn').2.2.2 z
  have ht := exp_pos z
  have hp := (SaddleReal.packet_bounds ht).1
  have nh : (0:ℝ) < n := by positivity
  have hq : (n:ℝ)-l ≤ n := sub_le_self _ (by positivity)
  have h1 := mul_le_mul hq (packet_linear ht) (ht.le.trans hp) nh.le
  have h2 := mul_le_mul_of_nonneg_left hp nh.le
  constructor
  · apply le_of_mul_le_mul_left _ nh
    linarith
  · apply le_of_mul_le_mul_left _ nh
    linarith
theorem real_uniform {a : ℝ} (ha : 1/2 < a) :
    ∃ c v : ℝ, 0 < c ∧ 0 < v ∧ ∀ (l : ℕ) (g : List ℕ), even g →
      ∀ n : ℕ, 0 < n → 2*l+g.sum=n → ∀ α : ℝ, a ≤ α →
      (∃! z, deriv (field l g) z = n*α) ∧
      ∀ z : ℝ, deriv (field l g) z = n*α →
        c*(1+α) ≤ exp z ∧ exp z ≤ 2*α ∧
        v*n*(1+α) ≤ deriv (deriv (field l g)) z := by
  obtain ⟨u,hu,ub⟩ := uniformly_positive ha
  let c := u/(2+u)
  have hc : 0 < c := by unfold c; positivity
  let b := VarianceLower.factor u
  have hb : 0 < b := VarianceLower.factor_pos hu
  refine ⟨c,c*b/2,hc,by positivity,?_⟩
  intro l g hg n hn hn' α hα
  refine ⟨(real_axis l g hg hn hn').1 α (ha.trans_le hα), ?_⟩
  intro z hz
  have ht := ub l g hg n hn hn' z (by rw [hz]; gcongr)
  obtain ⟨h₁,h₂⟩ := compare_t l g hg hn hn' hz
  have low : c*(1+α) ≤ exp z := by
    unfold c
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h₁ hu.le]
  obtain ⟨P,m,_,_,q⟩ := data l g hg (by omega)
  have he := (factors_shape g hg).1
  have hhalf : (P.m:ℝ) = (n:ℝ)/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast (show P.m*2=n by omega)
  have h := VarianceLower.psi_lower P z hu ht
  rw [q,hhalf] at h
  refine ⟨low,h₂,le_trans ?_ h⟩
  change _ ≤ (n:ℝ)/2 * exp z * b
  linarith [mul_le_mul_of_nonneg_right low (show 0 ≤ (n:ℝ)*b by positivity)]
end
end Coupon.SaddleFamily
namespace Coupon.CycleFactors
open Polynomial Real SaddleFamily
noncomputable def E (j : ℕ) : Polynomial ℝ :=
  (pair j).1.map (Nat.castRingHom ℝ)
theorem E_eval (j : ℕ) (y : ℝ) : (E j).eval y = ev (pair j).1 y :=
  eval_map _ _
theorem monic_pair (j : ℕ) : (pair j).2.Monic ∧ (pair (j+1)).1.Monic := by
  have step (k : ℕ) (hk : (pair k).2.Monic) : (pair (k+1)).1.Monic := by
    obtain ⟨d,e,_,pos⟩ := pair_shape k
    change (X * (pair k).2 + (pair k).1).Monic
    apply (monic_X.mul hk).add_of_left
    apply degree_lt_degree
    rw [d, natDegree_X_mul (SaddleFamily.nonzero _ pos), e]
    omega
  induction j with
  | zero => exact ⟨monic_one, step 0 monic_one⟩
  | succ j ih =>
    have h : (pair (j+1)).2.Monic := by
      change ((pair (j+1)).1 + (pair j).2).Monic
      apply ih.2.add_of_left
      apply degree_lt_degree
      rw [(pair_shape j).2.1, (pair_shape (j+1)).1]
      omega
    exact ⟨h, step (j+1) h⟩
theorem E_monic (j : ℕ) (hj : 0 < j) : (E j).Monic := by
  cases j with
  | zero => omega
  | succ j => exact (monic_pair j).2.map _
theorem E_degree (j : ℕ) : (E j).natDegree = j := by
  have h : Function.Injective (Nat.castRingHom ℝ) := by
    intro x y hx
    exact_mod_cast (show (x:ℝ) = y from hx)
  rw [E, natDegree_map_eq_of_injective h, (pair_shape j).1]
theorem E_step (j : ℕ) (y : ℝ) :
    (E (j+2)).eval y = (y+2) * (E (j+1)).eval y - (E j).eval y := by
  simp only [E_eval, ev, pair, eval₂_add, eval₂_mul, eval₂_X]
  ring
theorem E_cos (j : ℕ) (θ : ℝ) :
    (E j).eval (2 * cos θ - 2) = 2 * cos ((j:ℝ) * θ) := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num [E_eval, ev, pair]
  | one => norm_num [E_eval, ev, pair]
  | more j h₀ h₁ =>
    rw [E_step, h₀, h₁]
    push_cast
    have hp := Real.cos_add (((j:ℝ)+1)*θ) θ
    have hm := Real.cos_sub (((j:ℝ)+1)*θ) θ
    rw [show ((j:ℝ)+1)*θ + θ = ((j:ℝ)+2)*θ by ring] at hp
    rw [show ((j:ℝ)+1)*θ - θ = (j:ℝ)*θ by ring] at hm
    linarith
noncomputable def angle (j k : ℕ) : ℝ := ((k:ℝ) * π + π/2) / (j:ℝ)
noncomputable def node (j k : ℕ) : ℝ := 2 * cos (angle j k) - 2
theorem angle_mem {j k : ℕ} (hk : k < j) : angle j k ∈ Set.Icc 0 π := by
  have hj : 0 < j := by omega
  have hkj : (k:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast hk
  unfold angle
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity : 0 < (j:ℝ))]
    linarith [Real.pi_pos, mul_le_mul_of_nonneg_left hkj Real.pi_pos.le]
theorem node_root (j : ℕ) (hj : 0 < j) (k : ℕ) : (E j).IsRoot (node j k) := by
  have he : (j:ℝ) * angle j k = (k:ℝ)*π + π/2 := by
    rw [angle, mul_div_cancel₀ _ (by positivity)]
  rw [IsRoot.def, node, E_cos, he, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]
  ring
theorem node_injective (j : ℕ) (hj : 0 < j) :
    Set.InjOn (node j) (↑(Finset.range j) : Set ℕ) := by
  intro k hk l hl eq
  have e := Real.strictAntiOn_cos.injOn (angle_mem (Finset.mem_range.mp hk))
    (angle_mem (Finset.mem_range.mp hl)) (by unfold node at eq; linarith)
  unfold angle at e
  have ee := (div_left_inj₀ (show (j:ℝ) ≠ 0 by positivity)).mp e
  have hkl : (k:ℝ) = (l:ℝ) := mul_right_cancel₀ Real.pi_ne_zero (add_right_cancel ee)
  exact_mod_cast hkl
noncomputable def nodes (j : ℕ) := (Finset.range j).image (node j)
theorem nodes_card (j : ℕ) (hj : 0 < j) : (nodes j).card = j := by
  rw [nodes, Finset.card_image_of_injOn (node_injective j hj), Finset.card_range]
theorem roots_exact (j : ℕ) (hj : 0 < j) : (E j).roots = (nodes j).val := by
  symm
  apply Multiset.eq_of_le_of_card_le
  · apply (Multiset.le_iff_subset (nodes j).nodup).mpr
    intro z hz
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (show z ∈ (Finset.range j).image (node j) from hz)
    exact (mem_roots (E_monic j hj).ne_zero).mpr (node_root j hj k)
  · change (E j).roots.card ≤ (nodes j).card
    rw [nodes_card j hj]
    exact (card_roots' (E j)).trans_eq (E_degree j)
theorem E_splits (j : ℕ) (hj : 0 < j) : (E j).Splits := by
  rw [splits_iff_card_roots, roots_exact j hj, E_degree]
  exact nodes_card j hj
theorem E_prod (j : ℕ) (hj : 0 < j) (y : ℝ) :
    (E j).eval y = ((nodes j).toList.map (fun z => y - z)).prod := by
  rw [(E_splits j hj).eval_eq_prod_roots_of_monic (E_monic j hj) y,
    roots_exact j hj, ← Finset.coe_toList (nodes j), Multiset.map_coe, Multiset.prod_coe]
theorem factor (j : ℕ) (hj : 0 < j) :
    ∃ a : List ℝ, a.length = j ∧ (∀ x ∈ a, -1 ≤ x ∧ x ≤ 3) ∧
      ∀ y : ℝ, LogSwitch.cycle y (2*j) = y^j * (a.map (fun x => y+1+x)).prod := by
  refine ⟨(nodes j).toList.map (fun z => -1-z), ?_, ?_, ?_⟩
  · rw [List.length_map, Finset.length_toList, nodes_card j hj]
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (show z ∈ nodes j from Finset.mem_toList.mp hz)
    unfold node
    constructor <;> linarith [Real.neg_one_le_cos (angle j k), Real.cos_le_one (angle j k)]
  · intro y
    rw [(cycle_formula j y).1, ← E_eval, E_prod j hj y, List.map_map]
    have he : (fun x : ℝ => y+1+x) ∘ (fun z => -1-z) = (fun z => y-z) := by
      funext z
      simp only [Function.comp_apply]
      ring
    rw [he]
end Coupon.CycleFactors
namespace Coupon.FamilyFactors
open Real
theorem product (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g) :
    ∃ A : List ℝ, A.length = l + g.sum ∧ (∀ a ∈ A, -1 ≤ a ∧ a ≤ 3) ∧
      ∀ y : ℝ, y^l * LogSwitch.coverProduct y g = (A.map (fun a => y+1+a)).prod := by
  induction g generalizing l with
  | nil =>
    refine ⟨List.replicate l (-1), by simp, ?_, ?_⟩
    · intro a ha
      have e := (List.mem_replicate.mp ha).2
      rw [e]
      norm_num
    · intro y
      simp [LogSwitch.coverProduct, List.map_replicate, List.prod_replicate]
  | cons j g ih =>
    obtain ⟨he, hj⟩ := hg j List.mem_cons_self
    obtain ⟨A, la, ra, fa⟩ := CycleFactors.factor (j/2) (by omega)
    obtain ⟨B, lb, rb, fb⟩ := ih (l+j/2) (fun k hk => hg k (List.mem_cons_of_mem j hk))
    refine ⟨A ++ B, ?_, ?_, ?_⟩
    · rw [List.length_append, la, lb, List.sum_cons]
      omega
    · intro a ha
      exact (List.mem_append.mp ha).elim (ra a) (rb a)
    · intro y
      have eq := fa y
      rw [show 2 * (j/2) = j by omega] at eq
      rw [List.map_append, List.prod_append, ← fb, pow_add]
      change y^l * (LogSwitch.cycle y j * LogSwitch.coverProduct y g) = _
      rw [eq]
      ring
theorem log_factors (A : List ℝ) (hr : ∀ a ∈ A, -1 ≤ a ∧ a ≤ 3) (x : ℝ) :
    0 < (A.map (fun a => exp (exp x) + a)).prod ∧
    log (A.map (fun a => exp (exp x) + a)).prod =
      (A.map (fun a => log (exp (exp x) + a))).sum := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have ha : 0 < exp (exp x) + a := by
      linarith [(hr a List.mem_cons_self).1, exp_pos x, add_one_le_exp (exp x)]
    obtain ⟨hp, he⟩ := ih (fun b hb => hr b (List.mem_cons_of_mem a hb))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact ⟨mul_pos ha hp, by rw [Real.log_mul ha.ne' hp.ne', he]⟩
theorem expand (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g) :
    ∃ A : List ℝ, A.length = l + g.sum ∧ (∀ a ∈ A, -1 ≤ a ∧ a ≤ 3) ∧
      ∀ x : ℝ, SaddleFamily.field l g x =
        (A.map (fun a => Real.log (Real.exp (Real.exp x) + a))).sum := by
  obtain ⟨A, la, ra, fa⟩ := product l g hg
  refine ⟨A, la, ra, fun x => ?_⟩
  simp only [SaddleFamily.field, fa, sub_add_cancel]
  exact (log_factors A ra x).2
end Coupon.FamilyFactors
namespace Coupon.UniformSaddle
open Metric Set SaddleFamily DiskEstimates LogConjugate FamilyLog QuantInverse
open scoped ComplexConjugate
noncomputable section
def centers (a : ℝ) (i : Ici a) : ℝ := i.val
def size (a : ℝ) (i : Ici a) : ℝ := 1+i.val
def coef (u : ℝ) (j : ℕ) := (j.factorial:ℝ) * amplitude u * 2 / (1/32 : ℝ)^j
theorem coef_pos {u : ℝ} (hu : 0 < u) (j : ℕ) : 0 < coef u j := by
  unfold coef
  have hp := amp_pos hu
  positivity
theorem majorant {u x H : ℝ} (hu : 0 < u) (hx : u ≤ Real.exp x)
    (hx' : Real.exp x ≤ 2*H) (A : List ℝ) (ha : ∀ a ∈ A, -1 ≤ a ∧ a ≤ 3)
    {n : ℕ} (hn : A.length ≤ n) {z : ℂ} (hz : ‖z-x‖ < 1/32) (j : ℕ) :
    ‖iteratedDeriv j (F A) z‖ ≤ coef u j*n*H := by
  apply (cauchy_bound hu hx A ha hz j).trans
  have p := amp_pos hu
  have q := mul_le_mul (show (A.length:ℝ) ≤ n by exact_mod_cast hn)
    hx' (Real.exp_pos x).le (by positivity)
  have h := mul_le_mul_of_nonneg_left q
    (show 0 ≤ (j.factorial:ℝ) * amplitude u / (1/32 : ℝ)^j by positivity)
  unfold coef
  convert h using 1 <;> ring
theorem unique_real (l : ℕ) (g : List ℕ) (hg : even g) (n : ℕ)
    (hn : 0 < n) (he : 2*l+g.sum=n) (A : List ℝ)
    (ha : ∀ a ∈ A, -1 ≤ a ∧ a ≤ 3)
    (h : ∀ y : ℝ, F A y = (field l g y:ℂ)) :
    InjOn (deriv (F A)) {z | z.im = 0} := by
  have eq (x : ℝ) : deriv (F A) (x:ℂ) = ((deriv (field l g) x:ℝ):ℂ) :=
    restrict_deriv ((hol A ha x).differentiableAt (ball_mem_nhds _ (by norm_num))) h
  intro z hz w hw e
  have ez : z = (z.re:ℂ) := Complex.ext rfl hz
  have ew : w = (w.re:ℂ) := Complex.ext rfl hw
  rw [ez,ew,eq,eq] at e
  have hzw := (real_axis l g hg hn he).2.2.1.injective (Complex.ofReal_injective e)
  exact ez.trans ((congrArg Complex.ofReal hzw).trans ew.symm)
theorem tiny {H δ : ℝ} (hH : 1 ≤ H) (hd : 0 < δ) (hr : δ ≤ 1/64) :
    δ/H ≤ 1/64 := (div_le_self hd.le hH).trans hr
theorem inner {x H δ : ℝ} (hH : 1 ≤ H) (hd : 0 < δ) (hr : δ ≤ 1/64)
    {z : ℂ} (hz : z ∈ ball (x:ℂ) (δ/H)) : ‖z-x‖ < 1/32 := by
  rw [mem_ball,dist_eq_norm] at hz
  linarith [tiny hH hd hr]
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
    ∃ Z, Estimates a u c δ n A x Z := by
  have small (i : Ici a) (z : ℂ) (hz : z ∈ ball (x i:ℂ) (δ/size a i)) :
      ‖z-(x i:ℂ)‖ < 1/16 := by linarith [inner (sz i) hd hr hz]
  have H (i : Ici a) : DifferentiableOn ℂ (F A) (ball (x i:ℂ) (δ/size a i)) :=
    (hol A ha (x i)).mono fun z hz => by rw [mem_ball,dist_eq_norm]; exact small i z hz
  have up (i : Ici a) (z : ℂ) (hz : z ∈ ball (x i:ℂ) (δ/size a i)) :
      ‖deriv (deriv (deriv (F A))) z‖ ≤ coef u 3*n*size a i := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
      majorant hu (ht i).1 (ht i).2 A ha hl (inner (sz i) hd hr hz) 3
  obtain ⟨Z,han,q⟩ := saddle_tube (F A) (centers a) x (size a) (n := (n:ℝ))
    (by positivity) sz hd hc (coef_pos hu 3).le hs (by simpa using eq) H lo up
    (fun i z hz => deriv_conj A ha _ z (small i z hz)) inj
  refine ⟨Z,han,fun i => ⟨sz i,(ht i).1,(ht i).2,(q i).1,?_⟩⟩
  intro α hα
  obtain ⟨m,e,d,h₁,h₂,f,h₃,_⟩ := (q i).2 α hα
  refine ⟨m,by simpa using e,?_,h₁,h₂,by simpa using f,h₃,?_⟩
  · simpa using d
  · simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
      majorant hu (ht i).1 (ht i).2 A ha hl (inner (sz i) hd hr m) 2
theorem uniform {a : ℝ} (ha : 1/2 < a) :
    ∃ u c δ : ℝ, 0 < u ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1/64 ∧ 2 * coef u 3 * δ ≤ c ∧
    ∀ (l : ℕ) (g : List ℕ), even g → ∀ n : ℕ, 0 < n → 2*l + g.sum = n →
    ∃ (A : List ℝ) (x : Ici a → ℝ) (Z : ℂ → ℂ),
      A.length = n-l ∧ (∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) ∧
      (∀ y : ℝ, y^l * LogSwitch.coverProduct y g = (A.map (fun j => y+1+j)).prod) ∧
      (∀ y : ℝ, F A y = (field l g y:ℂ)) ∧
      (∀ i, deriv (field l g) (x i) = n * centers a i ∧
        u * size a i ≤ Real.exp (x i)) ∧
      Estimates a u c δ n A x Z := by
  obtain ⟨u,c,hu,hc,main⟩ := real_uniform ha
  let δ := min (1/64 : ℝ) (c/(2*coef u 3))
  have hp := coef_pos hu 3
  have hd : 0 < δ := by unfold δ; positivity
  have hr : δ ≤ 1/64 := min_le_left _ _
  have hs : 2 * coef u 3 * δ ≤ c :=
    (le_div_iff₀' (by positivity : 0 < 2 * coef u 3)).mp (min_le_right _ _)
  refine ⟨u,c,δ,hu,hc,hd,hr,hs,?_⟩
  intro l g hg n hn he
  obtain ⟨A,hL,hw,p⟩ := FamilyFactors.product l g hg
  have agree (y : ℝ) : F A y = (field l g y:ℂ) := by
    rw [real_val A hw y]
    simp only [field, p, sub_add_cancel]
    rw [(FamilyFactors.log_factors A hw y).2]
  have sz (i : Ici a) : 1 ≤ size a i := by
    unfold size
    linarith [show a ≤ (i:ℝ) from i.property]
  have h (i : Ici a) := main l g hg n hn he (centers a i) i.property
  choose x eq using fun i : Ici a => (h i).1.exists
  have est (i : Ici a) := (h i).2 (x i) (eq i)
  have ht (i : Ici a) : u ≤ Real.exp (x i) ∧ Real.exp (x i) ≤ 2*size a i := by
    refine ⟨(le_mul_of_one_le_right hu.le (sz i)).trans (est i).1,?_⟩
    exact (est i).2.1.trans (by unfold centers size; linarith)
  have ctr (i : Ici a) : deriv (F A) (x i) = (n:ℂ)*(centers a i:ℂ) := by
    rw [restrict_deriv ((hol A hw (x i)).differentiableAt (ball_mem_nhds _ (by norm_num)))
      agree, eq i]
    push_cast
    rfl
  have lo (i : Ici a) : c*n*size a i ≤ (deriv (deriv (F A)) (x i)).re := by
    rw [restrict_second (hol A hw) agree,Complex.ofReal_re]
    exact (est i).2.2
  obtain ⟨Z,hZ⟩ := estimates hu hc hd hr hs hn A hw (by omega) x ht sz ctr lo
    (unique_real l g hg n hn he A hw agree)
  exact ⟨A,x,Z,by omega,hw,p,agree,fun i => ⟨eq i,(est i).1⟩,hZ⟩
end
end Coupon.UniformSaddle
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
    HasDerivAt (fun z => ∫ θ in a..b, F z θ) (∫ θ in a..b, D α θ) α := by
  obtain ⟨ρ,hρ,sub⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hα)
  have k : IsCompact (closedBall α ρ ×ˢ [[a,b]]) :=
    (isCompact_closedBall α ρ).prod isCompact_uIcc
  have hk : closedBall α ρ ×ˢ [[a,b]] ⊆ U ×ˢ (univ : Set ℝ) :=
    fun _ hx => ⟨sub hx.1,mem_univ _⟩
  obtain ⟨C,hC⟩ := k.exists_bound_of_continuousOn (hD.mono hk)
  have cF (z : ℂ) (hz : z ∈ U) : Continuous (F z) :=
    continuousOn_univ.mp (hF.uncurry_left z hz)
  have cD : Continuous (D α) := continuousOn_univ.mp (hD.uncurry_left α hα)
  apply intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => C) (F' := D) (closedBall_mem_nhds α hρ)
  · filter_upwards [hU.mem_nhds hα] with z hz
    exact (cF z hz).aestronglyMeasurable
  · exact (cF α hα).intervalIntegrable _ _
  · exact cD.aestronglyMeasurable
  · exact Eventually.of_forall fun θ hθ z hz => hC (z,θ) ⟨hz, uIoc_subset_uIcc hθ⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun θ _ z hz => hd z (sub hz) θ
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
    HasDerivAt (fun z => phase n z θ) (phase n α θ * (-(n:ℂ)*((θ:ℂ)*I))) α := by
  have h := ((((hasDerivAt_id' α).const_mul (n:ℂ)).neg).mul_const ((θ:ℂ)*I)).cexp
  rw [mul_one] at h
  exact h
theorem integrand_deriv (hB : Differentiable ℂ B) (hP : Differentiable ℂ P)
    {α : ℂ} (ht : DifferentiableAt ℂ t α) (nz : B (t α) ≠ 0) (n : ℕ) (θ : ℝ) :
    HasDerivAt (fun z => integrand B P t n z θ) (integrandDeriv B P t n α θ) α := by
  have num := (hP _).hasDerivAt.comp α (ht.hasDerivAt.mul_const (rotation θ))
  have den := (hB _).hasDerivAt.comp α ht.hasDerivAt
  exact (num.div den nz).mul (phase_deriv n α θ)
theorem joint_continuity (hU : IsOpen U) (hB : Differentiable ℂ B) (hP : Differentiable ℂ P)
    (ht : DifferentiableOn ℂ t U) (nz : ∀ α ∈ U, B (t α) ≠ 0) (n : ℕ) :
    ContinuousOn (Function.uncurry (integrand B P t n)) (U ×ˢ univ) ∧
    ContinuousOn (Function.uncurry (integrandDeriv B P t n)) (U ×ˢ univ) := by
  let V := U ×ˢ (univ : Set ℝ)
  have tm : MapsTo (Prod.fst : ℂ × ℝ → ℂ) V U := fun _ hp => hp.1
  have ct : ContinuousOn (fun p : ℂ × ℝ => t p.1) V :=
    ht.continuousOn.comp continuous_fst.continuousOn tm
  have dt : ContinuousOn (fun p : ℂ × ℝ => deriv t p.1) V :=
    (ht.deriv hU).continuousOn.comp continuous_fst.continuousOn tm
  have rot : ContinuousOn (fun p : ℂ × ℝ => rotation p.2) V := by
    unfold rotation
    fun_prop
  have ph : ContinuousOn (fun p : ℂ × ℝ => phase n p.1 p.2) V := by
    unfold phase
    fun_prop
  have cb := hB.continuous.comp_continuousOn ct
  have db := hB.deriv.continuous.comp_continuousOn ct
  have cp := hP.continuous.comp_continuousOn (ct.mul rot)
  have dp := hP.deriv.continuous.comp_continuousOn (ct.mul rot)
  have hn (p : ℂ × ℝ) (hp : p ∈ V) : B (t p.1) ≠ 0 := nz _ hp.1
  have q := cp.div cb hn
  have dph : ContinuousOn (fun p : ℂ × ℝ => -(n:ℂ)*((p.2:ℂ)*I)) V := by fun_prop
  exact ⟨q.mul ph,
    (((((dp.mul (dt.mul rot)).mul cb).sub (cp.mul (db.mul dt))).div
      (cb.pow 2) (fun p hp => pow_ne_zero _ (hn p hp))).mul ph).add (q.mul (ph.mul dph))⟩
theorem contour_deriv (hU : IsOpen U) (hB : Differentiable ℂ B) (hP : Differentiable ℂ P)
    (ht : DifferentiableOn ℂ t U) (nz : ∀ α ∈ U, B (t α) ≠ 0) (n : ℕ)
    {α : ℂ} (hα : α ∈ U) :
    HasDerivAt (fun z => ∫ θ in -π..π, integrand B P t n z θ)
      (∫ θ in -π..π, integrandDeriv B P t n α θ) α := by
  obtain ⟨hF,hD⟩ := joint_continuity hU hB hP ht nz n
  exact (integral_hasDerivAt hU hF hD (fun z hz =>
    integrand_deriv hB hP ((ht z hz).differentiableAt (hU.mem_nhds hz)) (nz z hz) n)
    (-π) π hα).2
theorem IB_deriv (hU : IsOpen U) (hB : Differentiable ℂ B) (hP : Differentiable ℂ P)
    (ht : DifferentiableOn ℂ t U) (nz : ∀ α ∈ U, B (t α) ≠ 0) (n : ℕ)
    {α : ℂ} (hα : α ∈ U) :
    HasDerivAt (IB B P n t)
      (1 / (2 * (π : ℂ)) * ∫ θ in -π..π, integrandDeriv B P t n α θ) α :=
  (contour_deriv hU hB hP ht nz n hα).const_mul _
theorem contour_analytic (hU : IsOpen U) (hB : Differentiable ℂ B) (hP : Differentiable ℂ P)
    (ht : DifferentiableOn ℂ t U) (nz : ∀ α ∈ U, B (t α) ≠ 0) (n : ℕ) :
    AnalyticOnNhd ℂ (fun α : ℂ => ∫ θ : ℝ in -π..π,
      P (t α * Complex.exp (I * (θ:ℂ))) / B (t α) *
        Complex.exp (-I * (n:ℂ) * α * (θ:ℂ))) U := by
  have same (α : ℂ) (θ : ℝ) :
      P (t α * Complex.exp (I * (θ:ℂ))) / B (t α) *
        Complex.exp (-I * (n:ℂ) * α * (θ:ℂ)) = integrand B P t n α θ := by
    rw [integrand, phase, rotation, mul_comm I (θ:ℂ),
      show -I * (n:ℂ) * α * (θ:ℂ) = -((n:ℂ)*α)*((θ:ℂ)*I) by ring]
  simp only [same]
  apply DifferentiableOn.analyticOnNhd _ hU
  exact fun _ hα => (contour_deriv hU hB hP ht nz n hα).differentiableAt.differentiableWithinAt
theorem IB_analytic (hU : IsOpen U) (hB : Differentiable ℂ B) (hP : Differentiable ℂ P)
    (ht : DifferentiableOn ℂ t U) (nz : ∀ α ∈ U, B (t α) ≠ 0) (n : ℕ) :
    AnalyticOnNhd ℂ (IB B P n t) U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  exact fun _ hα => (IB_deriv hU hB hP ht nz n hα).differentiableAt.differentiableWithinAt
theorem IB_real (B P : ℂ → ℂ) (n : ℕ) {α r : ℝ} (hr : t (α:ℂ) = (r:ℂ)) :
    IB B P n t (α:ℂ) = ExactInterpolation.IB B P n α r := by
  simp only [IB, ExactInterpolation.IB, integrand, rotation, phase, hr,
    Complex.ofReal_mul, Complex.ofReal_natCast]
theorem IB_extract (B : ℂ → ℂ) (hP : Differentiable ℂ P) (n d : ℕ)
    {α r : ℝ} (hd : (n:ℝ) * α = d) (hr : 0 < r) (ht : t (α:ℂ) = (r:ℂ))
    (nz : B (r:ℂ) ≠ 0) :
    IB B P n t (α:ℂ) = (r:ℂ)^d * ExactInterpolation.coeff P d / B (r:ℂ) := by
  rw [IB_real _ _ _ ht]
  exact ExactInterpolation.extract B P hP n d hd hr nz
theorem IB_ratio (hB : Differentiable ℂ B) (hP : Differentiable ℂ P) (n d : ℕ)
    {α r : ℝ} (hd : (n:ℝ) * α = d) (hr : 0 < r) (ht : t (α:ℂ) = (r:ℂ))
    (nz : B (r:ℂ) ≠ 0) (hc : ExactInterpolation.coeff B d ≠ 0) :
    IB B P n t (α:ℂ) / IB B B n t (α:ℂ) =
      ExactInterpolation.coeff P d / ExactInterpolation.coeff B d := by
  rw [IB_real _ _ _ ht, IB_real _ _ _ ht]
  exact ExactInterpolation.ratio B P hB hP n d hd hr nz hc
theorem saddle_IB {Z : ℂ → ℂ} (hU : IsOpen U)
    (hB : Differentiable ℂ B) (hP : Differentiable ℂ P)
    (hZ : AnalyticOnNhd ℂ Z U)
    (nz : ∀ α ∈ U, B (Complex.exp (Z α)) ≠ 0) (n : ℕ) :
    AnalyticOnNhd ℂ (IB B P n (fun α => Complex.exp (Z α))) U :=
  IB_analytic hU hB hP hZ.cexp.differentiableOn nz n
open scoped ComplexConjugate
theorem IB_conj (hB : ∀ z, B (conj z) = conj (B z)) (hP : ∀ z, P (conj z) = conj (P z))
    (hc : Continuous P) (n : ℕ) {α r : ℝ} (ht : t (α:ℂ) = (r:ℂ)) :
    conj (IB B P n t (α:ℂ)) = IB B P n t (α:ℂ) := by
  have c : Continuous (integrand B P t n (α:ℂ)) := by
    unfold integrand rotation phase
    fun_prop
  have e (θ : ℝ) : conj (integrand B P t n (α:ℂ) θ) = integrand B P t n (α:ℂ) (-θ) := by
    simp only [integrand, rotation, phase, ht, map_mul, map_div₀, ← hB, ← hP,
      ← Complex.exp_conj, map_neg, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg, map_natCast]
    ring_nf
  have int := (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm
    (c.intervalIntegrable (μ := volume) (-π) π)
  change (∫ θ in -π..π, conj (integrand B P t n (α:ℂ) θ)) =
    conj (∫ θ in -π..π, integrand B P t n (α:ℂ) θ) at int
  rw [IB, map_mul, ← int]
  simp only [e, intervalIntegral.integral_comp_neg, neg_neg, map_div₀, map_one, map_mul,
    map_ofNat, Complex.conj_ofReal]
theorem slit_of_relative {v q : ℂ} (hq : 0 ≤ q.re) (error : ‖v*q-1‖ < 1) :
    v ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : v.im = 0
  · left
    have low := (abs_lt.mp ((Complex.abs_re_le_norm (v*q-1)).trans_lt error)).1
    rw [Complex.sub_re, Complex.mul_re, h, zero_mul, sub_zero, Complex.one_re] at low
    by_contra! hv
    linarith [mul_nonpos_of_nonpos_of_nonneg hv hq]
  · exact Or.inr h
theorem positive_of_relative (hB : ∀ z, B (conj z) = conj (B z)) (hc : Continuous B)
    (n : ℕ) {α r : ℝ} (ht : t (α:ℂ) = (r:ℂ))
    {q : ℂ} (hq : 0 ≤ q.re) (error : ‖IB B B n t (α:ℂ)*q-1‖ < 1) :
    0 < (IB B B n t (α:ℂ)).re := by
  exact (Complex.mem_slitPlane_iff.mp (slit_of_relative hq error)).resolve_right
    (not_not.mpr (Complex.conj_eq_iff_im.mp (IB_conj hB hB hc n ht)))
def principalRoot (v : ℂ) : ℂ := v ^ ((1:ℂ)/2)
theorem root_sq (v : ℂ) : principalRoot v ^ 2 = v := by
  rw [principalRoot, ← Complex.cpow_mul_nat]
  norm_num
theorem root_nonneg (v : ℂ) : 0 ≤ (principalRoot v).re := by
  unfold principalRoot
  by_cases h : v = 0
  · rw [h, Complex.zero_cpow (by norm_num : (1:ℂ)/2 ≠ 0), Complex.zero_re]
  rw [Complex.cpow_def_of_ne_zero h, mul_one_div, Complex.exp_re,
    Complex.div_ofNat_im, Complex.log_im]
  exact mul_nonneg (Real.exp_pos _).le
    (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [Complex.neg_pi_lt_arg v]) (by linarith [Complex.arg_le_pi v]))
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
      IB B B n (Complex.exp ∘ Z) α) U := by
  have nz (α : ℂ) (hα : α ∈ U) : B (Complex.exp (Z α)) ≠ 0 := by
    rw [← branch α hα]
    exact Complex.exp_ne_zero _
  have num := saddle_IB hU hB hP hZ nz n
  have den := saddle_IB hU hB hB hZ nz n
  have cut (α : ℂ) (hα : α ∈ U) : IB B B n (Complex.exp ∘ Z) α ∈ Complex.slitPlane :=
    slit_of_relative (root_nonneg _) (error α hα)
  refine ⟨num, ?_, num.div den (fun α hα => Complex.slitPlane_ne_zero (cut α hα))⟩
  apply DifferentiableOn.analyticOnNhd _ hU
  intro α hα
  have e₁ := ((hψ α hα).comp (hZ α hα)).differentiableAt
  have e₂ := (((hasDerivAt_id' α).const_mul (n:ℂ)).mul
    (hZ α hα).differentiableAt.hasDerivAt).differentiableAt
  have e₃ := (Complex.differentiableAt_log (cut α hα)).comp α (den α hα).differentiableAt
  exact ((e₁.sub e₂).add e₃).differentiableWithinAt
theorem saddle_radius_real {α z : ℝ} (hz : Z (α:ℂ) = (z:ℂ)) :
    (Complex.exp ∘ Z) (α:ℂ) = (Real.exp z:ℂ) := by
  rw [Function.comp_apply, hz, Complex.ofReal_exp]
theorem LB_real (hB : Differentiable ℂ B)
    (symm : ∀ z, B (conj z) = conj (B z)) (n : ℕ) {α z : ℝ}
    (hz : Z (α:ℂ) = (z:ℂ)) (hb : ψ (z:ℂ) = (ExactInterpolation.psi B z : ℂ))
    (error : ‖IB B B n (Complex.exp ∘ Z) (α:ℂ) * gaussian ψ Z (α:ℂ) - 1‖ < 1) :
    LB B ψ Z n (α:ℂ) = (ExactInterpolation.LB B n α z : ℂ) := by
  have ht := saddle_radius_real hz
  have pos := positive_of_relative symm hB.continuous n ht (root_nonneg _) error
  have e := Complex.conj_eq_iff_re.mp (IB_conj symm symm hB.continuous n ht)
  rw [LB, ExactInterpolation.LB, hz, hb, ← IB_real B B n ht, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_log pos.le, e]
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
      ExactInterpolation.coeff P d / ExactInterpolation.coeff B d := by
  have ht := saddle_radius_real hz
  have pos := positive_of_relative symm hB.continuous n ht (root_nonneg _) error
  have e := Complex.conj_eq_iff_re.mp (IB_conj symm symm hB.continuous n ht)
  have eq := (IB_real B B n ht).symm.trans e.symm
  obtain ⟨cpos,cim,log_eq,ratio⟩ :=
    ExactInterpolation.interpolation_from_integral B P hB hP n d hn hb pos eb eq
  refine ⟨cpos,cim,?_,?_⟩
  · rw [LB_real hB symm n hz branch error, log_eq]
  · rw [IB_real B P n ht, IB_real B B n ht]
    exact ratio
end
end Coupon.ContourAnalytic
namespace Coupon.SaddleArcs
open Metric Set QuantInverse UniformSaddle LogConjugate ContourAnalytic
open scoped Interval
noncomputable section
def B (A : List ℝ) (w : ℂ) := (A.map fun a : ℝ => Complex.exp w + (a:ℂ)).prod
theorem entire (A : List ℝ) : Differentiable ℂ (B A) := by
  induction A with
  | nil => exact differentiable_const (1:ℂ)
  | cons j A ih =>
    have e : B (j::A) = fun w => (Complex.exp w + (j:ℂ))*B A w := by
      funext w
      simp [B]
    rw [e]
    exact (Complex.differentiable_exp.add_const _).mul ih
theorem exponential (A : List ℝ) (hA : ∀ a ∈ A, -1 ≤ a ∧ a ≤ 3) (x : ℝ) {z : ℂ}
    (hz : ‖z-(x:ℂ)‖ < 1/16) : B A (Complex.exp z) = Complex.exp (F A z) :=
  (exp_F A hA x z hz).symm
theorem analytic {a u c δ : ℝ} (hd : 0 < δ) (hr : δ ≤ 1/64) {n : ℕ}
    {A : List ℝ} (hA : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3)
    {x : Ici a → ℝ} {Z : ℂ → ℂ} (h : Estimates a u c δ n A x Z)
    {P : ℂ → ℂ} (hP : Differentiable ℂ P) :
    AnalyticOnNhd ℂ (IB (B A) P n (fun α => Complex.exp (Z α))) (tube (centers a) (δ*c/2)) := by
  apply saddle_IB (tube_open _ _) (entire A) hP h.1
  intro α hα
  obtain ⟨i,hi⟩ := mem_iUnion.mp hα
  obtain ⟨s,_,_,_,q⟩ := h.2 i
  have b := inner s hd hr (q α hi).1
  rw [exponential A hA (x i) (by linarith)]
  exact Complex.exp_ne_zero _
theorem near {x : ℝ} {z w : ℂ} (hz : ‖z-(x:ℂ)‖ < 1/64)
    (hw : w ∈ ball z (1/64)) : ‖w-(x:ℂ)‖ < 1/32 := by
  rw [mem_ball,dist_eq_norm] at hw
  have h := dist_triangle w z (x:ℂ)
  simp only [dist_eq_norm] at h
  linarith
theorem exact_phase (A : List ℝ) (hA : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3)
    {x : ℝ} {n : ℕ} {Z : ℂ → ℂ} {α : ℂ} (hz : ‖Z α-(x:ℂ)‖ < 1/64)
    (eq : deriv (F A) (Z α) = (n:ℂ)*α) (θ : ℝ) (ht : |θ| < 1/64) :
    integrand (B A) (B A) (fun β => Complex.exp (Z β)) n α θ =
    Complex.exp (CubicTaylor.phase (F A) (Z α) θ) := by
  have hw : Z α + Complex.I * θ ∈ ball (Z α) (1/64) := by
    simpa [mem_ball,dist_eq_norm,norm_mul] using ht
  have w := near hz hw
  simp only [integrand, rotation, phase, CubicTaylor.phase, eq]
  rw [mul_comm (θ:ℂ) Complex.I, ← Complex.exp_add, exponential A hA x (by linarith),
      exponential A hA x (by linarith), ← Complex.exp_sub, ← Complex.exp_add]
  congr 1
  ring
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
      1 / (Real.pi*D*(c/2)*R) * Real.exp (-((c/2)*R)*D^2/2) := by
  intro D R
  obtain ⟨s,hx,hx',_,q⟩ := h.2 i
  obtain ⟨m,eq,_,_,_,_,lo,_⟩ := q α hα
  have hH : 0 < size a i := by linarith
  have hp := coef_pos hu 3
  have dp : 0 < D := by unfold D; positivity
  have dr : D < 1/64 := by unfold D; linarith [tiny s hd hr]
  have hZ : ‖Z α-(x i:ℂ)‖ < 1/64 := by
    rw [mem_ball,dist_eq_norm] at m
    exact lt_of_lt_of_le m (tiny s hd hr)
  have hf : DifferentiableOn ℂ (F A) (ball (Z α) (1/64)) := by
    apply (hol A hA (x i)).mono
    intro w hw
    rw [mem_ball,dist_eq_norm]
    linarith [near hZ hw]
  have sub : closedBall (Z α) D ⊆ ball (Z α) (1/64) := closedBall_subset_ball dr
  have third (w : ℂ) (hw : w ∈ closedBall (Z α) D) :
      ‖deriv (deriv (deriv (F A))) w‖ ≤ coef u 3*R := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero,mul_assoc,R] using
      majorant hu hx hx' A hA hl (near hZ (sub hw)) 3
  have sm : coef u 3 * D ≤ c/2/4 := by
    have qd := mul_le_mul_of_nonneg_left (div_le_self hd.le s) hp.le
    unfold D
    linarith
  have low : c/2*R ≤ (deriv (deriv (F A)) (Z α)).re := by unfold R; linarith
  have e : (∫ θ in -D..D, integrand (B A) (B A) (fun β => Complex.exp (Z β)) n α θ) =
      (∫ θ in -D..D, Complex.exp (CubicTaylor.phase (F A) (Z α) θ)) := by
    apply intervalIntegral.integral_congr
    intro θ ht
    rw [uIcc_of_le (by linarith : -D ≤ D)] at ht
    exact exact_phase A hA hZ eq θ ((abs_le.mpr ht).trans_lt dr)
  rw [e]
  exact GaussianTail.central_arc hf (half_pos hc) hp.le (by unfold R; positivity) dp dr low sm third
end
end Coupon.SaddleArcs
namespace Coupon.SaddleDecay
open Set Metric Filter UniformSaddle LogConjugate FamilyLog SaddleArcs
open scoped Topology
noncomputable section
def K (u : ℝ) := ((floorD u)⁻¹ * 3 * Real.exp 1) / radius u
def error (u H : ℝ) := K u * (2*H) * Real.exp (-(u/2*H))
theorem limit {u : ℝ} (hu : 0 < u) : Tendsto (error u) atTop (𝓝 0) := by
  have h : Tendsto (fun H : ℝ => u/2*H) atTop atTop :=
    tendsto_id.const_mul_atTop (half_pos hu)
  have b := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h).const_mul (4*K u/u)
  rw [mul_zero] at b
  apply b.congr
  intro H
  simp only [Function.comp_apply, pow_one, error]
  field_simp
  ring
theorem radius_control {u H x : ℝ} (hu : 0 < u) (hH : 1 ≤ H)
    (hx : u*H ≤ Real.exp x) (hx' : Real.exp x ≤ 2*H)
    {A : List ℝ} (hA : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) (hp : 0 < A.length)
    {n : ℕ} {α z : ℂ} (hz : ‖z-(x:ℂ)‖ < 1/32) (eq : deriv (F A) z = (n:ℂ)*α) :
    u/2*H ≤ (Complex.exp z).re ∧ u/2*H ≤ Real.exp z.re ∧
    ‖Complex.exp z - (n:ℂ)*α/A.length‖ ≤ error u H := by
  have hr : u/2*H ≤ (Complex.exp z).re := by
    linarith [(AtomStrip.exp_parts x z (by linarith)).1, Real.exp_pos x]
  refine ⟨hr,hr.trans (by rw [← Complex.norm_exp]; exact Complex.re_le_norm _),?_⟩
  have he := asymptotic hu ((le_mul_of_one_le_right hu.le hH).trans hx) A hA hz 1
  rw [iteratedDeriv_succ,iteratedDeriv_zero,eq, Nat.factorial_one,Nat.cast_one,one_mul,
      pow_one,pow_one] at he
  have hn : 0 < (A.length:ℝ) := by exact_mod_cast hp
  have hne : (A.length:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hK : 0 ≤ K u := by
    have d := floor_pos hu
    have r := radius_pos hu
    unfold K
    positivity
  apply le_of_mul_le_mul_left _ hn
  rw [← Complex.norm_natCast A.length, ← norm_mul, mul_sub, mul_div_cancel₀ _ hne, norm_sub_rev]
  apply he.trans
  rw [Complex.norm_natCast]
  change K u * A.length * Real.exp x * _ ≤ _
  calc
    _ ≤ K u * A.length * (2*H) * Real.exp (-(u/2*H)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hx' (by positivity))
        (Real.exp_le_exp.mpr (neg_le_neg hr)) (Real.exp_pos _).le (by positivity)
    _ = _ := by unfold error; ring
theorem projections {x : ℝ} {z : ℂ} (hz : ‖z-(x:ℂ)‖ < 1/64) :
    ‖(z.re:ℂ)-(x:ℂ)‖ < 1/64 ∧ |z.im| < 1/64 := by
  constructor
  · rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    simpa using (Complex.abs_re_le_norm (z-(x:ℂ))).trans_lt hz
  · simpa using (Complex.abs_im_le_norm (z-(x:ℂ))).trans_lt hz
theorem log_loss {u H x : ℝ} (hu : 0 < u) (hx : u ≤ Real.exp x) (hx' : Real.exp x ≤ 2*H)
    {A : List ℝ} (hA : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) {n : ℕ} (hl : A.length ≤ n)
    {z : ℂ} (hz : ‖z-(x:ℂ)‖ < 1/64) :
    |(F A z).re - (F A z.re).re| ≤ coef u 2 * n * H * |z.im|^2 := by
  obtain ⟨hr,hi⟩ := projections hz
  have ht : ‖(z.im:ℂ)*Complex.I‖ < 1/64 := by simpa [norm_mul] using hi
  have hf : DifferentiableOn ℂ (F A) (ball (z.re:ℂ) (1/64)) :=
    (hol A hA z.re).mono (ball_subset_ball (by norm_num))
  have up (w : ℂ) (hw : w ∈ segment ℝ (z.re:ℂ) (z.re + (z.im:ℂ)*Complex.I)) :
      ‖deriv (deriv (F A)) w‖ ≤ coef u 2*n*H := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
      majorant hu hx hx' A hA hl (near hr (CubicTaylor.segment_ball ht hw)) 2
  have b := (Complex.abs_re_le_norm _).trans (CubicTaylor.second_ball hf ht up)
  have d := congrArg Complex.im (deriv_conj A hA z.re z.re (by simp))
  simp only [Complex.conj_ofReal,Complex.conj_im] at d
  have dz : (deriv (F A) z.re).im = 0 := by linarith
  rw [Complex.re_add_im] at b
  simpa [Complex.mul_re,Complex.mul_im,dz,norm_mul] using b
def cost (u c : ℝ) := coef u 2 * 4 / c^2
theorem denominator {u H x c ε : ℝ} (hu : 0 < u) (hc : 0 < c) (hH : 0 < H)
    (hx : u ≤ Real.exp x) (hx' : Real.exp x ≤ 2*H)
    {A : List ℝ} (hA : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) {n : ℕ} (hl : A.length ≤ n)
    {z : ℂ} (hz : ‖z-(x:ℂ)‖ < 1/64) (hi : |z.im| ≤ 2*ε/(c*H)) :
    B A (Complex.exp z) ≠ 0 ∧
    ‖B A (Real.exp z.re)‖ ≤ ‖B A (Complex.exp z)‖ * Real.exp (n*cost u c*ε^2/H) := by
  have hr := (projections hz).1
  rw [Complex.ofReal_exp,exponential A hA x (by linarith),exponential A hA x (by linarith)]
  refine ⟨Complex.exp_ne_zero _,?_⟩
  rw [Complex.norm_exp,Complex.norm_exp,← Real.exp_add,Real.exp_le_exp]
  have l := log_loss hu hx hx' hA hl hz
  have pp := coef_pos hu 2
  have t : coef u 2 * n * H * |z.im|^2 ≤ n * cost u c * ε^2 / H := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hi 2)
      (show 0 ≤ coef u 2 * n * H by positivity)).trans_eq
    unfold cost
    field_simp
    ring
  linarith [(abs_le.mp l).1]
open Real
theorem angle {θ v : ℝ} (ht : |θ| ≤ π) (hv : |v| ≤ |θ|/2) :
    ∃ φ : ℝ, |θ|/2 ≤ |φ| ∧ |φ| ≤ π ∧
    Complex.exp ((v:ℂ)*Complex.I) * Complex.exp ((θ:ℂ)*Complex.I) =
      Complex.exp ((φ:ℂ)*Complex.I) := by
  rw [← Complex.exp_add, ← add_mul]
  have h : |v+θ| ≤ |v| + |θ| := abs_add_le _ _
  by_cases hh : v+θ > π
  · refine ⟨v+θ-2*π,?_,?_,?_⟩
    · linarith [le_abs_self (v+θ),neg_le_abs (v+θ-2*π)]
    · rw [abs_le]; constructor <;> linarith [le_abs_self (v+θ)]
    · push_cast
      rw [sub_mul]
      exact (Complex.exp_periodic.sub_eq _).symm
  by_cases hl : v+θ < -π
  · refine ⟨v+θ+2*π,?_,?_,?_⟩
    · linarith [neg_le_abs (v+θ),le_abs_self (v+θ+2*π)]
    · rw [abs_le]; constructor <;> linarith [neg_le_abs (v+θ)]
    · push_cast
      rw [add_mul _ (2 * (π:ℂ))]
      exact (Complex.exp_periodic _).symm
  refine ⟨v+θ,?_,abs_le.mpr ⟨le_of_not_gt hl,le_of_not_gt hh⟩,by push_cast; rfl⟩
  have q : |θ| ≤ |v+θ| + |v| := by simpa using abs_sub_le (v+θ) 0 v
  linarith
theorem rotated {θ : ℝ} {z : ℂ} (ht : |θ| ≤ π) (hv : |z.im| ≤ |θ|/2) :
    ∃ φ : ℝ, |θ|/2 ≤ |φ| ∧ |φ| ≤ π ∧
    Complex.exp z * ContourAnalytic.rotation θ = ArcBound.ray (Real.exp z.re) φ := by
  obtain ⟨φ,h₁,h₂,h₃⟩ := angle ht hv
  refine ⟨φ,h₁,h₂,?_⟩
  unfold ArcBound.ray ContourAnalytic.rotation
  rw [Complex.ofReal_exp,← h₃, ← mul_assoc,← Complex.exp_add (z.re:ℂ),Complex.re_add_im]
theorem im_control {H c δ ε θ v : ℝ} (hH : 0 < H) (hc : 0 < c)
    (hθ : δ ≤ H*|θ|) (he : ε ≤ c*δ/4) (hv : |v| ≤ 2*ε/(c*H)) :
    |v| ≤ |θ|/2 := by
  apply hv.trans
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hθ hc.le]
set_option maxHeartbeats 800000 in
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
      Real.exp (-(2*(m:ℝ))*((u/2)/(8*π^2))*H*θ^2/2) := by
  have h : 0 < H := by linarith
  obtain ⟨φ,htφ,hφ,e⟩ := rotated ht' (im_control h hc ht h₀ hi)
  obtain ⟨hn,den⟩ := denominator hu hc h ((le_mul_of_one_le_right hu.le hH).trans hx)
    hx' hA hl hz hi
  have hR : u/2*H ≤ Real.exp z.re := by
    rw [← Complex.norm_exp]
    apply le_trans _ (Complex.re_le_norm _)
    linarith [(AtomStrip.exp_parts x z (by linarith)).1, Real.exp_pos x]
  have nz : 0 < ‖B A (Real.exp z.re)‖ := by
    have hr := (projections hz).1
    rw [Complex.ofReal_exp,exponential A hA x (by linarith)]
    exact norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have ph : ContourAnalytic.phase (2*m) α θ =
      Complex.exp (-Complex.I * (2*(m:ℂ)) * α * θ) := by
    unfold ContourAnalytic.phase
    push_cast
    congr 1
    ring
  rw [ph,e]
  rw [Nat.cast_mul, Nat.cast_ofNat] at den
  exact ArcBound.outer_arc (α := α) (θ := θ) (k := cost u c) (ε := ε) h (half_pos hu) hR htφ hφ m s p hp hm nz hn den hd ht ha h₁ h₂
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
    B A = sumExp s p := by
  have en : Differentiable ℂ (sumExp s p) := by
    unfold sumExp
    fun_prop
  have real (t : ℝ) : B A t = sumExp s p t := by
    have q := congrArg Complex.ofReal (e (Real.exp t - 1))
    have c (L : List ℝ) :
        ((L.map (fun a => Real.exp t + a)).prod:ℂ) = B L t := by
      induction L with
      | nil => simp [B]
      | cons a L ih => simpa [B,Complex.ofReal_exp] using congrArg (fun w : ℂ => (Complex.exp t+a)*w) ih
    simpa [sumExp,Complex.ofReal_exp,c] using q
  apply AnalyticOnNhd.eq_of_frequently_eq (z₀ := ((0:ℝ):ℂ))
    ((entire A).differentiableOn.analyticOnNhd isOpen_univ)
    (en.differentiableOn.analyticOnNhd isOpen_univ)
  by_contra hn
  have hm : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] ((0:ℝ):ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun t ht => by simpa using ht
  obtain ⟨t,h⟩ := (hm.eventually (not_frequently.mp hn)).exists
  exact h (real t)
theorem poly (P : SaddleReal.Data) :
    ∃ (s : Finset ℕ) (p : ℕ → ℝ), (∀ j ∈ s, 0 ≤ p j) ∧ (∀ j ∈ s, P.m ≤ j) ∧
      ∀ y : ℝ, SaddleReal.Q P y = ∑ j ∈ s, p j * y^j := by
  refine ⟨(Finset.range (P.r+1)).image (fun j => j+P.m), fun j => P.a (j-P.m),?_,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    simpa using P.an i (by simpa using Finset.mem_range.mp hi)
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    omega
  · intro y
    rw [Finset.sum_image (fun i _ j _ (h : i+P.m=j+P.m) => Nat.add_right_cancel h)]
    simp [SaddleReal.Q,SaddleReal.mom,Finset.mul_sum,pow_add,mul_left_comm,mul_comm,mul_assoc]
theorem representation (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    {m : ℕ} (hm : 0 < m) (he : 2*l + g.sum = 2*m)
    {A : List ℝ} (eq : ∀ y : ℝ, y^l * LogSwitch.coverProduct y g =
        (A.map (fun a => y+1+a)).prod) :
    ∃ (s : Finset ℕ) (p : ℕ → ℝ), (∀ j ∈ s, 0 ≤ p j) ∧
      (∀ j ∈ s, m ≤ j) ∧ B A = sumExp s p := by
  obtain ⟨P,pm,_,q,_⟩ := SaddleFamily.data l g hg (by omega)
  obtain ⟨s,p,hp,hj,er⟩ := poly P
  have h : m = P.m := by omega
  refine ⟨s,p,hp,by rw [h]; exact hj,extend A s p ?_⟩
  intro y
  rw [← eq,← q,er]
theorem normalize (A : List ℝ) (s : Finset ℕ) (p : ℕ → ℝ)
    (hp : ∀ j ∈ s, 0 ≤ p j) (eq : B A = sumExp s p) {r : ℝ} (hr : 0 < r) :
    ‖B A r‖ = ∑ j ∈ s, p j * (Real.exp r-1)^j := by
  have h : 0 ≤ ∑ j ∈ s, p j * (Real.exp r-1)^j := by
    have e := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hr.le)
    exact Finset.sum_nonneg fun j hj => mul_nonneg (hp j hj) (pow_nonneg e _)
  have hr' : B A r = ((∑ j ∈ s, p j * (Real.exp r-1)^j : ℝ):ℂ) := by
    rw [eq]
    simp [sumExp,Complex.ofReal_exp]
  rw [hr',Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]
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
      Real.exp (-(2*(m:ℝ))*((u/2)/(8*Real.pi^2))*H*θ^2/2) := by
  have h := outside hu hc hH hx hx' hA hl hz hi ha hd h₀ h₁ h₂ ht ht' s p hp hm
  have hr := (projections hz).1
  have nz : ‖B A (Real.exp (Z α).re)‖ ≠ 0 := by
    rw [Complex.ofReal_exp,exponential A hA x (by linarith)]
    exact norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)
  rw [← normalize A s p hp eq (Real.exp_pos (Z α).re),div_self nz,one_mul] at h
  simpa only [integrand,eq,sumExp] using h
open Real
open scoped Interval
theorem integral {f : ℝ → ℂ} (hf : Continuous f) {D C : ℝ}
    (hd : 0 ≤ D) (hp : D ≤ π) (hc : 0 ≤ C)
    (h : ∀ θ, D ≤ |θ| → |θ| ≤ π → ‖f θ‖ ≤ C) :
    ‖(∫ θ in -π..π, f θ) / (2*(π:ℂ)) - (∫ θ in -D..D, f θ) / (2*(π:ℂ))‖ ≤ C := by
  have h₁ : ‖∫ θ in -π..-D, f θ‖ ≤ C * |-D - -π| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ ht
    rw [uIoc_of_le (by linarith : -π ≤ -D)] at ht
    obtain ⟨p,q⟩ := ht
    apply h
    · linarith [neg_le_abs θ]
    · exact abs_le.mpr ⟨p.le,by linarith⟩
  have h₂ : ‖∫ θ in D..π, f θ‖ ≤ C * |π - D| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ ht
    rw [uIoc_of_le hp] at ht
    obtain ⟨p,q⟩ := ht
    exact h _ (p.le.trans (le_abs_self _)) (abs_le.mpr ⟨by linarith,q⟩)
  have e : (∫ θ in -π..π, f θ) - (∫ θ in -D..D, f θ) =
      (∫ θ in -π..-D, f θ) + (∫ θ in D..π, f θ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-π) D) (hf.intervalIntegrable D π),
      ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-π) (-D)) (hf.intervalIntegrable (-D) D)]
    abel
  rw [← sub_div,e,norm_div,norm_mul,Complex.norm_two,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos Real.pi_pos,div_le_iff₀ (by positivity)]
  rw [abs_of_nonneg (by linarith : 0 ≤ -D - -π)] at h₁
  rw [abs_of_nonneg (by linarith : 0 ≤ π-D)] at h₂
  exact (norm_add_le _ _).trans (by linarith [mul_nonneg hc hd])
theorem decay {f : ℝ → ℂ} (hf : Continuous f) {D b : ℝ}
    (hd : 0 ≤ D) (hp : D ≤ π) (hb : 0 ≤ b)
    (h : ∀ θ, D ≤ |θ| → |θ| ≤ π → ‖f θ‖ ≤ Real.exp (-b*θ^2/2)) :
    ‖(∫ θ in -π..π, f θ) / (2*(π:ℂ)) - (∫ θ in -D..D, f θ) / (2*(π:ℂ))‖ ≤
      Real.exp (-b*D^2/2) := by
  apply integral hf hd hp (Real.exp_pos _).le
  intro θ ht ht'
  apply (h θ ht ht').trans
  rw [Real.exp_le_exp]
  have q := pow_le_pow_left₀ hd ht 2
  rw [sq_abs] at q
  linarith [mul_le_mul_of_nonneg_left q hb]
set_option maxHeartbeats 900000 in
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
      1 / (π*D*(c/2)*R) * Real.exp (-((c/2)*R)*D^2/2)) := by
  intro D R
  obtain ⟨s,p,hp,hj,eq⟩ := representation l g hg hm he e
  obtain ⟨q,_,hx',_,data⟩ := h.2 i
  obtain ⟨mem,_,_,_,hi,_⟩ := data α hα
  have q' : 0 < size a i := by linarith
  have hz : ‖Z α-(x i:ℂ)‖ < 1/64 := by
    rw [mem_ball,dist_eq_norm] at mem
    exact mem.trans_le (tiny q hd hr)
  have ha : |α.im| ≤ ε := by
    simpa using (Complex.abs_im_le_norm (α-(centers a i:ℂ))).trans heps
  have hi' := hi.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left heps
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
  let f := integrand (B A) (B A) (fun β => Complex.exp (Z β)) (2*m) α
  have hf : Continuous f := by
    have hB := (entire A).continuous
    unfold f integrand rotation phase
    exact ((hB.comp (continuous_const.mul (by fun_prop))).div_const _).mul (by fun_prop)
  have dp : 0 ≤ D := by unfold D; positivity
  have ds : D ≤ π := by unfold D; linarith only [tiny q hd hr,Real.two_le_pi]
  have b := decay hf dp ds
    (show 0 ≤ 2*(m:ℝ)*((u/2)/(8*π^2))*size a i by positivity)
    (fun θ ht ht' => by
      have t : δ/4 ≤ size a i*|θ| := by
        rw [← div_le_iff₀' q']
        convert ht using 1
        unfold D
        ring
      simpa only [neg_mul,f] using
        self_bound hu hc q hx hx' hA hl hz hi' ha (by positivity) h₀ h₁ h₂ t ht' s p hp hj eq)
  have j := central hu hc hd hr hs (by omega : 0 < 2*m) hA hl h i hα
  rw [IB,one_div,mul_comm,← div_eq_mul_inv]
  simp only [neg_mul] at b j ⊢
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((∫ θ in -D..D, f θ) / (2*(π:ℂ))) _).trans
  exact add_le_add b j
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
theorem choose_settings {a C : ℝ} (ha : 1/2 < a) (hC : 0 < C) :
    ∃ u c δ ε, Settings C u c δ ε ∧
    ∀ (l : ℕ) (g : List ℕ), SaddleFamily.even g → ∀ n : ℕ, 0 < n → 2*l + g.sum = n →
    ∃ A x Z, Model a u c δ n l g A x Z := by
  obtain ⟨u,c,δ,hu,hc,hd,hr,hs,h⟩ := uniform ha
  have hb : 0 < beta u := by unfold beta; positivity
  have hk : 0 < SaddleDecay.cost u c := by
    have hp := coef_pos hu 2
    unfold SaddleDecay.cost
    positivity
  obtain ⟨ε,he,h₀,h₁,h₂,hh⟩ := RelativeError.width hc
    (by positivity : 0 < δ/4) hb hk
  have hi : ε ≤ δ*c/2 := by linarith [mul_pos hc hd]
  refine ⟨u,c,δ,ε,⟨hC,hu,hc,hd,hr,hs,he,hi,h₀,h₁,h₂,hh⟩,?_⟩
  intro l g hg n hn heq
  obtain ⟨A,x,Z,hL,hA,e,f,q,b⟩ := h l g hg n hn heq
  exact ⟨A,x,Z,hn,hg,heq,hL,hA,e,f,q,b⟩
theorem root {b : ℂ} {u R : ℝ} (hp : 0 < b.re) (hi : ‖b‖ ≤ coef u 2*R) :
    let G := principalRoot (2*(π:ℂ)*b)
    G ≠ 0 ∧ ‖G^2‖ ≤ cap u * R := by
  intro G
  have h : G^2 = 2*(π:ℂ)*b := root_sq _
  constructor
  · intro hn
    have nz : b ≠ 0 := by intro eq; simp [eq] at hp
    rw [hn,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
    exact (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) nz) h.symm
  · rw [h,norm_mul,norm_mul,Complex.norm_two,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos Real.pi_pos,cap,mul_assoc (2*π)]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
variable {a C u c δ ε : ℝ} {n l : ℕ} {g : List ℕ} {A : List ℝ}
    {x : Ici a → ℝ} {Z : ℂ → ℂ}
theorem even_count (M : Model a u c δ n l g A x Z) : ∃ m, n = 2*m := by
  have q := (SaddleFamily.factors_shape g M.cycles).1
  have p := M.count
  exact ⟨n/2,by omega⟩
theorem scales (i : Ici a) (h : 1 ≤ size a i)
    {α : ℂ} (hα : α ∈ ball (centers a i:ℂ) ε) (he : ε ≤ 1/2) :
    1/2 ≤ 1+α.re ∧ size a i/2 ≤ 1+α.re ∧ 1+α.re ≤ 2*size a i := by
  rw [mem_ball,dist_eq_norm] at hα
  have t := ((Complex.abs_re_le_norm _).trans hα.le).trans he
  simp only [Complex.sub_re, Complex.ofReal_re,centers] at t
  unfold size at *
  obtain ⟨q₁,q₂⟩ := abs_le.mp t
  refine ⟨?_,?_,?_⟩ <;> linarith
set_option maxHeartbeats 750000 in
theorem localized (S : Settings C u c δ ε) (M : Model a u c δ n l g A x Z)
    (large : constant C u c δ ^ 2 < n)
    (i : Ici a) (hi : centers a i ≤ C * Real.log n)
    {α : ℂ} (hα : α ∈ ball (centers a i:ℂ) ε) :
    ‖IB (B A) (B A) n (Complex.exp ∘ Z) α * gaussian (F A) Z α - 1‖ ≤
        constant C u c δ / √(n*size a i) ∧
    constant C u c δ / √(n*size a i) < 1 := by
  obtain ⟨m,rfl⟩ := even_count M
  have pn := M.positive
  have hm : 0 < m := by omega
  have hu := S.upos
  have hd := S.dpos
  have hc := S.cpos
  have hα' := ball_subset_ball S.inverse hα
  obtain ⟨hH,_,_,_,q⟩ := M.bounds.2 i
  obtain ⟨_,_,_,_,_,_,lo,up⟩ := q α hα'
  have pH : 0 < size a i := lt_of_lt_of_le zero_lt_one hH
  rw [mul_assoc] at up
  obtain ⟨hn,hg⟩ := root (lt_of_lt_of_le (by positivity) lo) up
  have hl : 1 ≤ ((2*m:ℕ):ℝ) := by exact_mod_cast pn
  have ctr : size a i ≤ 1+C*Real.log ((2*m:ℕ):ℝ) := add_le_add_right hi 1
  have cap_pos : 0 < cap u := by
    have hp := coef_pos hu 2
    unfold cap
    positivity
  have hlo : A.length ≤ 2*m := by rw [M.length]; omega
  have eb := OuterIntegral.complete hu hc hd S.small S.third S.cut S.phase S.loss hm
    M.range hlo M.bounds i (M.centers_eq i).2 l g M.cycles M.count M.product hα'
    (by simpa only [mem_ball,dist_eq_norm] using (mem_ball.mp hα).le)
  refine RelativeError.contour (M := coef u 3) (b := beta u) (d := δ/4) (v := c/2)
    hl hH S.Cpos.le ctr (by unfold beta; positivity) (by positivity)
    (half_pos hc) cap_pos hn hg ?_ large
  dsimp only at eb
  rw [show δ / size a i / 4 = δ / 4 / size a i by ring,
    show -(2*(m:ℝ))*((u/2)/(8*π^2))*size a i =
      -(beta u*(((2*m:ℕ):ℝ)*size a i)) by unfold beta; push_cast; ring] at eb
  exact eb
def window (a C ε : ℝ) (n : ℕ) : Set ℂ :=
  {α | ∃ i : Ici a, centers a i ≤ C * Real.log n ∧ α ∈ ball (centers a i:ℂ) ε}
theorem opened (a C ε : ℝ) (n : ℕ) : IsOpen (window a C ε n) := by
  rw [isOpen_iff_mem_nhds]
  rintro α ⟨i,hi,h⟩
  exact Filter.mem_of_superset (isOpen_ball.mem_nhds h) (fun _ hm => ⟨i,hi,hm⟩)
theorem thickening {t : ℝ} (ht : t ∈ Set.Icc a (C * Real.log n)) :
    ball (t:ℂ) ε ⊆ window a C ε n :=
  fun _ h => ⟨⟨t,ht.1⟩,ht.2,h⟩
theorem inside (S : Settings C u c δ ε) :
    window a C ε n ⊆ QuantInverse.tube (centers a) (δ*c/2) := by
  rintro α ⟨i,_,h⟩
  exact mem_iUnion.mpr ⟨i,ball_subset_ball S.inverse h⟩
theorem relative (S : Settings C u c δ ε) (M : Model a u c δ n l g A x Z)
    (large : constant C u c δ ^ 2 < n)
    {α : ℂ} (hα : α ∈ window a C ε n) :
    let val := ‖IB (B A) (B A) n (Complex.exp ∘ Z) α * gaussian (F A) Z α - 1‖
    val < 1 ∧ val ≤ 2*constant C u c δ / √(n*(1+α.re)) := by
  obtain ⟨i,hi,ha⟩ := hα
  obtain ⟨h,h'⟩ := localized S M large i hi ha
  have p := (M.bounds.2 i).1
  obtain ⟨low,_,up⟩ := scales i p ha S.half
  have pu : 0 < 1+α.re := by linarith
  have ps : 0 < size a i := by linarith
  have pn := M.positive
  have pk : 0 ≤ constant C u c δ := by unfold constant; positivity
  refine ⟨h.trans_lt h',h.trans ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hs : √(n*(1+α.re)) ≤ 2*√(n*size a i) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (show 1+α.re ≤ 4*size a i by linarith)
      (Nat.cast_nonneg (α := ℝ) n)]
  exact (mul_le_mul_of_nonneg_left hs pk).trans_eq (by ring)
theorem curvature (S : Settings C u c δ ε) (M : Model a u c δ n l g A x Z)
    {α : ℂ} (hα : α ∈ window a C ε n) :
    1/2 ≤ 1+α.re ∧ deriv (F A) (Z α) = (n:ℂ)*α ∧
    c/4*n*(1+α.re) ≤ (deriv (deriv (F A)) (Z α)).re ∧
    ‖deriv (deriv (F A)) (Z α)‖ ≤ 2*coef u 2*n*(1+α.re) := by
  obtain ⟨i,_,ha⟩ := hα
  obtain ⟨p,_,_,_,q⟩ := M.bounds.2 i
  obtain ⟨low,down,up⟩ := scales i p ha S.half
  obtain ⟨_,eq,_,_,_,_,lo,hi⟩ := q α (ball_subset_ball S.inverse ha)
  have pc := S.cpos
  have pv := coef_pos S.upos 2
  refine ⟨low,eq,le_trans ?_ lo,hi.trans ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left up (show 0 ≤ c*n by positivity)]
  · linarith only [mul_le_mul_of_nonneg_left down (show 0 ≤ coef u 2*n by positivity)]
theorem radius_limit (S : Settings C u c δ ε) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ, ∀ {n l : ℕ} {g : List ℕ} {A : List ℝ}
      {x : Ici a → ℝ} {Z : ℂ → ℂ}, Model a u c δ n l g A x Z →
      ∀ α ∈ window a C ε n, L ≤ α.re →
      ‖Complex.exp (Z α) - (n:ℂ)*α/((n-l:ℕ):ℂ)‖ < η := by
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.1
    ((SaddleDecay.limit S.upos).eventually (gt_mem_nhds hη))
  refine ⟨2*T,?_⟩
  intro n l g A x Z M α hα hL
  obtain ⟨i,_,hi⟩ := hα
  obtain ⟨hH,_,hu,_,q⟩ := M.bounds.2 i
  have hsize := (scales i hH hi S.half).2.2
  obtain ⟨mem,eq,_⟩ := q α (ball_subset_ball S.inverse hi)
  have ne : 0 < A.length := by
    have hp := M.positive
    have he := M.count
    rw [M.length]
    omega
  have bound := (SaddleDecay.radius_control S.upos hH (M.centers_eq i).2 hu M.range ne
    (inner hH S.dpos S.small mem) eq).2.2
  rw [M.length] at bound
  exact bound.trans_lt (hT (size a i) (by linarith only [hsize,hL]))
end
end Coupon.SaddleRelative
namespace Coupon.TubeInterpolation
open Set Metric LogConjugate UniformSaddle SaddleArcs ContourAnalytic SaddleRelative
open scoped ComplexConjugate
noncomputable section
theorem conjugate (A : List ℝ) (z : ℂ) : B A (conj z) = conj (B A z) := by
  induction A with
  | nil => simp [B]
  | cons a A ih =>
    change (Complex.exp (conj z) + (a:ℂ))*B A (conj z) =
      conj ((Complex.exp z+(a:ℂ))*B A z)
    rw [map_mul,map_add,Complex.conj_ofReal,Complex.exp_conj,ih]
variable {a C u c δ ε : ℝ} {n l : ℕ} {g : List ℕ} {A : List ℝ}
    {x : Ici a → ℝ} {Z : ℂ → ℂ}
theorem real_branch (M : Model a u c δ n l g A x Z) (t : ℝ) :
    F A t = (ExactInterpolation.psi (B A) t : ℂ) ∧
    ∃ b : ℝ, 0 < b ∧ B A (Real.exp t) = (b:ℂ) := by
  have h : B A (Real.exp t) = (Real.exp (SaddleFamily.field l g t):ℂ) := by
    rw [Complex.ofReal_exp,exponential A M.range t (by simp), M.field,Complex.ofReal_exp]
  refine ⟨?_,_,Real.exp_pos _,h⟩
  rw [M.field,ExactInterpolation.psi,h,Complex.ofReal_re,Real.log_exp]
theorem branch (S : Settings C u c δ ε) (M : Model a u c δ n l g A x Z)
    {α : ℂ} (ha : α ∈ window a C ε n) :
    AnalyticAt ℂ (F A) (Z α) ∧ Complex.exp (F A (Z α)) = B A (Complex.exp (Z α)) := by
  obtain ⟨i,_,hi⟩ := ha
  obtain ⟨p,_,_,_,q⟩ := M.bounds.2 i
  have t := inner p S.dpos S.small (q α (ball_subset_ball S.inverse hi)).1
  have h : ‖Z α - (x i:ℂ)‖ < 1/16 := by linarith
  exact ⟨(hol A M.range (x i)).analyticOnNhd isOpen_ball _ (by
    rwa [mem_ball,dist_eq_norm]),(exponential A M.range (x i) h).symm⟩
theorem axis (S : Settings C u c δ ε) (M : Model a u c δ n l g A x Z)
    {t : ℝ} (ht : (t:ℂ) ∈ window a C ε n) :
    ∃ z : ℝ, Z t = (z:ℂ) := by
  obtain ⟨i,_,hi⟩ := ht
  obtain ⟨p,_,_,_,q⟩ := M.bounds.2 i
  obtain ⟨mem,eq,uniq,_⟩ := q t (ball_subset_ball S.inverse hi)
  have b := inner p S.dpos S.small mem
  have h : conj (Z t) = Z t := by
    apply uniq _ (QuantInverse.real_disk mem).1
    rw [deriv_conj A M.range (x i) _ (by linarith),eq,map_mul,
      Complex.conj_natCast,Complex.conj_ofReal]
  exact ⟨(Z t).re,Complex.ext rfl (Complex.conj_eq_iff_im.mp h)⟩
theorem integral_positive (S : Settings C u c δ ε) (M : Model a u c δ n l g A x Z)
    (large : constant C u c δ ^ 2 < n) {t : ℝ} (ht : (t:ℂ) ∈ window a C ε n) :
    0 < (IB (B A) (B A) n (Complex.exp ∘ Z) t).re ∧
    (IB (B A) (B A) n (Complex.exp ∘ Z) t).im = 0 ∧
    LB (B A) (F A) Z n t = (ExactInterpolation.LB (B A) n t (Z t).re : ℂ) := by
  obtain ⟨z,hz⟩ := axis S M ht
  have he := (relative S M large ht).1
  have hr : (Complex.exp ∘ Z) (t:ℂ) = (Real.exp z:ℂ) := by
    rw [Function.comp_apply,hz,Complex.ofReal_exp]
  have sym := conjugate A
  refine ⟨positive_of_relative sym (entire A).continuous n hr (root_nonneg _) he,
    Complex.conj_eq_iff_im.mp (IB_conj sym sym (entire A).continuous n hr),?_⟩
  rw [hz,Complex.ofReal_re]
  exact LB_real (entire A) sym n hz (real_branch M z).1 he
theorem grid (S : Settings C u c δ ε) (M : Model a u c δ n l g A x Z)
    (large : constant C u c δ ^ 2 < n)
    (P : ℂ → ℂ) (hP : Differentiable ℂ P) (d : ℕ)
    (hd : (((d:ℝ)/n:ℝ):ℂ) ∈ window a C ε n) :
    let t := (((d:ℝ)/n:ℝ):ℂ)
    0 < (ExactInterpolation.coeff (B A) d).re ∧
    (ExactInterpolation.coeff (B A) d).im = 0 ∧
    LB (B A) (F A) Z n t = (Real.log (ExactInterpolation.coeff (B A) d).re : ℂ) ∧
    IB (B A) P n (Complex.exp ∘ Z) t / IB (B A) (B A) n (Complex.exp ∘ Z) t =
      ExactInterpolation.coeff P d / ExactInterpolation.coeff (B A) d := by
  obtain ⟨z,hz⟩ := axis S M hd
  obtain ⟨e,b,hb,h⟩ := real_branch M z
  exact saddle_interpolation (entire A) hP (conjugate A) n d M.positive hz hb h e
    (relative S M large hd).1
theorem holomorphic (S : Settings C u c δ ε) (M : Model a u c δ n l g A x Z)
    (large : constant C u c δ ^ 2 < n) (P : ℂ → ℂ) (hP : Differentiable ℂ P) :
    AnalyticOnNhd ℂ (IB (B A) P n (Complex.exp ∘ Z)) (window a C ε n) ∧
    AnalyticOnNhd ℂ (LB (B A) (F A) Z n) (window a C ε n) ∧
    AnalyticOnNhd ℂ (fun α => IB (B A) P n (Complex.exp ∘ Z) α /
      IB (B A) (B A) n (Complex.exp ∘ Z) α) (window a C ε n) :=
  saddle_log (opened a C ε n) (entire A) hP (M.bounds.1.mono (inside S))
    (fun _ h => (branch S M h).1) (fun _ h => (branch S M h).2)
    n (fun _ h => (relative S M large h).1)
theorem real_product (M : Model a u c δ n l g A x Z) (t : ℝ) :
    B A t = (((Real.exp t-1)^l * LogSwitch.coverProduct (Real.exp t-1) g : ℝ):ℂ) := by
  rw [M.product]
  suffices ∀ L : List ℝ, B L t =
      (((L.map fun j => Real.exp t-1+1+j).prod:ℝ):ℂ) from this A
  intro L
  induction L with
  | nil => simp [B]
  | cons a L ih =>
    simp only [List.map_cons,List.prod_cons,Complex.ofReal_mul]
    change (Complex.exp t+(a:ℂ))*B L t = _
    rw [ih,sub_add_cancel,Complex.ofReal_add,Complex.ofReal_exp]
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
theorem conclude (S : Settings C u c δ ε) (M : Model a u c δ n l g A x Z)
    (large : constant C u c δ ^ 2 < n) :
    Conclusion a C ε (c/4) (2*coef u 2) (2*constant C u c δ) n l g A Z :=
  ⟨real_product M, entire A, M.bounds.1.mono (inside S),
    fun _ h => branch S M h, fun _ h => curvature S M h,
    fun _ h => relative S M large h, holomorphic S M large,
    fun _ h => ⟨axis S M h,integral_positive S M large h⟩, grid S M large⟩
theorem uniform_contour (ha : 1/2 < a) (hC : 0 < C) :
    ∃ (ε c V K : ℝ) (n₀ : ℕ) (L : Set.Ioi (0:ℝ) → ℝ),
      0 < ε ∧ 0 < c ∧ 0 < V ∧ 0 ≤ K ∧ 0 < n₀ ∧
      ∀ n : ℕ, n₀ ≤ n →
        IsOpen (window a C ε n) ∧
        (∀ t ∈ Set.Icc a (C * Real.log n), ball (t:ℂ) ε ⊆ window a C ε n) ∧
        ∀ (l : ℕ) (g : List ℕ), SaddleFamily.even g → 2*l+g.sum = n →
        ∃ A Z, Conclusion a C ε c V K n l g A Z ∧
        ∀ η : Set.Ioi (0:ℝ), ∀ α ∈ window a C ε n, L η ≤ α.re →
          ‖Complex.exp (Z α) - (n:ℂ)*α/((n-l:ℕ):ℂ)‖ < η.val := by
  obtain ⟨u,c,δ,ε,S,family⟩ := choose_settings ha hC
  obtain ⟨m,hm⟩ := exists_nat_gt (constant C u c δ ^ 2)
  choose L lim using fun η : Set.Ioi (0:ℝ) => radius_limit (a := a) S η.property
  have hc := S.cpos
  have hv := coef_pos S.upos 2
  have hk : 0 ≤ constant C u c δ := by unfold constant; positivity
  refine ⟨ε,c/4,2*coef u 2,2*constant C u c δ,m+1,L,
    S.epos,by positivity,by positivity,by positivity,by omega,?_⟩
  intro n hn
  refine ⟨opened a C ε n,fun _ ht => thickening ht,?_⟩
  intro l g hg he
  obtain ⟨A,x,Z,M⟩ := family l g hg n (by omega) he
  have big : constant C u c δ ^ 2 < n :=
    hm.trans_le (by exact_mod_cast (show m ≤ n by omega))
  exact ⟨A,Z,conclude S M big,fun η => lim η M⟩
end
end Coupon.TubeInterpolation
namespace Coupon.WordSeries
open Finset Real
noncomputable section
def diff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, a => f a
  | k+1, f, a => diff k f (a+1) - diff k f a
theorem diff_coord (f : ℕ → ℝ) (k a : ℕ) :
    diff (k+1) (fun b => (b:ℝ)*f b) a =
      (a:ℝ) * diff (k+1) f a + (k+1 : ℝ) * diff k f (a+1) := by
  induction k generalizing a with
  | zero => simp [diff]; ring
  | succ k ih =>
    rw [diff, ih, ih]
    simp only [diff]
    push_cast
    ring
theorem diff_one (k a : ℕ) : diff k (fun _ => 1) a = if k = 0 then 1 else 0 := by
  induction k generalizing a with
  | zero => simp [diff]
  | succ k ih => simp [diff, ih]
def stirling : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _+1, 0 => 0
  | d+1, k+1 => (k+1) * stirling d (k+1) + stirling d k
theorem diff_pow (d k : ℕ) : diff k (fun b => (b:ℝ)^d) 0 =
    (k.factorial : ℝ) * (stirling d k : ℝ) := by
  induction d generalizing k with
  | zero =>
    simp only [pow_zero, diff_one, stirling]
    cases k <;> simp
  | succ d ih =>
    cases k with
    | zero => simp [diff, stirling]
    | succ k =>
      simp only [pow_succ']
      rw [diff_coord (fun b => (b:ℝ)^d) k 0, Nat.cast_zero, zero_mul, zero_add,
        show diff k (fun b => (b:ℝ)^d) (0+1) =
          diff (k+1) (fun b => (b:ℝ)^d) 0 + diff k (fun b => (b:ℝ)^d) 0 by
            rw [diff, sub_add_cancel], ih, ih, stirling, Nat.factorial_succ]
      push_cast
      ring
theorem diff_hasSum (k a : ℕ) (t : ℝ) :
    HasSum (fun d : ℕ => diff k (fun b => (b:ℝ)^d) a * t^d / d.factorial)
      (exp ((a:ℝ)*t) * (exp t - 1)^k) := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero, mul_one, Real.exp_eq_exp_ℝ]
    refine (NormedSpace.expSeries_div_hasSum_exp ((a:ℝ)*t)).congr_fun ?_
    intro d
    rw [diff, mul_pow]
  | succ k ih =>
    have e : exp (((a+1:ℕ):ℝ)*t) * (exp t - 1)^k - exp ((a:ℝ)*t) * (exp t - 1)^k =
        exp ((a:ℝ)*t) * (exp t - 1)^(k+1) := by
      rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, pow_succ]
      ring
    rw [← e]
    refine ((ih (a+1)).sub (ih a)).congr_fun ?_
    intro d
    rw [diff, sub_mul, sub_div]
theorem onto_hasSum (k : ℕ) (t : ℝ) :
    HasSum (fun d : ℕ => (k.factorial:ℝ) * (stirling d k : ℝ) * t^d / d.factorial)
      ((exp t - 1)^k) := by
  simpa only [diff_pow, Nat.cast_zero, zero_mul, Real.exp_zero, one_mul] using diff_hasSum k 0 t
def CountLaw (n r : ℕ) (m W : ℕ → ℕ) : Prop :=
  ∀ d, W d = ((List.range (r+1)).map
    (fun j => m j * (n-j).factorial * stirling d (n-j))).sum
def Q (n r : ℕ) (m : ℕ → ℕ) (y : ℝ) :=
  ∑ j ∈ range (r+1), (m j:ℝ) * y^(n-j)
def probability (n : ℕ) (W : ℕ → ℕ) (d : ℕ) := (W d:ℝ) / (n:ℝ)^d
variable {n r : ℕ} {m W : ℕ → ℕ}
theorem law_real (law : CountLaw n r m W) (d : ℕ) :
    (W d:ℝ) = ∑ j ∈ range (r+1), (m j:ℝ) * (n-j).factorial * stirling d (n-j) := by
  rw [law d, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Nat.cast_sum]
  simp only [Nat.cast_mul]
theorem count_hasSum (law : CountLaw n r m W) (t : ℝ) :
    HasSum (fun d : ℕ => (W d:ℝ) * t^d / d.factorial) (Q n r m (exp t - 1)) := by
  let f : ℕ → ℕ → ℝ := fun j d =>
    (m j:ℝ) * (((n-j).factorial:ℝ) * (stirling d (n-j) : ℝ) * t^d / d.factorial)
  have e : ∀ j ∈ range (r+1), HasSum (f j) ((m j:ℝ) * (exp t - 1)^(n-j)) :=
    fun j _ => (onto_hasSum (n-j) t).mul_left _
  refine (hasSum_sum (f := f) e).congr_fun ?_
  intro d
  rw [law_real law d, div_eq_mul_inv, sum_mul, sum_mul]
  apply sum_congr rfl
  intro j _
  unfold f
  ring
theorem probability_hasSum (hn : 0 < n) (law : CountLaw n r m W) (t : ℝ) :
    HasSum (fun d : ℕ => (n:ℝ)^d * probability n W d * t^d / d.factorial)
      (Q n r m (exp t - 1)) := by
  refine (count_hasSum law t).congr_fun ?_
  intro d
  rw [probability, mul_div_cancel₀ _ (pow_ne_zero d (Nat.cast_ne_zero.mpr hn.ne') : (n:ℝ)^d ≠ 0)]
def atom (p : ℝ) (A M : List ℕ) : ℝ :=
  (A.map fun i => if i ∈ M then 1-p else p).prod
theorem atom_formula (p : ℝ) (A M : List ℕ)
    (hm : A.filter (fun i => decide (i ∈ M)) = M) :
    atom p A M = p^(A.length-M.length) * (1-p)^M.length := by
  have h (L : List ℕ) :
      (L.filter fun i => decide (i ∈ M)).length +
      (L.filter fun i => decide (i ∉ M)).length = L.length := by
    induction L with
    | nil => simp
    | cons i L ih => by_cases hi : i ∈ M <;> simp [hi] at ih ⊢ <;> omega
  have c := h A
  rw [hm] at c
  have z : (A.filter fun i => decide (i ∉ M)).length = A.length - M.length := by omega
  have e (L : List ℕ) (w : ℝ) : (L.map fun _ => w).prod = w^L.length := by
    rw [show (fun _ : ℕ => w) = Function.const ℕ w by rfl, List.map_const, List.prod_replicate]
  rw [atom, List.prod_map_ite, hm, e, e, z, mul_comm]
def event (p : ℝ) (A : List ℕ) (L : List (List ℕ)) :=
  (L.map fun M => atom p A M).sum
def hist (L : List (List ℕ)) (j : ℕ) :=
  (L.filter fun M => decide (M.length = j)).length
theorem hist_cons (L : List (List ℕ)) (M : List ℕ) (j : ℕ) :
    (hist (M::L) j : ℝ) = (if M.length = j then 1 else 0) + (hist L j : ℝ) := by
  by_cases h : M.length = j <;> simp [hist, h, add_comm]
theorem by_size (L : List (List ℕ)) (w : ℕ → ℝ)
    (bound : ∀ M ∈ L, M.length ≤ r) :
    (L.map fun M => w M.length).sum = ∑ j ∈ range (r+1), (hist L j:ℝ) * w j := by
  induction L with
  | nil => simp [hist]
  | cons M L ih =>
    have h : M.length ∈ range (r+1) := mem_range.mpr (Nat.lt_succ_of_le (bound M (by simp)))
    rw [List.map_cons, List.sum_cons, ih (fun x hx => bound x (by simp [hx]))]
    simp only [hist_cons, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq, ite_eq_left h]
theorem group_atoms (A : List ℕ) (L : List (List ℕ)) (p : ℝ)
    (hm : ∀ M ∈ L, A.filter (fun i => decide (i ∈ M)) = M)
    (bound : ∀ M ∈ L, M.length ≤ r) :
    event p A L = ∑ j ∈ range (r+1),
      (hist L j:ℝ) * (p^(A.length-j) * (1-p)^j) := by
  rw [← by_size L (fun j => p^(A.length-j) * (1-p)^j) bound, event]
  exact congrArg List.sum (List.map_congr_left fun M hM => atom_formula p A M (hm M hM))
theorem cutoff_length (L : List (List ℕ)) (cut : ∀ j, r < j → hist L j = 0)
    (M : List ℕ) (hM : M ∈ L) : M.length ≤ r := by
  by_contra! h
  have q : 0 < hist L M.length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hM, by simp⟩)
  exact q.ne' (cut M.length h)
theorem exp_atom (t : ℝ) (j : ℕ) (hj : j ≤ n) :
    (1-exp (-t))^(n-j) * (1-(1-exp (-t)))^j =
      exp (-(n:ℝ)*t) * (exp t - 1)^(n-j) := by
  have h : 1-exp (-t) = exp (-t) * (exp t - 1) := by
    rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [sub_sub_cancel, h, mul_pow, neg_mul, ← mul_neg, Real.exp_natCast_mul n (-t)]
  have z : exp (-t)^n = exp (-t)^(n-j) * exp (-t)^j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  rw [z]
  ring
theorem keep_range {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1-exp (-t) ∧ 1-exp (-t) ≤ 1 := by
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)),
    sub_le_self _ (Real.exp_pos _).le⟩
theorem event_formula (A : List ℕ) (L : List (List ℕ))
    (hm : ∀ M ∈ L, A.filter (fun i => decide (i ∈ M)) = M)
    (counts : ∀ j, hist L j = m j) (cut : ∀ j, r < j → m j = 0)
    (hr : r ≤ A.length) (t : ℝ) :
    event (1-exp (-t)) A L = exp (-(A.length:ℝ)*t) * Q A.length r m (exp t - 1) := by
  have bound := cutoff_length L (r := r) (fun j hj => (counts j).trans (cut j hj))
  rw [group_atoms A L _ hm bound, Q, mul_sum]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  rw [counts j, exp_atom t j (show j ≤ A.length by omega)]
  ring
theorem Q_by_support (n : ℕ) (L : List (List ℕ)) (counts : ∀ j, hist L j = m j)
    (cut : ∀ j, r < j → m j = 0) (y : ℝ) :
    Q n r m y = (L.map fun M => y^(n-M.length)).sum := by
  have bound := cutoff_length L (r := r) (fun j hj => (counts j).trans (cut j hj))
  rw [by_size L (fun j => y^(n-j)) bound, Q]
  simp only [counts]
theorem atom_nonneg {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (A M : List ℕ) :
    0 ≤ atom p A M := by
  induction A with
  | nil => simp [atom]
  | cons x A ih =>
    change 0 ≤ (if x ∈ M then 1-p else p) * atom p A M
    exact mul_nonneg (by split; exact sub_nonneg.mpr hq; exact hp) ih
theorem event_total (sets : List ℕ → List (List ℕ))
    (base : sets [] = [[]])
    (step : ∀ x A, sets (x::A) = sets A ++ (sets A).map (x :: ·))
    (sub : ∀ A M, M ∈ sets A → M.Sublist A)
    (A : List ℕ) (ha : A.Nodup) (p : ℝ) :
    event p A (sets A) = 1 := by
  unfold event
  induction A with
  | nil => simp [base, atom]
  | cons x A ih =>
    obtain ⟨hx,ha⟩ := List.nodup_cons.mp ha
    have h₀ : ((sets A).map fun M => atom p (x::A) M) =
        (sets A).map fun M => p * atom p A M := by
      apply List.map_congr_left
      intro M hM
      have h : x ∉ M := fun e => hx ((sub _ _ hM).subset e)
      simp [atom,h]
    have h₁ : (fun M => atom p (x::A) M) ∘ (x :: ·) = fun M => (1-p) * atom p A M := by
      funext M
      have t : atom p A (x::M) = atom p A M := by
        apply congrArg List.prod
        apply List.map_congr_left
        intro i hi
        have ne : i ≠ x := by intro e; exact hx (e ▸ hi)
        simp [ne]
      change (if x ∈ x::M then 1-p else p) * atom p A (x::M) = _
      simp [t]
    rw [step, List.map_append, List.sum_append, List.map_map, h₀, h₁,
      List.sum_map_mul_left, List.sum_map_mul_left, ih ha]
    ring
end
end Coupon.WordSeries
namespace Coupon.SeriesCoefficient
open ExactInterpolation
noncomputable section
variable {P Q : ℂ → ℂ} {W p q : ℕ → ℝ} {f : ℝ → ℝ} {n : ℕ}
theorem restrict_iterated (hP : Differentiable ℂ P) (hf : ∀ x : ℝ, P x = (f x:ℂ))
    (d : ℕ) (x : ℝ) :
    iteratedDeriv d P (x:ℂ) = ((iteratedDeriv d f x:ℝ):ℂ) := by
  induction d generalizing P f with
  | zero => simpa only [iteratedDeriv_zero] using hf x
  | succ d ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    apply ih hP.deriv
    intro y
    have hr : HasDerivAt f (deriv P y).re y := by
      simpa only [hf, Complex.ofReal_re] using (hP y).hasDerivAt.real_of_complex (z := y)
    have hc : HasDerivAt (fun t : ℝ => (f t:ℂ)) (deriv P y) y := by
      simpa only [hf] using (hP y).hasDerivAt.comp_ofReal (z := y)
    rw [hr.deriv]
    exact hc.unique hr.ofReal_comp
theorem taylor {a : ℕ → ℝ} (hs : ∀ x : ℝ, HasSum (fun d => a d * x^d) (f x)) (d : ℕ) :
    iteratedDeriv d f 0 / d.factorial = a d := by
  have h : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) 0 := by
    refine ⟨1, ?_, one_pos, ?_⟩
    · have h₁ := (hs 1).summable.norm
      have e := (FormalMultilinearSeries.ofScalars ℝ a).le_radius_of_summable (r := 1)
        (by simpa [FormalMultilinearSeries.ofScalars_norm] using h₁)
      simpa using e
    · intro x _
      simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using hs x
  have an : AnalyticAt ℝ f 0 := ⟨_, h⟩
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
    (an.hasFPowerSeriesAt.eq_formalMultilinearSeries h)) d
theorem coeff_of_extension (hP : Differentiable ℂ P)
    (hs : ∀ t : ℝ, HasSum (fun d : ℕ => W d * t^d / d.factorial) (f t))
    (hf : ∀ t : ℝ, P t = (f t:ℂ)) (d : ℕ) :
    coeff P d = ((W d / d.factorial : ℝ) : ℂ) := by
  have ht : iteratedDeriv d f 0 / d.factorial = W d / d.factorial := by
    apply taylor (a := fun j => W j / j.factorial)
    intro t
    refine (hs t).congr_fun ?_
    intro j
    ring
  have h := restrict_iterated hP hf d 0
  rw [Complex.ofReal_zero] at h
  rw [coeff, h, ← ht, Complex.ofReal_div, Complex.ofReal_natCast]
theorem coeff_of_series (hP : Differentiable ℂ P)
    (hs : ∀ t : ℝ, HasSum (fun d : ℕ => W d * t^d / d.factorial) (P t).re)
    (hi : ∀ t : ℝ, (P t).im = 0) (d : ℕ) :
    coeff P d = ((W d / d.factorial : ℝ) : ℂ) :=
  coeff_of_extension hP hs (fun t => Complex.ext rfl (hi t)) d
structure Represents (P : ℂ → ℂ) (n : ℕ) (p : ℕ → ℝ) : Prop where
  entire : Differentiable ℂ P
  series : ∀ t : ℝ, HasSum (fun d : ℕ => (n:ℝ)^d * p d * t^d / d.factorial) (P t).re
  real : ∀ t : ℝ, (P t).im = 0
theorem of_real (hP : Differentiable ℂ P)
    (hs : ∀ t : ℝ, HasSum (fun d : ℕ => (n:ℝ)^d * p d * t^d / d.factorial) (f t))
    (hf : ∀ t : ℝ, P t = (f t:ℂ)) :
    Represents P n p := by
  refine ⟨hP, fun t => ?_, fun t => ?_⟩
  · rw [hf, Complex.ofReal_re]
    exact hs t
  · rw [hf, Complex.ofReal_im]
theorem prob_coeff (hp : Represents P n p) (d : ℕ) :
    coeff P d = (((n:ℝ)^d * p d / d.factorial : ℝ) : ℂ) :=
  coeff_of_series (W := fun j => (n:ℝ)^j * p j) hp.entire hp.series hp.real d
def scale (n d : ℕ) : ℝ := (n:ℝ)^d / d.factorial
theorem scale_pos (hn : 0 < n) (d : ℕ) : 0 < scale n d :=
  div_pos (pow_pos (by exact_mod_cast hn) d) (by exact_mod_cast Nat.factorial_pos d)
theorem coeff_re (hp : Represents P n p) (d : ℕ) :
    (coeff P d).re = scale n d * p d := by
  rw [prob_coeff hp, Complex.ofReal_re, scale]
  ring
theorem coeff_real (hp : Represents P n p) (d : ℕ) :
    coeff P d = ((coeff P d).re:ℂ) := by
  rw [prob_coeff hp, Complex.ofReal_re]
theorem recover (hn : 0 < n) (hp : Represents P n p) (d : ℕ) :
    (coeff P d).re / scale n d = p d := by
  rw [coeff_re hp, mul_div_cancel_left₀ _ (scale_pos hn d).ne']
theorem positive_iff (hn : 0 < n) (hp : Represents P n p) (d : ℕ) :
    0 < (coeff P d).re ↔ 0 < p d := by
  rw [coeff_re hp, mul_pos_iff_of_pos_left (scale_pos hn d)]
theorem rank_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) :
    (coeff P d).re < (coeff Q d).re ↔ p d < q d := by
  rw [coeff_re hp, coeff_re hq, mul_lt_mul_iff_right₀ (scale_pos hn d)]
theorem tie_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) :
    coeff P d = coeff Q d ↔ p d = q d := by
  rw [coeff_real hp, coeff_real hq, Complex.ofReal_inj, coeff_re hp, coeff_re hq,
    mul_right_inj' (scale_pos hn d).ne']
theorem ratio_real (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) :
    (coeff P d).re / (coeff Q d).re = p d / q d := by
  rw [coeff_re hp, coeff_re hq, mul_div_mul_left _ _ (scale_pos hn d).ne']
theorem ratio (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) :
    coeff P d / coeff Q d = ((p d / q d:ℝ):ℂ) := by
  rw [coeff_real hp, coeff_real hq, ← Complex.ofReal_div, ratio_real hn hp hq]
theorem exp_ratio (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (ha : 0 < p d) (hb : 0 < q d) :
    Real.exp (Real.log (coeff P d).re - Real.log (coeff Q d).re) = p d / q d := by
  rw [Real.exp_sub, Real.exp_log ((positive_iff hn hp d).mpr ha),
    Real.exp_log ((positive_iff hn hq d).mpr hb), ratio_real hn hp hq]
theorem axis (hp : Represents P n p) (t : ℝ) : P t = ((P t).re:ℂ) :=
  Complex.ext rfl (hp.real t)
theorem integral_value (hn : 0 < n) (hp : Represents P n p) (d : ℕ)
    {B : ℂ → ℂ} {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (eb : B t = b) :
    IB B P n ((d:ℝ)/n) t = (((t^d * scale n d / b) * p d : ℝ):ℂ) := by
  have hd : (n:ℝ) * ((d:ℝ) / n) = d :=
    mul_div_cancel₀ _ (by exact_mod_cast hn.ne')
  have hB : B t ≠ 0 := by rw [eb]; exact Complex.ofReal_ne_zero.mpr hb.ne'
  rw [extract B P hp.entire n d hd ht hB, coeff_real hp, coeff_re hp, eb,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  congr 1
  ring
theorem integral_rank_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) {B : ℂ → ℂ} {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (eb : B t = b) :
    (IB B P n ((d:ℝ)/n) t).re < (IB B Q n ((d:ℝ)/n) t).re ↔ p d < q d := by
  have h := div_pos (mul_pos (pow_pos ht d) (scale_pos hn d)) hb
  rw [integral_value hn hp d ht hb eb, integral_value hn hq d ht hb eb,
    Complex.ofReal_re, Complex.ofReal_re, mul_lt_mul_iff_right₀ h]
theorem integral_ratio (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) {B : ℂ → ℂ} {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (eb : B t = b) :
    IB B P n ((d:ℝ)/n) t / IB B Q n ((d:ℝ)/n) t = ((p d / q d : ℝ):ℂ) := by
  have h := div_pos (mul_pos (pow_pos ht d) (scale_pos hn d)) hb
  rw [integral_value hn hp d ht hb eb, integral_value hn hq d ht hb eb,
    ← Complex.ofReal_div, mul_div_mul_left _ _ h.ne']
theorem self_positive_iff (hn : 0 < n) (hp : Represents P n p) (d : ℕ)
    {t : ℝ} (ht : 0 < t) (hb : 0 < (P t).re) :
    0 < (IB P P n ((d:ℝ)/n) t).re ↔ 0 < p d := by
  have h := div_pos (mul_pos (pow_pos ht d) (scale_pos hn d)) hb
  rw [integral_value hn hp d ht hb (axis hp t), Complex.ofReal_re, mul_pos_iff_of_pos_left h]
theorem log_probability (hn : 0 < n) (hp : Represents P n p) (d : ℕ) (z : ℝ)
    (hP : 0 < (P (Real.exp z)).re) (ha : 0 < p d) :
    LB P n ((d:ℝ)/n) z = Real.log (scale n d) + Real.log (p d) := by
  have hd : (n:ℝ) * ((d:ℝ) / n) = d :=
    mul_div_cancel₀ _ (by exact_mod_cast hn.ne')
  rw [log_identity P hp.entire n d hd hP ((positive_iff hn hp d).mpr ha)
    (axis hp (Real.exp z)) (coeff_real hp d), coeff_re hp,
    Real.log_mul (scale_pos hn d).ne' ha.ne']
theorem log_gap (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re)
    (ha : 0 < p d) (hb : 0 < q d) :
    LB P n ((d:ℝ)/n) x - LB Q n ((d:ℝ)/n) y = Real.log (p d) - Real.log (q d) := by
  rw [log_probability hn hp d x hP ha, log_probability hn hq d y hQ hb]
  ring
theorem log_rank_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re)
    (ha : 0 < p d) (hb : 0 < q d) :
    LB P n ((d:ℝ)/n) x < LB Q n ((d:ℝ)/n) y ↔ p d < q d := by
  rw [log_probability hn hp d x hP ha, log_probability hn hq d y hQ hb,
    add_lt_add_iff_left, Real.log_lt_log_iff ha hb]
theorem log_exp_ratio (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re)
    (ha : 0 < p d) (hb : 0 < q d) :
    Real.exp (LB P n ((d:ℝ)/n) x - LB Q n ((d:ℝ)/n) y) = p d / q d := by
  rw [log_gap hn hp hq d x y hP hQ ha hb, Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
theorem exp_threshold_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re)
    (ha : 0 < p d) (hb : 0 < q d) (r : ℝ) :
    r < LB P n ((d:ℝ)/n) x - LB Q n ((d:ℝ)/n) y ↔ Real.exp r * q d < p d := by
  rw [← Real.exp_lt_exp, log_exp_ratio hn hp hq d x y hP hQ ha hb, lt_div_iff₀ hb]
theorem comparison_from_integrals (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re)
    (hI : 0 < (IB P P n ((d:ℝ)/n) (Real.exp x)).re)
    (hJ : 0 < (IB Q Q n ((d:ℝ)/n) (Real.exp y)).re) :
    let α := (d:ℝ)/n
    0 < p d ∧ 0 < q d ∧
    (LB P n α x < LB Q n α y ↔ p d < q d) ∧
    Real.exp (LB P n α x - LB Q n α y) = p d / q d ∧
    ∀ r : ℝ, r < LB P n α x - LB Q n α y ↔ Real.exp r * q d < p d := by
  have ha := (self_positive_iff hn hp d (Real.exp_pos x) hP).mp hI
  have hb := (self_positive_iff hn hq d (Real.exp_pos y) hQ).mp hJ
  exact ⟨ha, hb, log_rank_iff hn hp hq d x y hP hQ ha hb,
    log_exp_ratio hn hp hq d x y hP hQ ha hb, exp_threshold_iff hn hp hq d x y hP hQ ha hb⟩
end
end Coupon.SeriesCoefficient
namespace Coupon.MixtureMoments
open Finset Real SaddleReal Filter Set MeasureTheory
open scoped Topology NNReal
noncomputable section
def poisson (t : ℝ) (d : ℕ) : ℝ := exp (-t) * (t^d / d.factorial)
def positivePoisson (t : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 0 else (t^d / d.factorial) / (exp t - 1)
variable {t : ℝ}
theorem poisson_nonneg (ht : 0 < t) (d : ℕ) : 0 ≤ poisson t d := by
  unfold poisson
  positivity
theorem poisson_sum (t : ℝ) : HasSum (poisson t) 1 := by
  have e : HasSum (fun d : ℕ => t^d / d.factorial) (exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  have h := e.mul_left (exp (-t))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h
theorem positive_condition (ht : 0 < t) (d : ℕ) :
    0 < 1 - poisson t 0 ∧ positivePoisson t d =
      if d = 0 then 0 else poisson t d / (1 - poisson t 0) := by
  have hy := pos_y ht
  have e : 1 - poisson t 0 = exp (-t) * (exp t - 1) := by
    simp only [poisson, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [e]
  refine ⟨mul_pos (exp_pos _) hy, ?_⟩
  by_cases hd : d = 0
  · simp [hd, positivePoisson]
  · rw [positivePoisson, ite_eq_right hd, ite_eq_right hd, poisson,
      mul_div_mul_left _ _ (Real.exp_ne_zero _)]
theorem positive_nonneg (ht : 0 < t) (d : ℕ) : 0 ≤ positivePoisson t d := by
  have h := pos_y ht
  unfold positivePoisson
  split <;> positivity
theorem positive_pgf (t s : ℝ) :
    HasSum (fun d => positivePoisson t d * s^d) ((exp (t*s) - 1) / (exp t - 1)) := by
  have e : HasSum (fun d : ℕ => (t*s)^d / d.factorial) (exp (t*s)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  refine ((e.sub (hasSum_ite_eq (0:ℕ) (1:ℝ))).div_const (exp t - 1)).congr_fun ?_
  intro d
  by_cases hd : d = 0
  · simp [hd,positivePoisson]
  · simp only [positivePoisson, ite_eq_right hd, sub_zero, mul_pow]
    ring
theorem positive_sum (ht : 0 < t) : HasSum (positivePoisson t) 1 := by
  simpa [div_self (pos_y ht).ne'] using positive_pgf t 1
def convolution (t : ℝ) : ℕ → ℕ → ℝ
  | 0, d => if d = 0 then 1 else 0
  | k+1, d => ∑ j ∈ range (d+1), convolution t k j * positivePoisson t (d-j)
theorem convolution_nonneg (ht : 0 < t) (k d : ℕ) : 0 ≤ convolution t k d := by
  induction k generalizing d with
  | zero => rw [convolution]; split <;> positivity
  | succ k ih =>
    rw [convolution]
    exact sum_nonneg fun j _ => mul_nonneg (ih _) (positive_nonneg ht _)
theorem convolution_pgf (t s : ℝ) (k : ℕ) :
    HasSum (fun d => convolution t k d * s^d) (((exp (t*s)-1)/(exp t-1))^k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine (hasSum_ite_eq (0:ℕ) (1:ℝ)).congr_fun ?_
    intro d
    by_cases h : d = 0 <;> simp [convolution,h]
  | succ k ih =>
    have e := positive_pgf t s
    have p := hasSum_sum_range_mul_of_summable_norm ih.summable.norm e.summable.norm
    rw [ih.tsum_eq, e.tsum_eq, ← pow_succ] at p
    refine p.congr_fun ?_
    intro d
    rw [convolution, sum_mul]
    apply sum_congr rfl
    intro j hj
    have c : s^j * s^(d-j) = s^d := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
    conv_lhs => rw [← c]
    ring
theorem convolution_sum (ht : 0 < t) (k : ℕ) : HasSum (convolution t k) 1 := by
  simpa [div_self (pos_y ht).ne'] using convolution_pgf t 1 k
variable (P : Data)
def B (t : ℝ) := Q P (exp t - 1)
theorem B_pos (ht : 0 < t) : 0 < B P t :=
  mul_pos (pow_pos (pos_y ht) _) (pos_base P (pos_y ht).le)
theorem Q_expansion (y : ℝ) :
    Q P y = ∑ i ∈ range (P.r+1), P.a i * y^(P.m+i) := by
  rw [Q, mom, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [pow_add, pow_zero, one_mul]
  ring
def weight (t : ℝ) (i : ℕ) := P.a i * (exp t - 1)^(P.m+i) / B P t
theorem weight_nonneg (ht : 0 < t) (i : ℕ) (hi : i ∈ range (P.r+1)) :
    0 ≤ weight P t i :=
  div_nonneg (mul_nonneg (P.an i (Nat.le_of_lt_succ (mem_range.mp hi)))
    (pow_nonneg (pos_y ht).le _)) (B_pos P ht).le
theorem weight_sum (ht : 0 < t) : ∑ i ∈ range (P.r+1), weight P t i = 1 := by
  unfold weight
  rw [← sum_div, ← Q_expansion]
  exact div_self (B_pos P ht).ne'
theorem exponent_mean (ht : 0 < t) :
    ∑ i ∈ range (P.r+1), ((P.m+i:ℕ):ℝ) * weight P t i =
      degreeMean P (exp t - 1) := by
  have hy := pos_y ht
  have positive := pos_base P hy.le
  have e (i : ℕ) : ((P.m+i:ℕ):ℝ) * weight P t i = (P.m:ℝ)*weight P t i +
      (i:ℝ)^1 * P.a i * (exp t - 1)^i / mom P 0 (exp t - 1) := by
    rw [Nat.cast_add, pow_one, weight, B, Q, pow_add]
    field_simp
  simp_rw [e]
  rw [sum_add_distrib, ← mul_sum, weight_sum P ht, mul_one, ← sum_div]
  rfl
def mass (t : ℝ) (d : ℕ) :=
  ∑ i ∈ range (P.r+1), weight P t i * convolution t (P.m+i) d
theorem mass_nonneg (ht : 0 < t) (d : ℕ) : 0 ≤ mass P t d :=
  sum_nonneg fun i hi => mul_nonneg (weight_nonneg P ht i hi) (convolution_nonneg ht _ _)
theorem mixture_pgf (ht : 0 < t) (s : ℝ) :
    HasSum (fun d => mass P t d * s^d) (B P (t*s) / B P t) := by
  let f (i d : ℕ) := weight P t i * (convolution t (P.m+i) d * s^d)
  have e : ∀ i ∈ range (P.r+1), HasSum (f i) (P.a i * (exp (t*s)-1)^(P.m+i) / B P t) := by
    intro i _
    have y := pos_y ht
    have h := (convolution_pgf t s (P.m+i)).mul_left (weight P t i)
    have id : weight P t i * ((exp (t*s)-1) / (exp t-1))^(P.m+i) =
        P.a i * (exp (t*s)-1)^(P.m+i) / B P t := by
      rw [weight, div_pow]
      have e₀ := B_pos P ht
      field_simp
    rw [id] at h
    exact h
  rw [show B P (t*s) = _ from Q_expansion P (exp (t*s)-1), sum_div]
  refine (hasSum_sum (f := f) e).congr_fun ?_
  intro d
  simp only [mass, sum_mul, mul_assoc, f]
theorem mass_sum (ht : 0 < t) : HasSum (mass P t) 1 := by
  simpa [div_self (B_pos P ht).ne'] using mixture_pgf P ht 1
def coefficient (d : ℕ) : ℝ :=
  ∑ i ∈ range (P.r+1), P.a i * (((P.m+i).factorial : ℝ) *
    (WordSeries.stirling d (P.m+i) : ℝ) / d.factorial)
theorem B_series (x : ℝ) :
    HasSum (fun d => coefficient P d * x^d) (B P x) := by
  let f (i d : ℕ) := P.a i * (((P.m+i).factorial : ℝ) *
    (WordSeries.stirling d (P.m+i) : ℝ) * x^d / d.factorial)
  have e : ∀ i ∈ range (P.r+1), HasSum (f i) (P.a i * (exp x - 1)^(P.m+i)) :=
    fun i _ => (WordSeries.onto_hasSum (P.m+i) x).mul_left _
  rw [B, Q_expansion]
  refine (hasSum_sum (f := f) e).congr_fun ?_
  intro d
  rw [coefficient, sum_mul]
  apply sum_congr rfl
  intro i _
  unfold f
  ring
theorem scalar_series {a : ℕ → ℝ} {f : ℝ → ℝ}
    (hs : ∀ x, HasSum (fun d => a d * x^d) (f x)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) 0 := by
  refine ⟨1, ?_, one_pos, ?_⟩
  · have h := (hs 1).summable.norm
    have e := (FormalMultilinearSeries.ofScalars ℝ a).le_radius_of_summable (r := 1)
      (by simpa [FormalMultilinearSeries.ofScalars_norm] using h)
    simpa using e
  · intro x _
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using hs x
theorem coefficient_taylor (d : ℕ) :
    coefficient P d = iteratedDeriv d (B P) 0 / d.factorial := by
  have h := scalar_series (B_series P)
  have an : AnalyticAt ℝ (B P) 0 := ⟨_,h⟩
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
    (h.eq_formalMultilinearSeries an.hasFPowerSeriesAt)) d
theorem mass_coefficient (ht : 0 < t) (d : ℕ) :
    mass P t d = t^d * coefficient P d / B P t := by
  have h (s : ℝ) : HasSum (fun k : ℕ => t^k * coefficient P k / B P t * s^k)
      (B P (t*s) / B P t) := by
    refine ((B_series P (t*s)).div_const (B P t)).congr_fun ?_
    intro k
    rw [mul_pow]
    ring
  have e := (scalar_series (mixture_pgf P ht)).eq_formalMultilinearSeries (scalar_series h)
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ e) d
theorem sum_integral {v : ℕ → ℝ} (hv : Integrable v Measure.count) :
    (∫ d, v d ∂Measure.count) = ∑' d, v d := by
  simp [integral_countable hv, measureReal_def]
theorem tilt_deriv {p : ℕ → ℝ} {g : ℝ → ℝ}
    (hs : ∀ x : ℝ, HasSum (fun d : ℕ => p d * exp ((d:ℝ)*x)) (g x)) (z : ℝ) :
    HasSum (fun d : ℕ => p d * d * exp ((d:ℝ)*z)) (deriv g z) := by
  let F (x : ℝ) (d : ℕ) := p d * exp ((d:ℝ) * x)
  let D (x : ℝ) (d : ℕ) := p d * d * exp ((d:ℝ) * x)
  have hF (x : ℝ) : Integrable (F x) Measure.count :=
    integrable_count_iff.mpr (hs x).summable.norm
  have eq : (fun x => ∫ d, F x d ∂Measure.count) = g := by
    funext x
    rw [sum_integral (hF x)]
    exact (hs x).tsum_eq
  have hd (d : ℕ) (x : ℝ) : HasDerivAt (fun u => F u d) (D x d) x := by
    have h := (((hasDerivAt_id' x).const_mul (d:ℝ)).exp).const_mul (p d)
    rw [mul_one, mul_comm (exp _) (d:ℝ), ← mul_assoc] at h
    exact h
  have dom (d : ℕ) (x : ℝ) (hx : x < z+1) : ‖D x d‖ ≤ ‖F (z+2) d‖ := by
    simp only [D,F,norm_mul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg d : 0 ≤ (d:ℝ)),
      abs_of_pos (exp_pos _),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      _ ≤ exp d * exp ((d:ℝ)*x) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (d:ℝ)]) (exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_left hx.le (Nat.cast_nonneg d : 0 ≤ (d:ℝ))]
  obtain ⟨hi,hg⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := Measure.count) (F := F) (F' := D) (bound := fun d => ‖F (z+2) d‖)
    (Iio_mem_nhds (show z < z+1 by linarith))
    (Eventually.of_forall fun x => (hF x).aestronglyMeasurable) (hF z)
    (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun d x hx => dom d x hx)
    (hF (z+2)).norm
    (Eventually.of_forall fun d x _ => hd d x)
  rw [eq, sum_integral hi] at hg
  rw [hg.deriv]
  exact (integrable_count_iff.mp hi).of_norm.hasSum
def G (t x : ℝ) := exp (psi P (log t+x) - psi P (log t))
theorem G_zero (t : ℝ) : G P t 0 = 1 := by simp [G]
theorem G_sum (ht : 0 < t) (x : ℝ) :
    HasSum (fun d : ℕ => mass P t d * exp ((d:ℝ)*x)) (G P t x) := by
  have eq : G P t x = B P (t*exp x) / B P t := by
    rw [G, exp_sub, psi, psi, exp_add, exp_log ht]
    exact congrArg₂ (· / ·) (Real.exp_log (B_pos P (mul_pos ht (exp_pos x))))
      (Real.exp_log (B_pos P ht))
  rw [eq]
  simpa only [Real.exp_natCast_mul] using mixture_pgf P ht (exp x)
theorem G_deriv (t x : ℝ) :
    HasDerivAt (G P t) (G P t x * deriv (psi P) (log t+x)) x := by
  have e := ((psi_deriv P (log t+x)).differentiableAt.hasDerivAt.comp x
    ((hasDerivAt_id' x).const_add (log t))).sub_const (psi P (log t))
  have h := e.exp
  rw [mul_one] at h
  exact h
theorem psi_twice (x : ℝ) : DifferentiableAt ℝ (deriv (psi P)) x := by
  have eq : deriv (psi P) = mean P ∘ exp := funext fun y => (psi_deriv P y).deriv
  obtain ⟨_,h,_⟩ := mean_deriv P (exp_pos x)
  rw [eq]
  exact (h.comp x (hasDerivAt_exp x)).differentiableAt
theorem G_first (t : ℝ) : deriv (G P t) 0 = deriv (psi P) (log t) := by
  rw [(G_deriv P t 0).deriv, G_zero, add_zero, one_mul]
theorem G_second (t : ℝ) : deriv (deriv (G P t)) 0 =
    deriv (psi P) (log t)^2 + deriv (deriv (psi P)) (log t) := by
  have eq : deriv (G P t) = fun x => G P t x * deriv (psi P) (log t+x) :=
    funext fun x => (G_deriv P t x).deriv
  rw [eq]
  have e := (psi_twice P (log t+0)).hasDerivAt.comp 0
    ((hasDerivAt_id' (0:ℝ)).const_add (log t))
  have h := (G_deriv P t 0).fun_mul e
  simpa only [Function.comp_def, G_zero, one_mul, add_zero, mul_one, sq] using h.deriv
theorem tilt_moments {p : ℕ → ℝ} {g : ℝ → ℝ}
    (hs : ∀ x : ℝ, HasSum (fun d : ℕ => p d * exp ((d:ℝ)*x)) (g x)) (h₀ : g 0 = 1) :
    HasSum (fun d : ℕ => p d * d) (deriv g 0) ∧
    HasSum (fun d : ℕ => p d * (d:ℝ)^2) (deriv (deriv g) 0) ∧
    HasSum (fun d : ℕ => p d * ((d:ℝ) - deriv g 0)^2)
      (deriv (deriv g) 0 - (deriv g 0)^2) := by
  have h : HasSum p 1 := by simpa only [h₀, mul_zero, exp_zero, mul_one] using hs 0
  have h₁ : HasSum (fun d : ℕ => p d * d) (deriv g 0) := by
    simpa only [mul_zero, exp_zero, mul_one] using tilt_deriv hs 0
  have h₂ : HasSum (fun d : ℕ => p d * (d:ℝ)^2) (deriv (deriv g) 0) := by
    simpa only [mul_zero, exp_zero, mul_one, mul_assoc, sq] using
      tilt_deriv (p := fun d => p d * d) (tilt_deriv hs) 0
  refine ⟨h₁,h₂,?_⟩
  have v := (h₂.sub (h₁.mul_right (2*deriv g 0))).add (h.mul_right ((deriv g 0)^2))
  rw [show deriv (deriv g) 0 - deriv g 0 * (2*deriv g 0) + 1 * (deriv g 0)^2 =
    deriv (deriv g) 0 - (deriv g 0)^2 by ring] at v
  refine v.congr_fun ?_
  intro d
  ring
theorem mean_variance (ht : 0 < t) :
    HasSum (fun d : ℕ => mass P t d * d) (deriv (psi P) (log t)) ∧
    HasSum (fun d : ℕ => mass P t d * (d:ℝ)^2)
      (deriv (psi P) (log t)^2 + deriv (deriv (psi P)) (log t)) ∧
    HasSum (fun d : ℕ => mass P t d * ((d:ℝ) - deriv (psi P) (log t))^2)
      (deriv (deriv (psi P)) (log t)) := by
  have h := tilt_moments (G_sum P ht) (G_zero P t)
  rwa [G_first, G_second, add_sub_cancel_left] at h
theorem taylor_distribution (z : ℝ) :
    let p (d : ℕ) := exp z ^ d * (iteratedDeriv d (B P) 0 / d.factorial) / B P (exp z)
    (∀ d, 0 ≤ p d) ∧ HasSum p 1 ∧
    HasSum (fun d : ℕ => p d * d) (deriv (psi P) z) ∧
    HasSum (fun d : ℕ => p d * ((d:ℝ) - deriv (psi P) z)^2) (deriv (deriv (psi P)) z) := by
  intro p
  have e : p = mass P (exp z) := by
    funext d
    rw [mass_coefficient P (exp_pos z), coefficient_taylor]
  rw [e]
  have h := mean_variance P (exp_pos z)
  rw [log_exp] at h
  exact ⟨mass_nonneg P (exp_pos z),mass_sum P (exp_pos z),h.1,h.2.2⟩
def familyB (l : ℕ) (g : List ℕ) (x : ℝ) :=
  (exp x - 1)^l * LogSwitch.coverProduct (exp x - 1) g
theorem family_moments (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    (hn : 0 < 2*l + g.sum) (z : ℝ) :
    let p (d : ℕ) := exp z ^ d *
      (iteratedDeriv d (familyB l g) 0 / d.factorial) / familyB l g (exp z)
    (∀ d, 0 ≤ p d) ∧ HasSum p 1 ∧
    HasSum (fun d : ℕ => p d * d) (deriv (SaddleFamily.field l g) z) ∧
    HasSum (fun d : ℕ => p d * ((d:ℝ) - deriv (SaddleFamily.field l g) z)^2)
      (deriv (deriv (SaddleFamily.field l g)) z) := by
  obtain ⟨R,_,_,hB,hψ⟩ := SaddleFamily.data l g hg hn
  have e : familyB l g = B R := funext fun x => (hB _).symm
  rw [e, ← hψ]
  exact taylor_distribution R z
def joint (t : ℝ) {k : ℕ} (v : Fin k → ℕ) :=
  ∏ i, positivePoisson t (v i)
def total {k : ℕ} (v : Fin k → ℕ) : ℕ := ∑ i, v i
theorem joint_nonneg (ht : 0 < t) {k : ℕ} (v : Fin k → ℕ) : 0 ≤ joint t v :=
  prod_nonneg fun _ _ => positive_nonneg ht _
theorem joint_zero (t : ℝ) {k : ℕ} (v : Fin k → ℕ) (i : Fin k) (hi : v i = 0) :
    joint t v = 0 :=
  prod_eq_zero (mem_univ i) (by simp [positivePoisson,hi])
theorem pair_sum {ι κ : Type} {p : ι → ℝ} {q : κ → ℝ} {a b : ℝ}
    (hp : HasSum p a) (hq : HasSum q b) :
    HasSum (fun x : ι × κ => p x.1 * q x.2) (a*b) :=
  hp.mul hq (summable_mul_of_summable_norm hp.summable.norm hq.summable.norm)
theorem tuple_sum {p : ℕ → ℝ} {a : ℝ} (hp : HasSum p a) (k : ℕ) :
    HasSum (fun v : Fin k → ℕ => ∏ i, p (v i)) (a^k) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have e : HasSum (fun x : ℕ × (Fin k → ℕ) => p x.1 * ∏ i, p (x.2 i)) (a*a^k) :=
      pair_sum (p := p) (q := fun v : Fin k → ℕ => ∏ i, p (v i)) hp ih
    rw [pow_succ']
    apply (Fin.consEquiv (fun _ : Fin (k+1) => ℕ)).hasSum_iff.mp
    refine e.congr_fun ?_
    intro v
    simp only [Function.comp_apply, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
theorem joint_sum (ht : 0 < t) (k : ℕ) :
    HasSum (fun v : Fin k → ℕ => joint t v) 1 := by
  simpa only [joint, one_pow] using tuple_sum (positive_sum ht) k
theorem joint_pgf (t s : ℝ) (k : ℕ) :
    HasSum (fun v : Fin k → ℕ => joint t v * s^(total v))
      (((exp (t*s)-1)/(exp t-1))^k) := by
  refine (tuple_sum (positive_pgf t s) k).congr_fun ?_
  intro v
  rw [joint, total, prod_mul_distrib, prod_pow_eq_pow_sum]
def totalMass (t : ℝ) (k d : ℕ) :=
  ∑' v : ((@total k) ⁻¹' {d}), joint t v.val
theorem totalMass_pgf (t s : ℝ) (k : ℕ) :
    HasSum (fun d => totalMass t k d * s^d) (((exp (t*s)-1)/(exp t-1))^k) := by
  refine ((joint_pgf t s k).tsum_fiberwise total).congr_fun ?_
  intro d
  rw [totalMass, ← tsum_mul_right]
  apply tsum_congr
  intro v
  rw [show total v.val = d from v.property]
theorem convolution_joint (t : ℝ) (k d : ℕ) :
    convolution t k d = ∑' v : ((@total k) ⁻¹' {d}), ∏ i, positivePoisson t (v.val i) := by
  have h := (scalar_series (fun s => convolution_pgf t s k)).eq_formalMultilinearSeries
    (scalar_series (fun s => totalMass_pgf t s k))
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ h) d
theorem mixture_joint (ht : 0 < t) (d : ℕ) :
    t^d * (iteratedDeriv d (B P) 0 / d.factorial) / B P t =
      ∑ i ∈ range (P.r+1), weight P t i *
        ∑' v : ((@total (P.m+i)) ⁻¹' {d}), ∏ j, positivePoisson t (v.val j) := by
  rw [← coefficient_taylor, ← mass_coefficient P ht, mass]
  exact sum_congr rfl fun i _ => congrArg (weight P t i * ·) (convolution_joint t _ d)
def packetVariance (t : ℝ) := packet t * (1+t) - (packet t)^2
def degreeVariance (P : Data) (y : ℝ) :=
  mom P 2 y / mom P 0 y - (mom P 1 y / mom P 0 y)^2
theorem packetVariance_deriv (ht : 0 < t) :
    HasDerivAt packet (packetVariance t / t) t := by
  have hy := pos_y ht
  have e : packetVariance t / t =
      (((1 * exp t + t * exp t) * (exp t - 1) - t * exp t * exp t) /
        (exp t - 1)^2) := by
    unfold packetVariance packet
    field_simp
  rw [e]
  exact ((hasDerivAt_id' t).fun_mul (hasDerivAt_exp t)).fun_div
    ((hasDerivAt_exp t).sub_const 1) hy.ne'
theorem degreeVariance_deriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt (degreeMean P) (degreeVariance P y / y) y := by
  have base := pos_base P hy.le
  have d := ((mom_deriv P 1 hy).fun_div (mom_deriv P 0 hy) base.ne').const_add (P.m:ℝ)
  convert d using 1
  · rfl
  unfold degreeVariance
  field_simp
theorem sum_index (ht : 0 < t) (k : ℕ) :
    ∑ i ∈ range (P.r+1), (i:ℝ)^k * weight P t i =
      mom P k (exp t - 1) / mom P 0 (exp t - 1) := by
  have hy := pos_y ht
  have base := pos_base P hy.le
  rw [mom, sum_div]
  apply sum_congr rfl
  intro i _
  rw [weight, B, Q, pow_add]
  field_simp
theorem degree_variance_sum (ht : 0 < t) :
    ∑ i ∈ range (P.r+1),
      weight P t i * (((P.m+i:ℕ):ℝ)-degreeMean P (exp t-1))^2 =
      degreeVariance P (exp t-1) := by
  let u := mom P 1 (exp t-1) / mom P 0 (exp t-1)
  have e (i : ℕ) :
      weight P t i * (((P.m+i:ℕ):ℝ)-degreeMean P (exp t-1))^2 =
        (i:ℝ)^2 * weight P t i - 2*u*((i:ℝ)^1 * weight P t i) + u^2 * weight P t i := by
    rw [Nat.cast_add, degreeMean]
    unfold u
    ring
  simp_rw [e]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    sum_index P ht 2, sum_index P ht 1, weight_sum P ht]
  unfold degreeVariance u
  ring
theorem total_variance (ht : 0 < t) :
    deriv (deriv (psi P)) (log t) = packetVariance t * degreeMean P (exp t - 1) +
      (packet t)^2 * degreeVariance P (exp t - 1) := by
  have e : deriv (psi P) = mean P ∘ exp := funext fun z => (psi_deriv P z).deriv
  have d := (packetVariance_deriv ht).fun_mul
    ((degreeVariance_deriv P (pos_y ht)).comp t ((hasDerivAt_exp t).sub_const 1))
  have h : HasDerivAt exp t (log t) := by simpa [Real.exp_log ht] using hasDerivAt_exp (log t)
  have k := d.comp_of_eq (log t) h (exp_log ht).symm
  rw [e]
  refine k.deriv.trans ?_
  simp only [Function.comp_apply]
  have hy := pos_y ht
  unfold packet
  field_simp
theorem conditional_moments (ht : 0 < t) {k : ℕ} (hk : 0 < k) :
    HasSum (fun d : ℕ => convolution t k d * d) (k * packet t) ∧
    HasSum (fun d : ℕ => convolution t k d * ((d:ℝ) - k * packet t)^2)
      (k * packetVariance t) := by
  let R : Data := ⟨k, 0, fun _ => 1, hk, one_pos, fun _ _ => zero_le_one⟩
  have w : weight R t 0 = 1 := by
    have e := weight_sum R ht
    rw [show R.r = 0 from rfl, sum_range_one] at e
    exact e
  have f : mass R t = convolution t k := by
    funext d
    rw [mass, show R.r = 0 from rfl, sum_range_one, w, one_mul]
    rfl
  have h := mean_variance R ht
  rw [f, total_variance R ht, (psi_deriv R _).deriv, exp_log ht] at h
  simpa [mean, degreeMean, degreeVariance, mom, R, mul_comm] using And.intro h.1 h.2.2
theorem positive_moments (ht : 0 < t) :
    HasSum (fun d : ℕ => positivePoisson t d * d) (packet t) ∧
    HasSum (fun d : ℕ => positivePoisson t d * ((d:ℝ) - packet t)^2)
      (packetVariance t) := by
  have h (s : ℝ) : HasSum (fun d => convolution t 1 d * s^d)
      ((exp (t*s)-1)/(exp t-1)) := by
    simpa only [pow_one] using convolution_pgf t s 1
  have e := (scalar_series h).eq_formalMultilinearSeries (scalar_series (positive_pgf t))
  have f : convolution t 1 = positivePoisson t :=
    FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ e
  simpa [f] using conditional_moments ht (k := 1) one_pos
theorem packetVariance_pos (ht : 0 < t) : 0 < packetVariance t := by
  obtain ⟨d, hd, hp⟩ := packet_deriv ht
  rw [hd.unique (packetVariance_deriv ht)] at hp
  simpa only [div_mul_cancel₀ _ ht.ne'] using mul_pos hp ht
theorem variance_lower (ht : 0 < t) :
    (P.m : ℝ) * packetVariance t ≤ deriv (deriv (psi P)) (log t) := by
  have hv : 0 ≤ degreeVariance P (exp t - 1) := by
    rw [← degree_variance_sum P ht]
    exact sum_nonneg fun i hi => mul_nonneg (weight_nonneg P ht i hi) (sq_nonneg _)
  rw [total_variance P ht, mul_comm (packetVariance t)]
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_right (degree_bounds P (pos_y ht).le).1 (packetVariance_pos ht).le)
    (mul_nonneg (sq_nonneg _) hv)
theorem family_bounds (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    {n : ℕ} (hn : 0 < n) (hn' : 2*l + g.sum = n) (ht : 0 < t) :
    (n:ℝ)/2 * (t / (1-exp (-t))) ≤ deriv (SaddleFamily.field l g) (log t) ∧
    deriv (SaddleFamily.field l g) (log t) ≤ ((n:ℝ)-l) * (t / (1-exp (-t))) ∧
    (n:ℝ)/2 * packetVariance t ≤ deriv (deriv (SaddleFamily.field l g)) (log t) := by
  have hp : packet t = t / (1-exp (-t)) := by
    have h : 1 - exp (-t) = (exp t - 1) / exp t := by
      rw [exp_neg, sub_div, div_self (exp_pos t).ne', one_div]
    rw [packet, h, div_div_eq_mul_div]
  have h := (SaddleFamily.real_axis l g hg hn hn').2.2.2 (log t)
  rw [exp_log ht, hp] at h
  refine ⟨h.1,h.2,?_⟩
  obtain ⟨R,m,_,_,hψ⟩ := SaddleFamily.data l g hg (by omega)
  have he := (SaddleFamily.factors_shape g hg).1
  have e : (R.m:ℝ) = (n:ℝ)/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast (show R.m*2=n by omega)
  rw [← e, ← hψ]
  exact variance_lower R ht
end
end Coupon.MixtureMoments
namespace Coupon.PoissonTransfer
open Real Filter MixtureMoments
noncomputable section
variable {μ r a : ℝ} {p : ℕ → ℝ} {d : ℕ}
theorem shift (μ : ℝ) (n : ℕ) :
    ((n:ℝ)+1) * poisson μ (n+1) = μ*poisson μ n := by
  rw [poisson,poisson,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  field_simp
theorem first (μ : ℝ) :
    HasSum (fun k : ℕ => (k:ℝ)*poisson μ k) μ := by
  have h : HasSum (fun k : ℕ => ((k+1:ℕ):ℝ)*poisson μ (k+1)) μ := by
    have e := (poisson_sum μ).mul_left μ
    rw [mul_one] at e
    apply e.congr
    intro s
    apply Finset.sum_congr rfl
    intro k _
    dsimp only
    rw [Nat.cast_add,Nat.cast_one,shift]
  simpa using (hasSum_nat_add_iff (f := fun k : ℕ => (k:ℝ)*poisson μ k) 1).mp h
theorem pair (μ : ℝ) :
    HasSum (fun k : ℕ => ((k:ℝ)-1)*k*poisson μ k) (μ^2) := by
  have h : HasSum (fun k : ℕ => (((k+1:ℕ):ℝ)-1)*((k+1:ℕ):ℝ)*poisson μ (k+1)) (μ^2) := by
    have e := (first μ).mul_left μ
    rw [← pow_two] at e
    apply e.congr
    intro s
    apply Finset.sum_congr rfl
    intro k _
    dsimp only
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,mul_assoc,shift]
    ring
  simpa using (hasSum_nat_add_iff (f := fun k : ℕ => ((k:ℝ)-1)*k*poisson μ k) 1).mp h
theorem variance (μ : ℝ) :
    HasSum (fun k : ℕ => ((k:ℝ)-μ)^2*poisson μ k) μ := by
  have e := ((pair μ).add ((first μ).mul_left (1-2*μ))).add ((poisson_sum μ).mul_left (μ^2))
  rw [show μ^2+(1-2*μ)*μ+μ^2*1 = μ by ring] at e
  apply e.congr
  intro s
  apply Finset.sum_congr rfl
  intro k _
  ring
theorem lower (hμ : 0 < μ) (hp : Monotone p) (pb : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
    (hs : HasSum (fun k => p k * poisson μ k) a) (hr : 0 < r) (hd : μ+r ≤ d) :
    a - μ / r^2 ≤ p d := by
  have e := (poisson_sum μ).mul_left (p d)
  rw [mul_one] at e
  rw [sub_le_iff_le_add]
  apply hasSum_le _ hs (e.add ((variance μ).div_const (r^2)))
  intro k
  rw [mul_div_right_comm,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (poisson_nonneg hμ k)
  by_cases h : k ≤ d
  · exact (hp h).trans (le_add_of_nonneg_right (by positivity))
  have hk : (d:ℝ) ≤ k := by exact_mod_cast (show d ≤ k by omega)
  have t : 1 ≤ ((k:ℝ)-μ)^2 / r^2 := by
    rw [one_le_div (by positivity)]
    exact pow_le_pow_left₀ hr.le (by linarith) _
  linarith [(pb k).2,(pb d).1]
theorem upper (hμ : 0 < μ) (hp : Monotone p) (pb : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
    (hs : HasSum (fun k => p k * poisson μ k) a) (hr : 0 < r) (hd : d+r ≤ μ) :
    p d ≤ a + μ / r^2 := by
  have e := (poisson_sum μ).mul_left (p d)
  rw [mul_one] at e
  apply hasSum_le _ e (hs.add ((variance μ).div_const (r^2)))
  intro k
  rw [mul_div_right_comm,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (poisson_nonneg hμ k)
  by_cases h : d ≤ k
  · exact (hp h).trans (le_add_of_nonneg_right (by positivity))
  have hk : (k:ℝ) ≤ d := by exact_mod_cast (show k ≤ d by omega)
  have t : 1 ≤ ((k:ℝ)-μ)^2 / r^2 := by
    rw [one_le_div (by positivity),sub_sq_comm]
    exact pow_le_pow_left₀ hr.le (by linarith) _
  linarith [(pb d).2,(pb k).1]
end
end Coupon.PoissonTransfer
namespace Coupon.PoissonCut
open Real Filter Finset MixtureMoments
open PoissonTransfer (shift first variance)
noncomputable section
theorem segment (s : Finset ℕ) (p : ℕ → ℝ) :
    HasSum (fun k => if k ∈ s then p k else 0) (∑ k ∈ s, p k) := by
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
    (s := s) (f := fun k => if k ∈ s then p k else 0) (fun k hk => by simp [hk])
  simpa only [Finset.sum_ite_mem,Finset.inter_self] using h
theorem mode {d : ℕ} (hd : 0 < d) (k : ℕ) :
    poisson d k ≤ poisson d d := by
  have p : (0:ℝ) < d := by exact_mod_cast hd
  have up (l : ℕ) (hl : l ≤ d) : ∀ j ≤ l, poisson d j ≤ poisson d l := by
    induction l with
    | zero => intro j hj; rw [show j = 0 by omega]
    | succ l ih =>
      intro j hj
      by_cases e : j = l+1
      · rw [e]
      apply (ih (by omega) j (by omega)).trans
      have x : (l:ℝ)+1 ≤ d := by exact_mod_cast hl
      apply (mul_le_mul_iff_right₀ (show (0:ℝ)<l+1 by positivity)).mp
      rw [shift]
      exact mul_le_mul_of_nonneg_right x (poisson_nonneg p _)
  rcases le_total k d with h|h
  · exact up d le_rfl _ h
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih =>
    apply le_trans _ ih
    apply (mul_le_mul_iff_right₀ (show (0:ℝ) < k+1 by positivity)).mp
    rw [shift]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ_of_le h) (poisson_nonneg p _)
def window (d : ℕ) :=
  (range (3*d+1)).filter (fun k : ℕ => |(k:ℝ)-d| ≤ 2*√(d:ℝ))
theorem window_mem {d k : ℕ} (hd : 0 < d) :
    k ∈ window d ↔ |(k:ℝ)-d| ≤ 2*√(d:ℝ) := by
  rw [window,mem_filter,mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have u : √(d:ℝ) ≤ d := by
    have m : (1:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ d by positivity)]
  have q : (k:ℝ) ≤ 3*d := by linarith [(abs_le.mp h).2]
  exact Nat.lt_succ_of_le (by exact_mod_cast q)
theorem concentration {d : ℕ} (hd : 0 < d) :
    (3:ℝ)/4 ≤ ∑ k ∈ window d, poisson d k := by
  have p : (0:ℝ) < d := by exact_mod_cast hd
  have a : 1 ≤ (∑ k ∈ window d, poisson d k) + d/(4*(d:ℝ)) := by
    apply hasSum_le _ (poisson_sum (d:ℝ)) ((segment _ _).add ((variance d).div_const (4*d)))
    intro k
    have pk := poisson_nonneg p k
    by_cases h : k ∈ window d
    · rw [ite_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
    rw [ite_eq_right h,zero_add,le_div_iff₀ (by positivity),mul_comm (poisson d k)]
    apply mul_le_mul_of_nonneg_right _ pk
    have hm := lt_of_not_ge (mt (window_mem hd).mpr h)
    have y := pow_le_pow_left₀ (by positivity) hm.le 2
    rw [sq_abs,mul_pow,Real.sq_sqrt p.le] at y
    linarith
  rw [show (d:ℝ)/(4*d)=1/4 by field_simp] at a
  linarith
theorem truncation {t : ℝ} {L : ℕ} (ht : 0 < t) (hL : 0 < L) :
    1 ≤ (∑ k ∈ Icc 1 L, poisson t k) + exp (-t) + t/L := by
  apply hasSum_le _ (poisson_sum t)
    (((segment (Icc 1 L) (poisson t)).add (hasSum_ite_eq 0 (exp (-t)))).add
      ((first t).div_const (L:ℝ)))
  intro k
  have pk := poisson_nonneg ht k
  by_cases e : k = 0
  · subst k
    simp [poisson]
  rw [ite_eq_right e,add_zero]
  by_cases h : k ∈ Icc 1 L
  · rw [ite_eq_left h];exact le_add_of_nonneg_right (by positivity)
  rw [ite_eq_right h,zero_add,le_div_iff₀ (by positivity),mul_comm (poisson t k)]
  rw [mem_Icc] at h
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show L ≤ k by omega)) pk
theorem half_exp {t : ℝ} {L : ℕ} (ht : 0 < t) (hL : 0 < L)
    (h₀ : 10 ≤ exp t) (h₁ : 5*t ≤ 2*L) :
    exp t / 2 ≤ ∑ k ∈ Icc 1 L, t^k/k.factorial := by
  have a := truncation ht hL
  have p := exp_pos t
  have b : exp (-t) ≤ 1/10 := by
    rw [exp_neg,inv_eq_one_div,div_le_div_iff₀ p (by norm_num)]
    linarith
  have c : t/L ≤ 2/5 := by rw [div_le_iff₀ (by positivity)];linarith
  have e : 1/2 ≤ ∑ k ∈ Icc 1 L, poisson t k := by linarith
  simp only [poisson] at e
  rw [← Finset.mul_sum,exp_neg,← div_eq_inv_mul] at e
  linarith [(le_div_iff₀ p).mp e]
end
end Coupon.PoissonCut
namespace Coupon.TailWindow
open Real Filter Finset
open scoped Topology
noncomputable section
def start (n : ℕ) (B : ℝ) := ⌈n*(log n+B)/2⌉₊
def cut (n : ℕ) := ⌈5*log n⌉₊
def rate (n N : ℕ) (B : ℝ) := ((start n B - 2*cut n - N : ℕ):ℝ)/N
theorem numeric (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < cut n ∧ 0 < n ∧
    ∀ N : ℕ, n ≤ 2*N → N ≤ n →
      0 < rate n N B ∧ 10 ≤ exp (rate n N B) ∧
      5*rate n N B ≤ 2*cut n ∧ (log n+B)/2-3/2 ≤ rate n N B := by
  have v : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have L : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 16,L.eventually (eventually_gt_atTop (24+|B|)),
    v.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/40))] with n hn l t
  change 24+|B| < log n at l
  change log n/(n:ℝ) < 1/40 at t
  have np : (16:ℝ) < n := by exact_mod_cast hn
  have p : (0:ℝ) < n := by linarith
  have low : 24 < log n + B := by linarith [neg_le_abs B]
  have high : log n + B < 2*log n := by linarith [le_abs_self B]
  have cl : 5*log n ≤ (cut n:ℝ) := Nat.le_ceil _
  have ch : (cut n:ℝ) < 5*log n+1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ 5*log n)
  have sl : (n:ℝ)*(log n+B)/2 ≤ start n B := Nat.le_ceil _
  have sh : (start n B:ℝ) < n*(log n+B)/2+1 :=
    Nat.ceil_lt_add_one (by
      have h : 0 < log n+B := by linarith
      positivity)
  have hcut : 0 < (cut n:ℝ) := by linarith
  refine ⟨by exact_mod_cast hcut,by omega,?_⟩
  intro N h h'
  have pp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have x : (n:ℝ) ≤ 2*N := by exact_mod_cast h
  have y : (N:ℝ) ≤ n := by exact_mod_cast h'
  have rem : 2*(cut n:ℝ) ≤ (n:ℝ)/2 := by linarith [(div_lt_iff₀ p).mp t]
  have scale : 2*cut n + N ≤ start n B := by
    have q : 2*(cut n:ℝ) + N ≤ start n B := by
      nlinarith [mul_lt_mul_of_pos_left low p]
    exact_mod_cast q
  have eq : rate n N B = ((start n B:ℝ)-2*cut n-N)/N := by
    unfold rate
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
  have lb : (log n+B)/2-3/2 ≤ rate n N B := by
    rw [eq,le_div_iff₀ pp]
    linarith [mul_le_mul_of_nonneg_left y (show 0 ≤ (log n+B)/2-1/2 by linarith)]
  have ub : rate n N B ≤ log n+B := by
    rw [eq,div_le_iff₀ pp]
    have pn : 1 ≤ (N:ℝ) := by linarith
    linarith [mul_le_mul_of_nonneg_right x (show 0 ≤ log n+B by linarith)]
  exact ⟨by linarith,by linarith [Real.add_one_le_exp (rate n N B)],by linarith,lb⟩
theorem tail (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ 2*N → N ≤ n →
      let v := rate n N B
      let S := ∑ k ∈ Icc 1 (cut n), v^k/k.factorial
      exp v/2 ≤ S ∧ n ≤ 4*exp (3-B)*S^2 := by
  filter_upwards [numeric B] with n hn
  intro N l u
  obtain ⟨p,h,h',q⟩ := hn.2.2 N l u
  let v := rate n N B
  let S := ∑ k ∈ Icc 1 (cut n), v^k/k.factorial
  have a : exp v/2 ≤ S := PoissonCut.half_exp p hn.1 h h'
  refine ⟨a,?_⟩
  have x : (n:ℝ) ≤ exp (3-B)*(exp v)^2 := by
    rw [sq,← exp_add,← exp_add,← Real.log_le_iff_le_exp (by exact_mod_cast hn.2.1)]
    unfold v
    linarith
  have b := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ exp v/2 by positivity) a 2) (exp_pos (3-B)).le
  change (n:ℝ) ≤ 4*exp (3-B)*S^2
  linarith
end
end Coupon.TailWindow
namespace Coupon.OuterUniform
open Real Set Metric UniformSaddle SaddleRelative SaddleArcs SaddleDecay
open ContourAnalytic LogConjugate
noncomputable section
theorem outside {a C u c δ ε : ℝ} (S : Settings C u c δ ε)
    {d : ℝ} (hd : 0 < d) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧
    ∀ {n l : ℕ} {g : List ℕ} {A : List ℝ} {x : Ici a → ℝ} {Z : ℂ → ℂ},
    Model a u c δ n l g A x Z → ∀ α ∈ window a C η n,
    ∀ θ : ℝ, d ≤ (1+α.re)*|θ| → |θ| ≤ π →
    ∀ (s : Finset ℕ) (p : ℕ → ℝ), (∀ j ∈ s, 0 ≤ p j) →
    (∀ j ∈ s, n ≤ 2*j) →
    let t := Complex.exp (Z α)
    ‖integrand (B A) (OuterIntegral.sumExp s p) (Complex.exp ∘ Z) n α θ‖ ≤
      (∑ j ∈ s, p j * (Real.exp ‖t‖-1)^j) / ‖B A (‖t‖:ℂ)‖ *
      Real.exp (-(n:ℝ)*(beta u/4)*(1+α.re)*θ^2) := by
  have hu := S.upos
  have hc := S.cpos
  have hb : 0 < beta u := by unfold beta; positivity
  have hk : 0 < cost u c := by
    have p := coef_pos hu 2
    unfold cost
    positivity
  obtain ⟨e,he,h₀,h₁,h₂,_⟩ := RelativeError.width hc (half_pos hd) hb hk
  refine ⟨min ε e,lt_min S.epos he,min_le_left _ _,?_⟩
  intro n l g A x Z M α hα θ ht ht' s p hp hm
  obtain ⟨m,rfl⟩ := even_count M
  obtain ⟨i,_,hi⟩ := hα
  have hε := ball_subset_ball (min_le_left ε e) hi
  obtain ⟨hH,_,hx',_,data⟩ := M.bounds.2 i
  obtain ⟨mem,_,_,_,hii,_⟩ := data α (ball_subset_ball S.inverse hε)
  have hZ : ‖Z α-(x i:ℂ)‖ < 1/64 := by
    rw [mem_ball,dist_eq_norm] at mem
    exact mem.trans_le (tiny hH S.dpos S.small)
  have hdist : ‖α-(centers a i:ℂ)‖ ≤ e := by
    rw [mem_ball,dist_eq_norm] at hi
    exact hi.le.trans (min_le_right _ _)
  have ha : |α.im| ≤ e := by
    simpa using (Complex.abs_im_le_norm (α-(centers a i:ℂ))).trans hdist
  have hpos : 0 < size a i := lt_of_lt_of_le zero_lt_one hH
  have him := hii.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
  have hscale := (scales i hH hε S.half).2.2
  have cut : d/2 ≤ size a i * |θ| := by
    linarith only [ht,mul_le_mul_of_nonneg_right hscale (abs_nonneg θ)]
  have b := SaddleDecay.outside hu hc hH (M.centers_eq i).2 hx' M.range
    (show A.length ≤ 2*m by rw [M.length]; omega) hZ him ha (half_pos hd) h₀ h₁ h₂ cut ht'
    s p hp (fun j hj => by have := hm j hj; omega)
  dsimp only
  rw [Complex.norm_exp]
  apply b.trans
  apply mul_le_mul_of_nonneg_left
  · rw [Real.exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
    change -(2*(m:ℝ))*beta u*size a i*θ^2/2 ≤ _
    linarith only [mul_le_mul_of_nonneg_left hscale
      (show 0 ≤ (m:ℝ)*beta u*θ^2 by positivity)]
  · have h : 0 ≤ Real.exp (Real.exp (Z α).re)-1 :=
      sub_nonneg.mpr (Real.one_le_exp_iff.mpr (Real.exp_pos _).le)
    exact div_nonneg (Finset.sum_nonneg fun j hj => mul_nonneg (hp j hj)
      (pow_nonneg h _)) (norm_nonneg _)
end
end Coupon.OuterUniform
namespace Coupon.GraphField
open Real Set Metric SaddleFamily UniformSaddle LogConjugate DiskEstimates
noncomputable section
def f (g : List ℕ) := field 0 g
def pad (w v : List ℕ) (m : ℕ) := LogSwitch.copies w m ++ v
theorem size_pad (w v : List ℕ) (m : ℕ) :
    (pad w v m).sum = m*w.sum + v.sum := by
  rw [pad,List.sum_append,(LogSwitch.sizes_copies w m).1,Nat.mul_comm]
theorem append_even {w v : List ℕ} (hw : even w) (hv : even v) : even (w++v) := by
  intro j hj
  exact (List.mem_append.mp hj).elim (hw j) (hv j)
theorem copies_even {w : List ℕ} (hw : even w) (m : ℕ) :
    even (LogSwitch.copies w m) := by
  induction m with
  | zero => simp [LogSwitch.copies,even]
  | succ m ih => exact append_even ih hw
theorem pad_even {w v : List ℕ} (hw : even w) (hv : even v) (m : ℕ) :
    even (pad w v m) := append_even (copies_even hw m) hv
theorem positive {g : List ℕ} (hg : even g) (t : ℝ) :
    0 < LogSwitch.coverProduct (Real.exp (Real.exp t)-1) g := by
  obtain ⟨A,_,ha,hp⟩ := FamilyFactors.product 0 g hg
  have h := hp (Real.exp (Real.exp t)-1)
  simp only [pow_zero,one_mul,sub_add_cancel] at h
  rw [h]
  exact (FamilyFactors.log_factors A ha t).1
theorem append_field {w v : List ℕ} (hw : even w) (hv : even v) (t : ℝ) :
    f (w++v) t = f w t + f v t := by
  simp only [f,field,pow_zero,one_mul]
  rw [show ∀ y : ℝ, LogSwitch.coverProduct y (w++v) =
      LogSwitch.coverProduct y w * LogSwitch.coverProduct y v from
    fun y => by simp [LogSwitch.coverProduct],Real.log_mul (positive hw t).ne' (positive hv t).ne']
theorem padded_field {w v : List ℕ} (hw : even w) (hv : even v) (m : ℕ) :
    f (pad w v m) = fun t => (m:ℝ)*f w t + f v t := by
  funext t
  rw [pad,append_field (copies_even hw m) hv]
  congr 1
  induction m with
  | zero => simp [LogSwitch.copies,f,field,LogSwitch.coverProduct]
  | succ k ih =>
    rw [LogSwitch.copies,append_field (copies_even hw k) hw,ih,Nat.cast_succ]
    ring
theorem analytic_model {g : List ℕ} (hg : even g) :
    ∃ A : List ℝ, A.length = g.sum ∧ (∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) ∧
      ∀ t : ℝ, F A t = (f g t:ℂ) := by
  obtain ⟨A,h,hA,q⟩ := FamilyFactors.expand 0 g hg
  refine ⟨A,by simpa using h,hA,fun t => ?_⟩
  rw [real_val A hA t,f,q]
theorem regular {g : List ℕ} (hg : even g) (t : ℝ) :
    DifferentiableAt ℝ (f g) t ∧ DifferentiableAt ℝ (deriv (f g)) t ∧
    DifferentiableAt ℝ (deriv (deriv (f g))) t := by
  obtain ⟨A,_,ha,e⟩ := analytic_model hg
  have h := (hol A ha t).analyticOnNhd isOpen_ball (t:ℂ)
    (mem_ball_self (by norm_num))
  have ef (x : ℝ) := restrict_deriv
    ((hol A ha x).differentiableAt (ball_mem_nhds _ (by norm_num))) e
  have obs {P : ℂ → ℂ} {Q : ℝ → ℝ} (hp : AnalyticAt ℂ P t)
      (eq : ∀ x : ℝ, P x = (Q x : ℂ)) : DifferentiableAt ℝ Q t := by
    have d : HasDerivAt Q (deriv P t).re t := by
      simpa only [eq,Complex.ofReal_re] using
        hp.differentiableAt.hasDerivAt.real_of_complex (z := t)
    exact d.differentiableAt
  exact ⟨obs h e, obs h.deriv ef, obs h.deriv.deriv (restrict_second (hol A ha) e)⟩
theorem derivatives {u T t : ℝ} (hu : 0 < u) (ht : u ≤ exp t) (ht' : exp t ≤ 2*T)
    {g : List ℕ} (hg : even g) :
    |deriv (f g) t| ≤ coef u 1*g.sum*T ∧
    |deriv (deriv (f g)) t| ≤ coef u 2*g.sum*T ∧
    |deriv (deriv (deriv (f g))) t| ≤ coef u 3*g.sum*T := by
  obtain ⟨A,hL,ha,e⟩ := analytic_model hg
  have a := (hol A ha t).analyticOnNhd isOpen_ball (t:ℂ)
    (mem_ball_self (by norm_num))
  have j₁ := restrict_deriv a.differentiableAt e
  have j₂ := restrict_second (hol A ha) e
  have j₃ := restrict_deriv a.deriv.deriv.differentiableAt j₂
  have b (k : ℕ) := majorant hu ht ht' A ha hL.le
    (show ‖(t:ℂ)-(t:ℂ)‖ < 1/32 by simp) k
  refine ⟨?_,?_,?_⟩
  · simpa only [iteratedDeriv_succ,iteratedDeriv_zero,j₁,Complex.norm_real,Real.norm_eq_abs]
      using b (0+1)
  · have e₂ : iteratedDeriv 2 (F A) t = ((deriv (deriv (f g)) t:ℝ):ℂ) := by
      simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using j₂ t
    simpa only [e₂,Complex.norm_real,Real.norm_eq_abs] using b 2
  · have e₃ : iteratedDeriv 3 (F A) t = ((deriv (deriv (deriv (f g))) t:ℝ):ℂ) := by
      simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using j₃
    simpa only [e₃,Complex.norm_real,Real.norm_eq_abs] using b 3
def floor (u : ℝ) := u * VarianceLower.factor u / 2
theorem floor_pos {u : ℝ} (hu : 0 < u) : 0 < floor u := by
  have p := VarianceLower.factor_pos hu
  unfold floor
  positivity
theorem lower {u t : ℝ} (hu : 0 < u) (ht : u ≤ exp t)
    {g : List ℕ} (hg : even g) (hn : 0 < g.sum) :
    floor u * g.sum ≤ deriv (deriv (f g)) t := by
  obtain ⟨P,pm,_,_,q⟩ := data 0 g hg (by omega)
  have he := (factors_shape g hg).1
  have em : (g.sum:ℝ) = 2*(P.m:ℝ) := by exact_mod_cast (show g.sum = 2*P.m by omega)
  unfold f
  rw [← q,em]
  apply le_trans _ (VarianceLower.psi_lower P t hu ht)
  change floor u * _ ≤ (P.m:ℝ)*exp t*VarianceLower.factor u
  unfold floor
  have hp := VarianceLower.factor_pos hu
  linarith only [mul_le_mul_of_nonneg_left ht
    (show 0 ≤ (P.m:ℝ)*VarianceLower.factor u by positivity)]
theorem pad_deriv {w v : List ℕ} (hw : even w) (hv : even v) (m : ℕ) :
    deriv (f (pad w v m)) = fun t => (m:ℝ)*deriv (f w) t + deriv (f v) t := by
  rw [padded_field hw hv m]
  funext t
  exact ((((regular hw t).1.hasDerivAt).const_mul (m:ℝ)).add
    (regular hv t).1.hasDerivAt).deriv
theorem pad_second {w v : List ℕ} (hw : even w) (hv : even v) (m : ℕ) :
    deriv (deriv (f (pad w v m))) =
      fun t => (m:ℝ)*deriv (deriv (f w)) t + deriv (deriv (f v)) t := by
  rw [pad_deriv hw hv m]
  funext t
  exact ((((regular hw t).2.1.hasDerivAt).const_mul (m:ℝ)).add
    (regular hv t).2.1.hasDerivAt).deriv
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
theorem mvt {F D : ℝ → ℝ} {x y : ℝ}
    (hd : ∀ t ∈ uIcc x y, HasDerivAt F (D t) t) :
    ∃ t ∈ uIcc x y, F y - F x = D t * (y-x) := by
  obtain ⟨t, ht, he⟩ := domain_mvt
    (fun s hs => (hd s hs).hasFDerivAt.hasFDerivWithinAt)
    (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  rw [segment_eq_uIcc] at ht
  exact ⟨t, ht, by simpa [mul_comm] using he⟩
theorem value_deriv {f g : ℝ → ℝ} {M d x y : ℝ}
    (hf : twice f x y) (hg : twice g x y) (t : ℝ) (ht : t ∈ uIcc x y) :
    HasDerivAt (value f g M d) (score f g M d t) t := by
  have hm := ((hf t ht).1.hasDerivAt.const_mul M)
  have hl := (hasDerivAt_id' t).const_mul d
  rw [mul_one] at hl
  rw [score, add_sub_right_comm]
  exact (hm.sub hl).add (hg t ht).1.hasDerivAt
theorem score_deriv {f g : ℝ → ℝ} {M d x y : ℝ}
    (hf : twice f x y) (hg : twice g x y) (t : ℝ) (ht : t ∈ uIcc x y) :
    HasDerivAt (score f g M d) (variance f g M t) t :=
  ((((hf t ht).2.hasDerivAt.const_mul M).add (hg t ht).2.hasDerivAt).sub_const d)
theorem residual {f g : ℝ → ℝ} {M b α d x w K₁ K₂ : ℝ}
    (hx : deriv f x = b*α) (hd : |d-M*b*α| ≤ K₁*w) (hg : |deriv g x| ≤ K₂*w) :
    |score f g M d x| ≤ (K₁+K₂)*w := by
  rw [score, hx, show M * (b*α) + deriv g x - d = -(d-M*b*α) + deriv g x by ring,
      add_mul]
  exact (abs_add_le _ _).trans (add_le_add (by rwa [abs_neg]) hg)
theorem base_variation {f : ℝ → ℝ} {x y M C R : ℝ}
    (hs : ∀ t ∈ uIcc x y, DifferentiableAt ℝ (deriv (deriv f)) t)
    (hb : ∀ t ∈ uIcc x y, |M*deriv (deriv (deriv f)) t| ≤ C*R) :
    |baseVar f M y - baseVar f M x| ≤ C*R*|y-x| := by
  obtain ⟨t, ht, he⟩ := mvt (F := baseVar f M)
    (D := fun t => M*deriv (deriv (deriv f)) t) (x := x) (y := y)
    (fun t ht => (hs t ht).hasDerivAt.const_mul M)
  rw [he, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb t ht) (abs_nonneg _)
theorem displacement {D V : ℝ → ℝ} {x y c R K w : ℝ}
    (hc : 0 < c) (hR : 0 < R)
    (hd : ∀ t ∈ uIcc x y, HasDerivAt D (V t) t)
    (hv : ∀ t ∈ uIcc x y, c*R ≤ V t)
    (hx : |D x| ≤ K*w) (hy : D y = 0) :
    |y-x| ≤ (K/c)*w/R := by
  obtain ⟨t, ht, he⟩ := mvt hd
  have hp : 0 < V t := (mul_pos hc hR).trans_le (hv t ht)
  have h := congrArg abs he
  rw [hy, zero_sub, abs_neg, abs_mul, abs_of_pos hp] at h
  have hb := mul_le_mul_of_nonneg_right (hv t ht) (abs_nonneg (y-x))
  have hle : c*R*|y-x| ≤ K*w := hb.trans (h.symm.le.trans hx)
  rw [show K/c*w/R = K*w/(c*R) by ring, le_div_iff₀ (mul_pos hc hR), mul_comm]
  exact hle
theorem stationary_change {F D V : ℝ → ℝ} {x y c R K w : ℝ}
    (hc : 0 < c) (hR : 0 < R)
    (hf : ∀ t ∈ uIcc x y, HasDerivAt F (D t) t)
    (hd : ∀ t ∈ uIcc x y, HasDerivAt D (V t) t)
    (hv : ∀ t ∈ uIcc x y, c*R ≤ V t)
    (hx : |D x| ≤ K*w) (hy : D y = 0) :
    |F y - F x| ≤ (K^2/c)*w^2/R := by
  have hm : MonotoneOn D (uIcc x y) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_uIcc x y) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => (mul_pos hc hR).le.trans (hv t (interior_subset ht)))
  obtain ⟨t, ht, he⟩ := mvt hf
  have hdt := hm.mapsTo_uIcc ht
  rw [hy, mem_uIcc] at hdt
  have hk := (abs_nonneg _).trans hx
  have hbound : |D t| ≤ K*w := by
    rw [abs_le] at hx ⊢
    rcases hdt with h|h <;> constructor <;> linarith
  rw [he, abs_mul]
  exact (mul_le_mul hbound (displacement hc hR hd hv hx hy)
    (abs_nonneg _) hk).trans_eq (by ring)
theorem log_distance {L u v : ℝ} (hL : 0 < L) (hu : L ≤ u) (hv : L ≤ v) :
    |Real.log v - Real.log u| ≤ |v-u|/L := by
  have hlo (t : ℝ) (ht : t ∈ uIcc u v) : L ≤ t := by
    rcases mem_uIcc.mp ht with h | h
    · exact hu.trans h.1
    · exact hv.trans h.1
  obtain ⟨t, ht, he⟩ := mvt (F := Real.log) (D := fun t => t⁻¹)
    (x := u) (y := v) (fun t ht => Real.hasDerivAt_log (hL.trans_le (hlo t ht)).ne')
  have hpos := hL.trans_le (hlo t ht)
  rw [he, abs_mul, abs_of_pos (inv_pos.mpr hpos), inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hL (hlo t ht)
theorem log_relative {T ε : ℝ} (h : |T-1| ≤ ε) (he : ε ≤ 1/2) :
    0 < T ∧ |Real.log T| ≤ 2*ε := by
  have hlo : 1/2 ≤ T := by linarith [(abs_le.mp h).1]
  have hd := log_distance (by norm_num : (0 : ℝ) < 1/2)
    (by norm_num : (1:ℝ)/2 ≤ 1) hlo
  rw [Real.log_one, sub_zero] at hd
  exact ⟨by linarith, by linarith⟩
theorem log_normalization {V J ε : ℝ} (hv : 0 < V)
    (h : |J * √(2*π*V) - 1| ≤ ε) (he : ε ≤ 1/2) :
    0 < J ∧ |Real.log J + (1/2)*Real.log (2*π*V)| ≤ 2*ε := by
  have hp : 0 < 2*π*V := by positivity
  have hs := Real.sqrt_pos.mpr hp
  obtain ⟨hj, hl⟩ := log_relative h he
  have hj' : 0 < J := pos_of_mul_pos_left hj hs.le
  rw [Real.log_mul hj'.ne' hs.ne', Real.log_sqrt hp.le] at hl
  exact ⟨hj', by rwa [one_div, inv_mul_eq_div]⟩
theorem base_lower {f g : ℝ → ℝ} {M x c C R w : ℝ}
    (hv : c*R ≤ variance f g M x) (hg : |deriv (deriv g) x| ≤ C*w)
    (hsmall : C*w ≤ c*R/2) : c*R/2 ≤ baseVar f M x := by
  unfold variance at hv
  linarith [(abs_le.mp hg).2]
theorem variance_change {f g : ℝ → ℝ} {M x y c C R w K : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hxy : |y-x| ≤ (K/c)*w/R)
    (hb : |baseVar f M y - baseVar f M x| ≤ C*R*|y-x|)
    (hg : |deriv (deriv g) y| ≤ C*w) :
    |variance f g M y - baseVar f M x| ≤ C*(1+K/c)*w := by
  have h := hb.trans (mul_le_mul_of_nonneg_left hxy (mul_nonneg hC hR.le))
  rw [variance, add_sub_right_comm]
  exact ((abs_add_le _ _).trans (add_le_add h hg)).trans_eq (by field_simp; ring)
theorem log_variance {u v c C K R w : ℝ}
    (hc : 0 < c) (hR : 0 < R) (hu : c*R/2 ≤ u) (hv : c*R ≤ v)
    (h : |v-u| ≤ C*(1+K/c)*w) :
    |(1/2)*Real.log (2*π*v) - (1/2)*Real.log (2*π*u)| ≤
      (C*(1+K/c)/c)*w/R := by
  have hp := mul_pos hc hR
  have hp' : 0 < c*R/2 := half_pos hp
  have hu' := hp'.trans_le hu
  have hv' := hp.trans_le hv
  have hpi : 0 < 2*π := by positivity
  have hh := log_distance hp' hu (show c*R/2 ≤ v by linarith)
  rw [← mul_sub, Real.log_mul hpi.ne' hv'.ne', Real.log_mul hpi.ne' hu'.ne',
      add_sub_add_left_eq_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have h₁ := hh.trans (div_le_div_of_nonneg_right h hp'.le)
  exact (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)
def mainTerm (f g : ℝ → ℝ) (M d x : ℝ) :=
  value f g M d x - (1/2)*Real.log (2*π*baseVar f M x)
def budget (c C K : ℝ) : ℝ := K^2/c + C*(1+K/c)/c
theorem budget_nonneg {c C K : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    0 ≤ budget c C K := by unfold budget; positivity
theorem combine {A B U V J Q c C K R w ε : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K) (hR : 0 < R) (hw : 1 ≤ w)
    (hstationary : |B-A| ≤ (K^2/c)*w^2/R)
    (hvariance : |V-U| ≤ C*(1+K/c)*w) (hu : c*R/2 ≤ U) (hv : c*R ≤ V)
    (hrel : |J*√(2*π*V) - 1| ≤ ε) (herr : ε ≤ 1/2)
    (heq : Q = Real.exp B * J) :
    0 < J ∧ 0 < Q ∧
    |Real.log Q - (A - (1/2)*Real.log (2*π*U))| ≤ budget c C K * w^2/R + 2*ε := by
  obtain ⟨hj, hlog⟩ := log_normalization ((mul_pos hc hR).trans_le hv) hrel herr
  have hl := log_variance hc hR hu hv hvariance
  have hle : w ≤ w^2 := by nlinarith
  have hl' := hl.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ C*(1+K/c)/c)) hR.le)
  refine ⟨hj, heq.symm ▸ mul_pos (Real.exp_pos _) hj, ?_⟩
  rw [heq, Real.log_mul (Real.exp_pos _).ne' hj.ne', Real.log_exp]
  unfold budget
  rw [add_mul, add_div]
  rw [abs_le] at hstationary hlog hl' ⊢
  constructor <;> linarith
theorem padding_of_residual {f g : ℝ → ℝ} {M d x y c C K R w ε J Q : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K) (hR : 0 < R) (hw : 1 ≤ w)
    (hf : twice f x y) (hg : twice g x y)
    (hx : |score f g M d x| ≤ K*w) (hy : score f g M d y = 0)
    (hv : ∀ t ∈ uIcc x y, c*R ≤ variance f g M t)
    (hb : |baseVar f M y - baseVar f M x| ≤ C*R*|y-x|)
    (hg₂ : ∀ t ∈ uIcc x y, |deriv (deriv g) t| ≤ C*w)
    (hsmall : C*w ≤ c*R/2)
    (hrel : |J*√(2*π*variance f g M y) - 1| ≤ ε) (herr : ε ≤ 1/2)
    (heq : Q = Real.exp (value f g M d y) * J) :
    |y-x| ≤ (K/c)*w/R ∧ 0 < J ∧ 0 < Q ∧
    |Real.log Q - mainTerm f g M d x| ≤ budget c C K * w^2/R + 2*ε := by
  have hD := score_deriv (M := M) (d := d) hf hg
  have hxy := displacement hc hR hD hv hx hy
  have hA := stationary_change hc hR (value_deriv hf hg) hD hv hx hy
  have hV := variance_change hR hC hxy hb (hg₂ y right_mem_uIcc)
  have hU := base_lower (hv x left_mem_uIcc) (hg₂ x left_mem_uIcc) hsmall
  exact ⟨hxy, combine hc hC hK hR hw hA hV hU (hv y right_mem_uIcc) hrel herr heq⟩
theorem rescale {M R D L w : ℝ} (hm : 0 < M) (hmr : M ≤ R)
    (hD : 0 ≤ D) (hL : 0 ≤ L) :
    D*w^2/R + 2*(L/√R) ≤ D*w^2/M + 2*L/√M := by
  rw [mul_div_assoc 2 L]
  exact add_le_add
    (div_le_div_of_nonneg_left (mul_nonneg hD (sq_nonneg w)) hm hmr)
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hL (Real.sqrt_pos.mpr hm) (Real.sqrt_le_sqrt hmr))
      (by norm_num))
theorem padding_real {f g : ℝ → ℝ} {M b α d x y c C K₁ K₂ L w J Q : ℝ}
    (hM : 0 < M) (hb : 1 ≤ b) (hw : 1 ≤ w)
    (hc : 0 < c) (hC : 0 ≤ C) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hL : 0 ≤ L)
    (hf : twice f x y) (hg : twice g x y)
    (hx : deriv f x = b*α) (hd : |d-M*b*α| ≤ K₁*w) (hg₁ : |deriv g x| ≤ K₂*w)
    (hy : M*deriv f y + deriv g y = d)
    (hv : ∀ t ∈ uIcc x y, c*(M*b) ≤ variance f g M t)
    (hf₃ : ∀ t ∈ uIcc x y, DifferentiableAt ℝ (deriv (deriv f)) t)
    (h₃ : ∀ t ∈ uIcc x y, |M*deriv (deriv (deriv f)) t| ≤ C*(M*b))
    (hg₂ : ∀ t ∈ uIcc x y, |deriv (deriv g) t| ≤ C*w)
    (hsmall : C*w ≤ c*(M*b)/2)
    (hrel : |J*√(2*π*variance f g M y) - 1| ≤ L/√(M*b))
    (herr : L/√(M*b) ≤ 1/2)
    (heq : Q = Real.exp (value f g M d y) * J) :
    |y-x| ≤ ((K₁+K₂)/c)*w/(M*b) ∧ 0 < J ∧ 0 < Q ∧
    |Real.log Q - mainTerm f g M d x| ≤
      budget c C (K₁+K₂) * w^2/M + 2*L/√M := by
  have hr := le_mul_of_one_le_right hM.le hb
  have hk := add_nonneg hK₁ hK₂
  obtain ⟨hxy, hj, hq, h⟩ := padding_of_residual hc hC hk (hM.trans_le hr) hw hf hg
    (residual hx hd hg₁) (sub_eq_zero.mpr hy) hv (base_variation hf₃ h₃)
    hg₂ hsmall hrel herr heq
  exact ⟨hxy, hj, hq, h.trans (rescale hM hr (budget_nonneg hc hC hk) hL)⟩
open scoped ComplexConjugate
open ExactInterpolation
theorem axis_reflection {B : ℂ → ℂ} (hB : Differentiable ℂ B)
    (hr : ∀ t : ℝ, 0 < t → conj (B t) = B t) (z : ℂ) :
    B (conj z) = conj (B z) := by
  have hD : Differentiable ℂ (conj ∘ B ∘ conj) := by
    intro t
    simpa only [starRingEnd_self_apply] using (hB (conj t)).conj_conj
  have hEq : EqOn B (conj ∘ B ∘ conj) univ := by
    apply (hB.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_mem_closure
      (hD.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ (0 : ℂ))
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hhalf := half_pos hε
    refine ⟨((ε/2 : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
    · simp only [mem_ofPred_eq, Function.comp_apply, Complex.conj_ofReal, hr _ hhalf]
    · exact Complex.ofReal_ne_zero.mpr hhalf.ne'
    · rw [dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hhalf]
      linarith
  simpa only [Function.comp_apply, starRingEnd_self_apply] using hEq (mem_univ (conj z))
def padded (B U : ℂ → ℂ) (M : ℕ) (t : ℂ) := B t ^ M * U t
def axisLog (B : ℂ → ℂ) (f : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, B (Real.exp t) = ((Real.exp (f t) : ℝ) : ℂ)
def normalized (P : ℂ → ℂ) (N d : ℕ) (y : ℝ) :=
  IB P P N ((d : ℝ)/N) (Real.exp y)
theorem padded_axis {B U : ℂ → ℂ} {f g : ℝ → ℝ} (hf : axisLog B f) (hg : axisLog U g)
    (M : ℕ) (y : ℝ) :
    padded B U M (Real.exp y) = ((Real.exp (M*f y + g y) : ℝ) : ℂ) := by
  rw [padded, hf y, hg y, Real.exp_add, Real.exp_natCast_mul, Complex.ofReal_mul,
    Complex.ofReal_pow]
theorem iterated_conj {P : ℂ → ℂ} (hp : ∀ z, P (conj z) = conj (P z)) (d : ℕ) :
    conj ∘ iteratedDeriv d P ∘ conj = iteratedDeriv d P := by
  induction d with
  | zero => funext z; simp [hp]
  | succ d ih => rw [iteratedDeriv_succ, ← deriv_conj_conj, ih]
theorem padded_coeff_real {B U : ℂ → ℂ}
    (hb : ∀ z, B (conj z) = conj (B z)) (hu : ∀ z, U (conj z) = conj (U z)) (M d : ℕ) :
    (coeff (padded B U M) d).im = 0 := by
  have hp : ∀ z, padded B U M (conj z) = conj (padded B U M z) := by
    intro z
    rw [padded, padded, hb, hu, map_mul, map_pow]
  have h := congrFun (iterated_conj hp d) 0
  simp only [Function.comp_apply, map_zero] at h
  apply Complex.conj_eq_iff_im.mp
  rw [coeff, map_div₀, h, map_natCast]
theorem extract_padded {B U : ℂ → ℂ} {f g : ℝ → ℝ}
    (hB : Differentiable ℂ B) (hU : Differentiable ℂ U)
    (hf : axisLog B f) (hg : axisLog U g)
    {N : ℕ} (hn : 0 < N) (M d : ℕ) (y : ℝ) :
    coeff (padded B U M) d =
      (Real.exp (value f g M d y) : ℂ) * normalized (padded B U M) N d y := by
  have hn' : (N : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd : (N : ℝ) * ((d : ℝ)/N) = d := mul_div_cancel₀ _ hn'
  have hp : Differentiable ℂ (padded B U M) := (hB.fun_pow M).mul hU
  have hnz : padded B U M (Real.exp y) ≠ 0 := by
    rw [padded_axis hf hg]; exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have he : value f g M d y = (M:ℝ)*f y + g y - d*y := by unfold value; ring
  rw [normalized, extract _ _ hp N d hd (Real.exp_pos y) hnz,
      padded_axis hf hg, he, Real.exp_sub, Real.exp_natCast_mul,
      Complex.ofReal_div, Complex.ofReal_pow]
  have h₁ := Complex.ofReal_ne_zero.mpr (Real.exp_pos y).ne'
  have h₂ := Complex.ofReal_ne_zero.mpr (Real.exp_pos ((M:ℝ)*f y + g y)).ne'
  field_simp
theorem reflection_of_axis {B : ℂ → ℂ} {f : ℝ → ℝ} (hB : Differentiable ℂ B)
    (hf : axisLog B f) (z : ℂ) : B (conj z) = conj (B z) := by
  apply axis_reflection hB _ z
  intro t ht
  have he := hf (Real.log t)
  rw [Real.exp_log ht] at he
  rw [he, Complex.conj_ofReal]
theorem real_relative {J : ℂ} {V ε : ℝ}
    (h : ‖J * (√(2*π*V) : ℂ) - 1‖ ≤ ε) :
    |J.re * √(2*π*V) - 1| ≤ ε := by
  have he := (Complex.abs_re_le_norm _).trans h
  rwa [Complex.sub_re, Complex.re_mul_ofReal, Complex.one_re] at he
end
end Coupon.PaddingError
namespace Coupon.CoefficientValue
open Real Set Metric LogConjugate UniformSaddle SaddleArcs ContourAnalytic
open SaddleRelative TubeInterpolation GraphField
noncomputable section
variable {a C u c δ ε : ℝ} {n : ℕ} {g : List ℕ} {A : List ℝ}
    {x : Ici a → ℝ} {Z : ℂ → ℂ}
theorem root_real {q : ℝ} (hq : 0 < q) :
    principalRoot (2*(π:ℂ)*(q:ℂ)) = (√(2*π*q):ℂ) := by
  rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
  unfold principalRoot
  push_cast
  rfl
theorem coeff_axis (M : Model a u c δ n 0 g A x Z)
    {d : ℕ} {y : ℝ} (hy : Z (((d:ℝ)/n:ℝ):ℂ) = (y:ℂ)) :
    (ExactInterpolation.coeff (B A) d).re =
      Real.exp (f g y - (d:ℝ)*y) *
      (IB (B A) (B A) n (Complex.exp ∘ Z) (((d:ℝ)/n:ℝ):ℂ)).re := by
  have hd : (n:ℝ)*((d:ℝ)/n) = d := mul_div_cancel₀ _ (by exact_mod_cast M.positive.ne')
  have h : B A (Real.exp y) = (Real.exp (f g y):ℂ) := by
    rw [Complex.ofReal_exp,exponential A M.range y (by simp),M.field,f,Complex.ofReal_exp]
  have nz := Complex.ofReal_ne_zero.mpr (Real.exp_pos (f g y)).ne'
  have ht : (Complex.exp ∘ Z) (((d:ℝ)/n:ℝ):ℂ) = (Real.exp y:ℂ) := by
    rw [Function.comp_apply,hy,Complex.ofReal_exp]
  have e : ExactInterpolation.coeff (B A) d =
      (Real.exp (f g y - (d:ℝ)*y):ℂ) *
        IB (B A) (B A) n (Complex.exp ∘ Z) (((d:ℝ)/n:ℝ):ℂ) := by
    rw [IB_extract (B A) (entire A) n d hd (Real.exp_pos _) ht (by rwa [h]),
      h,Real.exp_sub,Real.exp_natCast_mul,Complex.ofReal_div,Complex.ofReal_pow]
    have hp := Complex.ofReal_ne_zero.mpr (Real.exp_pos y).ne'
    field_simp
  rw [e,Complex.re_ofReal_mul]
theorem evaluation (S : Settings C u c δ ε) (M : Model a u c δ n 0 g A x Z)
    (large : constant C u c δ ^ 2 < n) (d : ℕ)
    (hlo : a ≤ (d:ℝ)/n) (hhi : (d:ℝ)/n ≤ C*Real.log n) :
    ∃ y J : ℝ, deriv (f g) y = d ∧ u ≤ Real.exp y ∧ Real.exp y ≤ 2*(1+(d:ℝ)/n) ∧
      |J*√(2*π*deriv (deriv (f g)) y) - 1| ≤ constant C u c δ / √n ∧
      (ExactInterpolation.coeff (B A) d).re = Real.exp (f g y - (d:ℝ)*y)*J := by
  let i : Ici a := ⟨(d:ℝ)/n,hlo⟩
  let t := (centers a i:ℂ)
  let y := x i
  have hp := M.positive
  have he : deriv (f g) y = d := by
    rw [show deriv (f g) y = (n:ℝ)*((d:ℝ)/n) from (M.centers_eq i).1]
    exact mul_div_cancel₀ _ (by exact_mod_cast hp.ne')
  obtain ⟨hH,hl,hh,hz,q⟩ := M.bounds.2 i
  have hα : t ∈ ball (centers a i:ℂ) ε := mem_ball_self S.epos
  have b := (localized S M large i hhi hα).1
  have k := (q t (ball_subset_ball S.inverse hα)).2.2.2.2.2.2.1
  have hpos := S.cpos
  have p : 0 < size a i := lt_of_lt_of_le zero_lt_one hH
  have pos : 0 < (deriv (deriv (F A)) (Z t)).re := lt_of_lt_of_le (by positivity) k
  have ee : deriv (deriv (F A)) (Z t) = ((deriv (deriv (f g)) y:ℝ):ℂ) := by
    rw [show Z t = (y:ℂ) from hz,DiskEstimates.restrict_second (hol A M.range) M.field]
    rfl
  rw [ee,Complex.ofReal_re] at pos
  have e : gaussian (F A) Z t = (√(2*π*deriv (deriv (f g)) y):ℂ) := by
    rw [gaussian,ee,root_real pos]
  rw [e] at b
  have kn : 0 ≤ constant C u c δ := by unfold constant; positivity
  have hs : (n:ℝ) ≤ n*size a i := le_mul_of_one_le_right (by positivity) hH
  have hs' := div_le_div_of_nonneg_left kn (Real.sqrt_pos.mpr
    (show 0 < (n:ℝ) by positivity)) (Real.sqrt_le_sqrt hs)
  exact ⟨y,_,he,hl,hh,(PaddingError.real_relative b).trans hs',coeff_axis M hz⟩
end
end Coupon.CoefficientValue
namespace Coupon.DensityWindow
open Real Filter Asymptotics
open scoped Topology
theorem density_error {M b m N d α D K : ℝ} (hm : 0 ≤ m) (hn : 0 < N)
    (hN : N = M*b+m) (ha : 0 ≤ α) (hD : α ≤ D)
    (hd : |d-M*b*α| ≤ K*(m+1)) :
    |d/N-α| ≤ (K+D)*(m+1)/N := by
  have h : d/N-α = ((d-M*b*α) - m*α)/N := by
    rw [eq_div_iff hn.ne', sub_mul, div_mul_cancel₀ _ hn.ne', hN]
    ring
  have hma : |m*α| ≤ D*(m+1) := by
    rw [abs_of_nonneg (mul_nonneg hm ha)]
    linarith [mul_le_mul_of_nonneg_left hD hm]
  rw [h, abs_div, abs_of_pos hn, add_mul]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hd hma)) hn.le
theorem density {a₀ a α D m M b N K d : ℝ}
    (ha₀ : 1/2 < a₀) (ha : a₀ < a) (hα : a ≤ α) (hD : α ≤ D)
    (hm : 0 ≤ m) (hM : 1 ≤ M) (hb : 1 ≤ b) (hN : N = M*b+m)
    (hK : 0 ≤ K) (hd : |d-M*b*α| ≤ K*(m+1))
    (hsmall : (K+D)*(m+1) ≤ min 1 (a-a₀)*M) :
    a₀ ≤ d/N ∧ d/N ≤ D+1 := by
  have hM' : 0 < M := by linarith
  have hMN : M ≤ N := by linarith [le_mul_of_one_le_right hM'.le hb]
  have hn := hM'.trans_le hMN
  have hlo : 0 < α := by linarith
  have he := density_error hm hn hN hlo.le hD hd
  have hu : 0 ≤ (K+D)*(m+1) :=
    mul_nonneg (add_nonneg hK (hlo.trans_le hD).le) (by linarith)
  have hc := he.trans ((div_le_div_of_nonneg_left hu hM' hMN).trans
    ((div_le_iff₀ hM').mpr hsmall))
  have he₁ := abs_le.mp (hc.trans (min_le_left _ _))
  have he₂ := abs_le.mp (hc.trans (min_le_right _ _))
  constructor <;> linarith
theorem relative_small {M b L : ℝ} (hM : 0 < M) (hb : 1 ≤ b) (hL : 0 ≤ L)
    (hs : (2*L)^2 ≤ M) : L / √(M*b) ≤ 1/2 := by
  have hm := le_mul_of_one_le_right hM.le hb
  have hp := hM.trans_le hm
  have h := (Real.le_sqrt (by positivity : 0 ≤ 2*L) hp.le).mpr (hs.trans hm)
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hp)]
  linarith
variable {ι : Type*} {l : Filter ι} {M m : ι → ℝ}
theorem relative_scale (hM : Tendsto M l atTop)
    (hm : m =o[l] (fun i => √(M i))) :
    Tendsto (fun i => (m i+1)/√(M i)) l (𝓝 0) := by
  have hu := hm.tendsto_div_nhds_zero
  have hv : Tendsto (fun i => 1 / √(M i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hM)
  simpa only [add_div, zero_add] using hu.add hv
theorem linear_scale (hM : Tendsto M l atTop)
    (hm : m =o[l] (fun i => √(M i))) :
    Tendsto (fun i => (m i+1)/M i) l (𝓝 0) := by
  have h := (relative_scale hM hm).div_atTop (Real.tendsto_sqrt_atTop.comp hM)
  apply h.congr'
  filter_upwards [hM.eventually (eventually_ge_atTop 0)] with i hi
  simp only [Function.comp_apply, div_div, Real.mul_self_sqrt hi]
theorem quadratic_scale (hM : Tendsto M l atTop)
    (hm : m =o[l] (fun i => √(M i))) :
    Tendsto (fun i => (m i+1)^2/M i) l (𝓝 0) := by
  have h := (relative_scale hM hm).pow 2
  rw [show (0:ℝ)^2 = 0 by norm_num] at h
  apply h.congr'
  filter_upwards [hM.eventually (eventually_ge_atTop 0)] with i hi
  rw [div_pow, Real.sq_sqrt hi]
theorem padding_error_tends_to_zero (hM : Tendsto M l atTop)
    (hm : m =o[l] (fun i => √(M i))) (A L : ℝ) :
    Tendsto (fun i => A*(m i+1)^2/M i + 2*L/√(M i)) l (𝓝 0) := by
  have h₁ := (quadratic_scale hM hm).const_mul A
  have h₂ : Tendsto (fun i => 2*L/√(M i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hM)
  simpa only [mul_div_assoc, mul_zero, zero_add] using h₁.add h₂
theorem eventually_linear (hM : Tendsto M l atTop)
    (hm : m =o[l] (fun i => √(M i))) (A : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, A*(m i+1) ≤ η*M i := by
  have h := (linear_scale hM hm).const_mul A
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const hη, hM.eventually (eventually_gt_atTop 0)] with i hi hp
  rw [← mul_div_assoc] at hi
  exact (div_le_iff₀ hp).mp hi
theorem thresholds (hM : Tendsto M l atTop) (hm : m =o[l] (fun i => √(M i)))
    {a₀ a c b L : ℝ} (ha : a₀ < a) (hc : 0 < c) (hb : 1 ≤ b) (hL : 0 ≤ L)
    (K D C : ℝ) :
    ∀ᶠ i in l, 1 ≤ M i ∧
      (K+D)*(m i+1) ≤ min 1 (a-a₀)*M i ∧
      C*(m i+1) ≤ c*(M i*b)/2 ∧ L/√(M i*b) ≤ 1/2 := by
  have hs := eventually_linear hM hm (K+D) (lt_min one_pos (sub_pos.mpr ha))
  have hc' := eventually_linear hM hm C (half_pos hc)
  filter_upwards [hs, hc', hM.eventually (eventually_ge_atTop 1),
    hM.eventually (eventually_ge_atTop ((2*L)^2))] with i hi hk hiM hiL
  have hp : 0 < M i := by linarith
  refine ⟨hiM, hi, ?_, relative_small hp hb hL hiL⟩
  linarith [mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp.le hb) hc.le]
theorem eventual_window (hM : Tendsto M l atTop) (hm : m =o[l] (fun i => √(M i)))
    (hm₀ : ∀ᶠ i in l, 0 ≤ m i)
    {a₀ a c b L K : ℝ} (ha₀ : 1/2 < a₀) (ha : a₀ < a) (hc : 0 < c)
    (hb : 1 ≤ b) (hL : 0 ≤ L) (hK : 0 ≤ K) (D C : ℝ) :
    ∀ᶠ i in l, 1 ≤ M i ∧ C*(m i+1) ≤ c*(M i*b)/2 ∧ L/√(M i*b) ≤ 1/2 ∧
      ∀ α d : ℝ, a ≤ α → α ≤ D → |d-M i*b*α| ≤ K*(m i+1) →
        a₀ ≤ d/(M i*b+m i) ∧ d/(M i*b+m i) ≤ D+1 := by
  filter_upwards [thresholds hM hm ha hc hb hL K D C, hm₀] with i hi hi₀
  obtain ⟨hiM, hs, hC, hrel⟩ := hi
  refine ⟨hiM, hC, hrel, ?_⟩
  intro α d hα hD hd
  exact density ha₀ ha hα hD hi₀ hiM hb rfl hK hd hs
end Coupon.DensityWindow
namespace Coupon.CompactPadding
open Real Set SaddleFamily UniformSaddle GraphField PaddingError
open SaddleArcs SaddleRelative CoefficientValue
noncomputable section
def upper (u T : ℝ) := (coef u 1 + coef u 2 + coef u 3)*T
theorem upper_pos {u T : ℝ} (hu : 0 < u) (hT : 0 < T) : 0 < upper u T := by
  have h₁ := coef_pos hu 1
  have h₂ := coef_pos hu 2
  have h₃ := coef_pos hu 3
  unfold upper
  positivity
theorem bounds {u T t : ℝ} (hu : 0 < u) (ht : u ≤ exp t) (ht' : exp t ≤ 2*T)
    {g : List ℕ} (hg : even g) :
    |deriv (f g) t| ≤ upper u T*g.sum ∧
    |deriv (deriv (f g)) t| ≤ upper u T*g.sum ∧
    |deriv (deriv (deriv (f g))) t| ≤ upper u T*g.sum := by
  obtain ⟨a,b,c⟩ := derivatives hu ht ht' hg
  have hT : 0 < T := by linarith
  have h₁ := coef_pos hu 1
  have h₂ := coef_pos hu 2
  have h₃ := coef_pos hu 3
  have up (v : ℝ) (h : v ≤ coef u 1 + coef u 2 + coef u 3) :
      v*g.sum*T ≤ upper u T*g.sum := by
    rw [upper,mul_right_comm v]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hT.le) (by positivity)
  exact ⟨a.trans (up _ (by linarith)),b.trans (up _ (by linarith)),c.trans (up _ (by linarith))⟩
theorem radius_segment {u T x y t : ℝ} (hx : u ≤ exp x) (hx' : exp x ≤ 2*T)
    (hy : u ≤ exp y) (hy' : exp y ≤ 2*T) (ht : t ∈ uIcc x y) :
    u ≤ exp t ∧ exp t ≤ 2*T := by
  rcases le_total x y with h | h
  · rw [uIcc_of_le h] at ht
    exact ⟨hx.trans (exp_le_exp.mpr ht.1),(exp_le_exp.mpr ht.2).trans hy'⟩
  · rw [uIcc_comm,uIcc_of_le h] at ht
    exact ⟨hy.trans (exp_le_exp.mpr ht.1),(exp_le_exp.mpr ht.2).trans hx'⟩
variable {w v : List ℕ} {m d : ℕ} {u T α x y K L J Q : ℝ}
theorem estimate (hw : even w) (hv : even v) (hb : 0 < w.sum) (hm : 0 < m)
    (hu : 0 < u) (hT : 0 < T) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hx : deriv (f w) x = w.sum*α) (hx₀ : u ≤ exp x) (hx₁ : exp x ≤ 2*T)
    (hy : deriv (f (pad w v m)) y = d) (hy₀ : u ≤ exp y) (hy₁ : exp y ≤ 2*T)
    (hd : |(d:ℝ)-m*w.sum*α| ≤ K*(v.sum+1:ℝ))
    (hs : upper u T*(v.sum+1:ℝ) ≤ GraphField.floor u*((m:ℝ)*w.sum)/2)
    (hrel : |J*√(2*π*deriv (deriv (f (pad w v m))) y) - 1| ≤ L/√((pad w v m).sum:ℝ))
    (herr : L/√((m:ℝ)*w.sum) ≤ 1/2)
    (he : Q = exp (f (pad w v m) y - (d:ℝ)*y)*J) :
    |y-x| ≤ ((K+upper u T)/GraphField.floor u)*(v.sum+1:ℝ)/((m:ℝ)*w.sum) ∧
    0 < J ∧ 0 < Q ∧
    |Real.log Q - mainTerm (f w) (f v) m d x| ≤
      budget (GraphField.floor u) (upper u T) (K+upper u T) * (v.sum+1:ℝ)^2/m + 2*L/√m := by
  have np : 0 < (pad w v m).sum := by
    rw [size_pad]
    positivity
  have nm : (m:ℝ)*w.sum ≤ (pad w v m).sum := by
    rw [size_pad,Nat.cast_add,Nat.cast_mul]
    exact le_add_of_nonneg_right (Nat.cast_nonneg v.sum)
  have hc := GraphField.floor_pos hu
  have hp := upper_pos hu hT
  have mv : upper u T*v.sum ≤ upper u T*(v.sum+1:ℝ) := by linarith
  have ints := fun t ht => radius_segment hx₀ hx₁ hy₀ hy₁ (t := t) ht
  have all (t : ℝ) : variance (f w) (f v) m t = deriv (deriv (f (pad w v m))) t :=
    (congrFun (pad_second hw hv m) t).symm
  rw [pad_deriv hw hv m] at hy
  have bd := div_le_div_of_nonneg_left hL (Real.sqrt_pos.mpr
    (show 0 < (m:ℝ)*w.sum by positivity)) (Real.sqrt_le_sqrt nm)
  refine padding_real (by positivity) (by exact_mod_cast hb)
    (by exact le_add_of_nonneg_left (by positivity)) hc hp.le hK hp.le hL
    (fun t _ => ⟨(regular hw t).1,(regular hw t).2.1⟩)
    (fun t _ => ⟨(regular hv t).1,(regular hv t).2.1⟩)
    hx hd ((bounds hu hx₀ hx₁ hv).1.trans mv) hy ?_
    (fun t _ => (regular hw t).2.2) ?_ ?_ hs ?_ herr ?_
  · intro t ht
    rw [all]
    exact (mul_le_mul_of_nonneg_left nm hc.le).trans
      (lower hu (ints t ht).1 (pad_even hw hv m) np)
  · intro t ht
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h := (bounds hu (ints t ht).1 (ints t ht).2 hw).2.2
    exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m)).trans_eq (by ring)
  · intro t ht
    exact (bounds hu (ints t ht).1 (ints t ht).2 hv).2.1.trans mv
  · rw [all]
    exact hrel.trans bd
  · rw [he,padded_field hw hv m,value]
    simp only [add_sub_right_comm]
end
end Coupon.CompactPadding
namespace Coupon.EventualPadding
open Real Set Filter Asymptotics SaddleFamily UniformSaddle GraphField
open SaddleRelative SaddleArcs TubeInterpolation CompactPadding
open scoped Topology
noncomputable section
def series (g : List ℕ) (t : ℝ) := LogSwitch.coverProduct (Real.exp t - 1) g
def coeff (g : List ℕ) (d : ℕ) := iteratedDeriv d (series g) 0 / (d.factorial:ℝ)
variable {a C u c δ ε : ℝ} {n : ℕ} {g : List ℕ} {A : List ℝ}
    {x : Ici a → ℝ} {Z : ℂ → ℂ}
theorem real_series (M : Model a u c δ n 0 g A x Z) (t : ℝ) :
    B A t = (series g t:ℂ) := by simpa [series] using real_product M t
theorem coefficient (M : Model a u c δ n 0 g A x Z) (d : ℕ) :
    ExactInterpolation.coeff (B A) d = (coeff g d:ℂ) := by
  have h := SeriesCoefficient.restrict_iterated (entire A) (real_series M) d 0
  rw [Complex.ofReal_zero] at h
  rw [ExactInterpolation.coeff,h,coeff,Complex.ofReal_div,Complex.ofReal_natCast]
def Models (a u c δ : ℝ) : Prop :=
  ∀ g : List ℕ, even g → 0 < g.sum →
    ∃ A x Z, Model a u c δ g.sum 0 g A x Z
theorem parameters (ha : 1/2 < a) (hC : 0 < C) :
    ∃ u c δ ε, Settings C u c δ ε ∧ Models a u c δ := by
  obtain ⟨u,c,δ,ε,S,M⟩ := choose_settings ha hC
  exact ⟨u,c,δ,ε,S,fun g hg hn => M 0 g hg g.sum hn (by simp)⟩
theorem base (M : Models a u c δ) {w : List ℕ} (hw : even w)
    (hb : 0 < w.sum) {α : ℝ} (ha : a ≤ α) :
    ∃ x : ℝ, deriv (f w) x = w.sum*α ∧ u ≤ exp x ∧ exp x ≤ 2*(1+α) := by
  obtain ⟨_,x,_,p⟩ := M w hw hb
  let i : Ici a := ⟨α,ha⟩
  have q := p.bounds.2 i
  exact ⟨x i,(p.centers_eq i).1,q.2.1,q.2.2.1⟩
theorem shifted (S : Settings C u c δ ε) (M : Models a u c δ)
    {g : List ℕ} (hg : even g) (hn : 0 < g.sum)
    (hl : constant C u c δ ^ 2 < g.sum) (he : exp 1 ≤ g.sum) {d : ℕ}
    (h₀ : a ≤ (d:ℝ)/g.sum) (h₁ : (d:ℝ)/g.sum ≤ C) :
    ∃ y J : ℝ, deriv (f g) y = d ∧ u ≤ Real.exp y ∧ Real.exp y ≤ 2*(1+C) ∧
      |J*√(2*π*deriv (deriv (f g)) y) - 1| ≤ constant C u c δ / √g.sum ∧
      coeff g d = Real.exp (f g y - (d:ℝ)*y)*J := by
  obtain ⟨A,x,Z,p⟩ := M g hg hn
  have hh := (Real.le_log_iff_exp_le (by positivity : (0:ℝ)<g.sum)).mpr he
  obtain ⟨y,J,h,hx,hx',b,e⟩ := CoefficientValue.evaluation S p hl d h₀
    (h₁.trans (le_mul_of_one_le_right S.Cpos.le hh))
  rw [coefficient p,Complex.ofReal_re] at e
  exact ⟨y,J,h,hx,hx'.trans (by linarith),b,e⟩
def D (u C : ℝ) := upper u (1+C)
def displacement (u C K : ℝ) := (K+D u C)/GraphField.floor u
def remainder (u C K : ℝ) := PaddingError.budget (GraphField.floor u) (D u C) (K+D u C)
theorem finite (S : Settings C u c δ ε) (M : Models a u c δ)
    {w v : List ℕ} {m d : ℕ} {K α : ℝ}
    (hw : even w) (hv : even v) (hb : 0 < w.sum) (hm : 0 < m)
    (hK : 0 ≤ K) (ha : a ≤ α) (hC : α ≤ C)
    (hl : constant C u c δ ^ 2 < m) (he : exp 1 ≤ m)
    (hs : D u C*(v.sum+1:ℝ) ≤ GraphField.floor u*((m:ℝ)*w.sum)/2)
    (hr : constant C u c δ/√((m:ℝ)*w.sum) ≤ 1/2)
    (hd : |(d:ℝ)-m*w.sum*α| ≤ K*(v.sum+1:ℝ))
    (h₀ : a ≤ (d:ℝ)/(pad w v m).sum) (h₁ : (d:ℝ)/(pad w v m).sum ≤ C) :
    ∃ x y : ℝ, deriv (f w) x = w.sum*α ∧ deriv (f (pad w v m)) y = d ∧
      |y-x| ≤ displacement u C K*(v.sum+1:ℝ)/((m:ℝ)*w.sum) ∧
      0 < coeff (pad w v m) d ∧
      |Real.log (coeff (pad w v m) d) - PaddingError.mainTerm (f w) (f v) m d x| ≤
        remainder u C K * (v.sum+1:ℝ)^2/m + 2*constant C u c δ/√m := by
  have le : m ≤ (pad w v m).sum := by
    rw [size_pad]
    exact le_trans (Nat.le_mul_of_pos_right _ hb) (Nat.le_add_right _ _)
  have le' : (m:ℝ) ≤ (pad w v m).sum := by exact_mod_cast le
  obtain ⟨x,hx,x₀,x₁⟩ := base M hw hb ha
  obtain ⟨y,J,hy,y₀,y₁,hj,eq⟩ := shifted S M (pad_even hw hv m) (hm.trans_le le)
    (hl.trans_le le') (he.trans le') h₀ h₁
  have np := S.Cpos
  have hk : 0 ≤ constant C u c δ := by unfold constant; positivity
  have r := estimate (T := 1+C) hw hv hb hm S.upos (by positivity) hK hk hx x₀
    (x₁.trans (by linarith)) hy y₀ y₁ hd hs hj hr eq
  exact ⟨x,y,hx,hy,r.1,r.2.2⟩
set_option maxHeartbeats 900000 in
theorem uniform_padding {b K : ℝ} (ha : 1/2 < a) (hb : a ≤ b) (hK : 0 ≤ K)
    {w : List ℕ} (hw : even w) (hn : 0 < w.sum) :
    ∃ P Q L : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ L ∧
    ∀ {ι : Type*} {l : Filter ι} {m r : ι → ℕ},
    Tendsto (fun i => (m i:ℝ)) l atTop →
    (fun i => (r i:ℝ)) =o[l] (fun i => √(m i:ℝ)) →
    Tendsto (fun i => Q*(r i+1:ℝ)^2/m i + 2*L/√(m i:ℝ)) l (𝓝 0) ∧
    ∀ᶠ i in l, ∀ v : List ℕ, even v → v.sum = r i →
    ∀ α ∈ Icc a b, ∀ d : ℕ, |(d:ℝ)-m i*w.sum*α| ≤ K*(r i+1:ℝ) →
    ∃ x y : ℝ, deriv (f w) x = w.sum*α ∧ deriv (f (pad w v (m i))) y = d ∧
      |y-x| ≤ P*(r i+1:ℝ)/((m i:ℝ)*w.sum) ∧
      0 < coeff (pad w v (m i)) d ∧
      |Real.log (coeff (pad w v (m i)) d) - PaddingError.mainTerm (f w) (f v) (m i) d x| ≤
        Q*(r i+1:ℝ)^2/m i + 2*L/√(m i:ℝ) := by
  let a₀ := (a+1/2)/2
  have ha₀ : 1/2 < a₀ := by unfold a₀; linarith
  have haa : a₀ < a := by unfold a₀; linarith
  have hC : 0 < b+1 := by linarith
  obtain ⟨u,c,δ,ε,S,M⟩ := parameters ha₀ hC
  let L := constant (b+1) u c δ
  have hl : 0 ≤ L := by unfold L constant; positivity
  have hc := GraphField.floor_pos S.upos
  have hD : 0 < D u (b+1) := upper_pos S.upos (by positivity)
  have hp : 0 ≤ displacement u (b+1) K := by unfold displacement; positivity
  have hq : 0 ≤ remainder u (b+1) K :=
    PaddingError.budget_nonneg hc hD.le (by positivity)
  refine ⟨_,_,L,hp,hq,hl,?_⟩
  intro ι l m r hm hr
  refine ⟨DensityWindow.padding_error_tends_to_zero hm hr _ _,?_⟩
  have ew := DensityWindow.eventual_window hm hr
    (Eventually.of_forall fun i => Nat.cast_nonneg (r i)) ha₀ haa hc
    (show (1:ℝ) ≤ w.sum by exact_mod_cast hn) hl hK b (D u (b+1))
  filter_upwards [ew,hm.eventually (eventually_gt_atTop (L^2)),
    hm.eventually (eventually_ge_atTop (exp 1))] with i hi hi' hi''
  obtain ⟨pm,hs,hrel,hd⟩ := hi
  have mp : 0 < m i := by exact_mod_cast pm
  intro v hv hsum α hα d h
  obtain ⟨h₀,h₁⟩ := hd α d hα.1 hα.2 h
  have e : ((pad w v (m i)).sum:ℝ) = (m i:ℝ)*w.sum+r i := by
    rw [size_pad,Nat.cast_add,Nat.cast_mul,hsum]
  rw [← e] at h₀ h₁
  rw [← hsum] at hs h ⊢
  exact finite S M hw hv hn mp hK (haa.le.trans hα.1)
    (hα.2.trans (by linarith)) hi' hi'' hs hrel h h₀ h₁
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
theorem disc_bound {w : ℂ} (hw : ‖w‖ ≤ 1/4) :
    ‖disc w - 1‖ ≤ 3*‖w‖ := by
  rw [show disc w - 1 = (2 - 3*w)*w by unfold disc; ring,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h := norm_sub_le (2:ℂ) (3*w)
  rw [norm_mul,Complex.norm_two,show ‖(3:ℂ)‖ = 3 by norm_num] at h
  linarith
theorem root_bound (z : ℂ) : ‖principalRoot z - 1‖ ≤ ‖z-1‖ := by
  have hp : 1 ≤ ‖principalRoot z + 1‖ := by
    have h := Complex.re_le_norm (principalRoot z + 1)
    rw [Complex.add_re,Complex.one_re] at h
    linarith [root_nonneg z]
  apply (le_mul_of_one_le_right (norm_nonneg _) hp).trans_eq
  rw [← norm_mul,show (principalRoot z-1)*(principalRoot z+1) =
    principalRoot z^2 - 1 by ring,root_sq]
theorem up_bound {w : ℂ} (hw : ‖w‖ ≤ 1/4) :
    ‖up w-1‖ ≤ 2*‖w‖ ∧ 1/2 ≤ ‖up w‖ ∧ ‖up w‖ ≤ 3/2 := by
  have h : ‖up w-1‖ ≤ 2*‖w‖ := by
    rw [show up w-1 = (principalRoot (disc w)-1-w)/2 by unfold up; ring,
      norm_div,Complex.norm_two]
    linarith [norm_sub_le (principalRoot (disc w)-1) w,root_bound (disc w),disc_bound hw]
  have hh := abs_le.mp (abs_norm_sub_norm_le (up w) 1)
  rw [norm_one] at hh
  exact ⟨h,by linarith [hh.1],by linarith [hh.2]⟩
theorem ratio_bound {w : ℂ} (hw : ‖w‖ ≤ 1/4) :
    ‖(1-w)/(up w)^2-1‖ ≤ 24*‖w‖ := by
  obtain ⟨h,hl,hu⟩ := up_bound hw
  have hn : up w ≠ 0 := norm_pos_iff.mp (by linarith)
  have ht : ‖up w + 1‖ ≤ 5/2 := by
    apply (norm_add_le (up w) 1).trans
    rw [norm_one]
    linarith
  have e : ‖up w ^ 2 - 1‖ ≤ (2*‖w‖)*(5/2) := by
    rw [show up w ^ 2 - 1 = (up w-1)*(up w+1) by ring,norm_mul]
    exact mul_le_mul h ht (norm_nonneg _) (by positivity)
  rw [div_sub_one (by positivity : up w^2 ≠ 0),norm_div,norm_pow,
      div_le_iff₀ (by positivity)]
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by norm_num : (0:ℝ) ≤ 1/2) hl 2) (norm_nonneg w)
  rw [show 1-w-up w^2 = -(up w^2-1)-w by ring]
  have r := norm_sub_le (-(up w^2-1)) w
  rw [norm_neg] at r
  linarith
theorem identities (t : ℂ) :
    largeRoot t + smallRoot t = Complex.exp t - 1 ∧
    largeRoot t * smallRoot t = -(Complex.exp t - 1) := by
  have h : ∀ w : ℂ, up w * down w = -w*(1-w) := by
    intro w
    unfold up down
    calc
      _ = ((1-w)^2 - principalRoot (disc w)^2)/4 := by ring
      _ = _ := by rw [root_sq]; unfold disc; ring
  have a := Complex.exp_ne_zero t
  unfold largeRoot smallRoot
  rw [Complex.exp_neg,← mul_add,mul_mul_mul_comm,h]
  constructor
  · unfold up down
    field_simp
    ring
  · field_simp
theorem small {t : ℂ} (ht : 3 ≤ t.re) :
    ‖Complex.exp (-t)‖ ≤ 1/4 := by
  rw [Complex.norm_exp,Complex.neg_re,Real.exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp t.re])
theorem asymptotic {t : ℂ} (ht : 3 ≤ t.re) :
    ‖(Complex.exp t-1)/Complex.exp t-1‖ = exp (-t.re) ∧
    ‖largeRoot t / Complex.exp t-1‖ ≤ 2*exp (-t.re) ∧
    ‖ratio t / Complex.exp (-t)-1‖ ≤ 24*exp (-t.re) := by
  let w := Complex.exp (-t)
  have h := small ht
  have he : ‖w‖ = Real.exp (-t.re) := by unfold w; rw [Complex.norm_exp,Complex.neg_re]
  have hn : up w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (up_bound h).2.1)
  have hp := Complex.exp_ne_zero t
  have ha : largeRoot t ≠ 0 := mul_ne_zero hp hn
  have hr : ratio t / w = (1-w)/(up w)^2 := by
    have q : ratio t = (Complex.exp t - 1) / largeRoot t ^ 2 := by
      unfold ratio
      rw [div_eq_div_iff ha (pow_ne_zero 2 ha)]
      rw [show Complex.exp t - 1 = -(largeRoot t * smallRoot t) by rw [(identities t).2,neg_neg]]
      ring
    rw [q,show largeRoot t = Complex.exp t * up w from rfl]
    have hw : w ≠ 0 := Complex.exp_ne_zero _
    field_simp
    rw [show w = (Complex.exp t)⁻¹ from Complex.exp_neg _]
    field_simp
  rw [← he]
  refine ⟨?_,?_,?_⟩
  · rw [show (Complex.exp t-1)/Complex.exp t-1 = -w by
      unfold w; rw [Complex.exp_neg]; field_simp; ring,norm_neg]
  · rw [largeRoot,mul_div_cancel_left₀ _ hp]
    exact (up_bound h).1
  · rw [show Complex.exp (-t) = w from rfl,hr]
    exact ratio_bound h
theorem analytic {t : ℂ} (ht : 3 ≤ t.re) :
    AnalyticAt ℂ largeRoot t ∧ AnalyticAt ℂ smallRoot t ∧ AnalyticAt ℂ ratio t := by
  have h := small ht
  have hs : disc (Complex.exp (-t)) ∈ Complex.slitPlane := by
    left
    have n := Complex.abs_re_le_norm (disc (Complex.exp (-t))-1)
    rw [Complex.sub_re,Complex.one_re] at n
    linarith [disc_bound h,(abs_le.mp n).1]
  have hz : AnalyticAt ℂ (fun z => Complex.exp (-z)) t := by fun_prop
  have hd : AnalyticAt ℂ (fun z => disc (Complex.exp (-z))) t := by
    unfold disc
    fun_prop
  have hr : AnalyticAt ℂ (fun z => principalRoot (disc (Complex.exp (-z)))) t :=
    by
      have q : DifferentiableOn ℂ principalRoot Complex.slitPlane := by
        intro v hv
        have e : principalRoot =ᶠ[nhds v] fun w => Complex.exp (Complex.log w * (1/2:ℂ)) := by
          filter_upwards [Complex.isOpen_slitPlane.mem_nhds hv] with w hw
          exact Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hw) _
        exact (((Complex.differentiableAt_log hv).mul_const _).cexp.congr_of_eventuallyEq
          e).differentiableWithinAt
      let b := fun z : ℂ => disc (Complex.exp (-z))
      have qb : AnalyticAt ℂ principalRoot (b t) :=
        q.analyticOnNhd Complex.isOpen_slitPlane _ hs
      exact qb.comp hd
  have hp : AnalyticAt ℂ largeRoot t := by
    unfold largeRoot up
    fun_prop
  have hm : AnalyticAt ℂ smallRoot t := by
    unfold smallRoot down
    fun_prop
  have hn : up (Complex.exp (-t)) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (up_bound h).2.1)
  exact ⟨hp,hm,hm.neg.div hp (mul_ne_zero (Complex.exp_ne_zero _) hn)⟩
theorem real_sqrt {r : ℝ} (hr : 1 < r) :
    (r:ℂ) * principalRoot (disc (r:ℂ)⁻¹) =
      (√((r-1)^2+4*(r-1)):ℂ) := by
  let D := (1-r⁻¹)*(1+3*r⁻¹)
  have h : 0 < r := by linarith
  have hv : 0 ≤ D := mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr.le)) (by positivity)
  have e : (r-1)^2+4*(r-1) = r^2*D := by unfold D; field_simp; ring
  rw [e,Real.sqrt_mul (by positivity),Real.sqrt_sq h.le,Complex.ofReal_mul]
  have hd : disc (r:ℂ)⁻¹ = (D:ℂ) := by unfold disc D; push_cast; rfl
  rw [hd,Real.sqrt_eq_rpow,Complex.ofReal_cpow hv,principalRoot]
  push_cast
  rfl
theorem real_axis {t : ℝ} (ht : 0 < t) :
    largeRoot t = (U (exp t - 1):ℂ) ∧ smallRoot t = (V (exp t - 1):ℂ) ∧
    ratio t = ((-V (exp t - 1) / U (exp t - 1):ℝ):ℂ) := by
  have h := real_sqrt (Real.one_lt_exp_iff.mpr ht)
  have hn : (Real.exp t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have a : (Real.exp t:ℂ)*(1-(Real.exp t:ℂ)⁻¹) = (Real.exp t:ℂ)-1 := by
    rw [mul_sub,mul_one,mul_inv_cancel₀ hn]
  have p : largeRoot t = (U (exp t - 1):ℂ) := by
    rw [largeRoot,Complex.exp_neg,← Complex.ofReal_exp,up,← mul_div_assoc,
      mul_add,a,h,U,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_sub,
      Complex.ofReal_one,Complex.ofReal_ofNat]
  have m : smallRoot t = (V (exp t - 1):ℂ) := by
    rw [smallRoot,Complex.exp_neg,← Complex.ofReal_exp,down,← mul_div_assoc,
      mul_sub,a,h,V,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_sub,
      Complex.ofReal_one,Complex.ofReal_ofNat]
  exact ⟨p,m,by rw [ratio,m,p,Complex.ofReal_div,Complex.ofReal_neg]⟩
end
end Coupon.RemoteRoots
namespace Coupon.RolleZeros
open Filter Set
open scoped Topology
abbrev Domains := ℕ → Set ℝ
abbrev Field := ℕ → ℝ → ℝ
abbrev Frame := ℕ → Field
def along (I : Domains) : Filter (ℕ × ℝ) :=
  (atTop : Filter ℕ).bind fun n => (𝓟 (I n)).map (Prod.mk n)
theorem along_iff (I : Domains) (p : ℕ × ℝ → Prop) :
    (∀ᶠ t in along I, p t) ↔ ∀ᶠ n in atTop, ∀ x ∈ I n, p (n,x) := by
  simp only [along, eventually_bind, eventually_map, eventually_principal]
def Limit (I : Domains) (c : ℝ) (h : Field) :=
  Tendsto (fun t : ℕ × ℝ => h t.1 t.2) (along I) (𝓝 c)
def Euler (I : Domains) (h k : Field) :=
  ∀ᶠ t in along I, HasDerivAt (h t.1) (k t.1 t.2 / t.2) t.2
def Jet (I : Domains) : ℕ → ℝ → Field → Prop
  | 0, c, h => Limit I c h
  | m+1, c, h => Limit I c h ∧ ∃ k, Euler I h k ∧ Jet I m 0 k
variable {I : Domains} {m : ℕ} {c d : ℝ} {h g : Field}
theorem jet_limit (u : Jet I m c h) : Limit I c h := by
  cases m with
  | zero => exact u
  | succ m => exact u.1
theorem jet_trim (u : Jet I (m+1) c h) : Jet I m c h := by
  induction m generalizing c h with
  | zero => exact jet_limit u
  | succ m ih =>
    obtain ⟨l, k, e, v⟩ := u
    exact ⟨l, k, e, ih v⟩
theorem jet_const (I : Domains) (m : ℕ) (c : ℝ) :
    Jet I m c (fun _ _ => c) := by
  induction m generalizing c with
  | zero => exact tendsto_const_nhds
  | succ m ih =>
    refine ⟨tendsto_const_nhds, fun _ _ => (0 : ℝ), ?_, ih 0⟩
    exact Eventually.of_forall fun t => by simpa using hasDerivAt_const t.2 c
theorem jet_add (u : Jet I m c h) (v : Jet I m d g) :
    Jet I m (c+d) (fun n x => h n x + g n x) := by
  induction m generalizing c d h g with
  | zero => exact Tendsto.add (jet_limit u) (jet_limit v)
  | succ m ih =>
    obtain ⟨l, k, e, p⟩ := u
    obtain ⟨l', k', e', p'⟩ := v
    refine ⟨Tendsto.add l l', fun n x => k n x + k' n x, ?_, by simpa using ih p p'⟩
    exact (e.and e').mono fun t a => by
      rw [add_div]
      exact a.1.add a.2
theorem jet_mul (u : Jet I m c h) (v : Jet I m d g) :
    Jet I m (c*d) (fun n x => h n x * g n x) := by
  induction m generalizing c d h g with
  | zero => exact Tendsto.mul (jet_limit u) (jet_limit v)
  | succ m ih =>
    have u' := jet_trim u
    have v' := jet_trim v
    obtain ⟨l, k, e, p⟩ := u
    obtain ⟨l', k', e', p'⟩ := v
    refine ⟨Tendsto.mul l l', fun n x => k n x * g n x + h n x * k' n x,
      ?_, by simpa using jet_add (ih p v') (ih u' p')⟩
    exact (e.and e').mono fun t a => by
      rw [show (k t.1 t.2 * g t.1 t.2 + h t.1 t.2 * k' t.1 t.2) / t.2 =
        k t.1 t.2 / t.2 * g t.1 t.2 + h t.1 t.2 * (k' t.1 t.2 / t.2) by ring]
      exact a.1.mul a.2
theorem jet_div (u : Jet I m c h) (v : Jet I m d g) (hd : d ≠ 0) :
    Jet I m (c/d) (fun n x => h n x / g n x) := by
  induction m generalizing c d h g with
  | zero => exact Tendsto.div (jet_limit u) (jet_limit v) hd
  | succ m ih =>
    have u' := jet_trim u
    have v' := jet_trim v
    obtain ⟨l, k, e, p⟩ := u
    obtain ⟨l', k', e', p'⟩ := v
    refine ⟨Tendsto.div l l' hd,
      fun n x => k n x / g n x + (-1) * ((h n x / g n x) * (k' n x / g n x)), ?_, ?_⟩
    · have nz := Tendsto.eventually_ne l' hd
      exact ((e.and e').and nz).mono fun t a => by
        rw [show (k t.1 t.2 / g t.1 t.2 + (-1) * ((h t.1 t.2 / g t.1 t.2) *
          (k' t.1 t.2 / g t.1 t.2))) / t.2 =
          (k t.1 t.2 / t.2 * g t.1 t.2 - h t.1 t.2 * (k' t.1 t.2 / t.2)) /
          g t.1 t.2 ^ 2 by
            have hn : g t.1 t.2 ≠ 0 := a.2
            simp only [div_eq_mul_inv]
            field_simp
            ring]
        exact a.1.1.div a.1.2 a.2
    · simpa using jet_add (ih p v' hd)
        (jet_mul (jet_const I m (-1)) (jet_mul (ih u' v' hd) (ih p' v' hd)))
def Good (I : Domains) (r : ℕ) (H : Frame) :=
  ∀ j ≤ r, Jet I r 1 (H j)
noncomputable def mix (r : ℕ) (H : Frame) (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range (r+1), c j * x^j * H j n x
noncomputable def next (a : ℕ → ℝ) (j : ℕ) := ((j+1 : ℕ) : ℝ) * a (j+1)
noncomputable def normalized (r : ℕ) (H : Frame) (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  (∑ j ∈ Finset.range (r+1), c (j+1) * x^(j+1) * (H (j+1) n x / H 0 n x)) + c 0
theorem normalized_zero {r n : ℕ} {H : Frame} {a : ℕ → ℝ} {x : ℝ}
    (hne : H 0 n x ≠ 0) (hz : mix (r+1) H a n x = 0) :
    normalized r H a n x = 0 := by
  unfold mix at hz
  rw [Finset.sum_range_succ'] at hz
  have h := congrArg (fun y => y / H 0 n x) hz
  simp only [add_div, zero_div, pow_zero, mul_one,
    mul_div_cancel_right₀ _ hne] at h
  simpa only [normalized, div_eq_mul_inv, Finset.sum_mul, mul_assoc] using h
theorem term_derivative {x : ℝ} (hx : 0 < x) (j : ℕ) (c k : ℝ) (f : ℝ → ℝ)
    (hf : HasDerivAt f (k/x) x) :
    HasDerivAt (fun y => c * y^(j+1) * f y)
      (((j+1 : ℕ) : ℝ) * c * x^j * (f x + k / ((j+1 : ℕ) : ℝ))) x := by
  have hp := ((hasDerivAt_id' x).pow (j+1)).const_mul c
  have he : c * (↑(j+1) * x ^ (j+1-1) * 1) * f x + c * x ^ (j+1) * (k / x) =
      ((j+1 : ℕ) : ℝ) * c * x^j * (f x + k / ((j+1 : ℕ) : ℝ)) := by
    rw [pow_succ, Nat.add_sub_cancel]
    have hj : ((j+1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [← he]
  exact hp.mul hf
theorem descent {r : ℕ} {H : Frame} (hp : ∀ n, ∀ x ∈ I n, 0 < x)
    (u : Good I (r+1) H) :
    ∃ G : Frame, Good I r G ∧
      ∀ᶠ n in atTop, ∀ x ∈ I n, H 0 n x ≠ 0 ∧ ∀ a : ℕ → ℝ,
        HasDerivAt (normalized r H a n) (mix r G (next a) n x) x := by
  have jets (j : ℕ) : ∃ k : Field, j ≤ r →
      Euler I (fun n x => H (j+1) n x / H 0 n x) k ∧ Jet I r 0 k := by
    by_cases hj : j ≤ r
    · have v := jet_div (u (j+1) (by omega)) (u 0 (by omega)) one_ne_zero
      obtain ⟨k, e⟩ := v.2
      exact ⟨k, fun _ => e⟩
    · exact ⟨fun _ _ => 0, fun h => False.elim (hj h)⟩
  choose K hk using jets
  let G : Frame := fun j n x => H (j+1) n x / H 0 n x + K j n x / ((j+1 : ℕ) : ℝ)
  refine ⟨G, ?_, ?_⟩
  · intro j hj
    have v := jet_trim (jet_div (u (j+1) (by omega)) (u 0 (by omega)) one_ne_zero)
    have p := jet_div (hk j hj).2 (jet_const I r ((j+1 : ℕ) : ℝ)) (by positivity)
    simpa [G] using jet_add v p
  · have all : ∀ᶠ t in along I, ∀ j ∈ Finset.range (r+1),
        HasDerivAt (fun x => H (j+1) t.1 x / H 0 t.1 x) (K j t.1 t.2 / t.2) t.2 := by
      rw [eventually_all_finset]
      exact fun j hj => (hk j (by simpa using Finset.mem_range.mp hj)).1
    have nz := Tendsto.eventually_ne (jet_limit (u 0 (by omega))) one_ne_zero
    apply ((along_iff I _).mp (nz.and all)).mono
    intro n hn x hx
    refine ⟨(hn x hx).1, fun a => ?_⟩
    unfold normalized mix
    apply HasDerivAt.add_const
    apply HasDerivAt.fun_sum
    intro j hj
    exact term_derivative (hp n x hx) j (a (j+1)) (K j n x)
      (fun y => H (j+1) n y / H 0 n y) ((hn x hx).2 j hj)
def Roots (J : Set ℝ) (f : ℝ → ℝ) (p : ℕ) (x : ℕ → ℝ) : Prop :=
  (∀ i < p, x i ∈ J ∧ f (x i) = 0) ∧ ∀ i, i+1 < p → x i < x (i+1)
def Between (p : ℕ) (x y : ℕ → ℝ) := ∀ i < p, y i ∈ Ioo (x i) (x (i+1))
theorem rolle_step {p : ℕ} {J : Set ℝ} {f F g : ℝ → ℝ} {x : ℕ → ℝ}
    (hc : J.OrdConnected) (hx : Roots J f (p+1) x)
    (hz : ∀ t ∈ J, f t = 0 → F t = 0)
    (hd : ∀ t ∈ J, HasDerivAt F (g t) t) :
    ∃ y, Roots J g p y ∧ Between p x y := by
  have sub (i : ℕ) (hi : i < p) : Icc (x i) (x (i+1)) ⊆ J :=
    hc.out (hx.1 i (by omega)).1 (hx.1 (i+1) (by omega)).1
  have gap (i : ℕ) : ∃ t, i < p → t ∈ Ioo (x i) (x (i+1)) ∧ g t = 0 := by
    by_cases hi : i < p
    · have h1 := hx.1 i (by omega)
      have h2 := hx.1 (i+1) (by omega)
      obtain ⟨t, ht, htg⟩ := exists_hasDerivAt_eq_zero (f := F) (f' := g)
        (hx.2 i (by omega))
        (fun z h => (hd z (sub i hi h)).continuousAt.continuousWithinAt)
        ((hz _ h1.1 h1.2).trans (hz _ h2.1 h2.2).symm)
        (fun z h => hd z (sub i hi (Ioo_subset_Icc_self h)))
      exact ⟨t, fun _ => ⟨ht, htg⟩⟩
    · exact ⟨0, fun h => False.elim (hi h)⟩
  choose y hy using gap
  refine ⟨y, ⟨?_, ?_⟩, fun i hi => (hy i hi).1⟩
  · exact fun i hi => ⟨sub i hi (Ioo_subset_Icc_self (hy i hi).1), (hy i hi).2⟩
  · exact fun i hi => lt_trans (hy i (by omega)).1.2 (hy (i+1) hi).1.1
theorem mix_step {r p n : ℕ} {H G : Frame} {x : ℕ → ℝ} {a : ℕ → ℝ}
    (hc : (I n).OrdConnected) (hx : Roots (I n) (mix (r+1) H a n) (p+1) x)
    (hd : ∀ t ∈ I n, H 0 n t ≠ 0 ∧ ∀ b : ℕ → ℝ,
      HasDerivAt (normalized r H b n) (mix r G (next b) n t) t) :
    ∃ y, Roots (I n) (mix r G (next a) n) p y ∧ Between p x y :=
  rolle_step hc hx (fun t ht z => normalized_zero (hd t ht).1 z)
    (fun t ht => (hd t ht).2 a)
theorem zero_bound {r : ℕ} {H : Frame} (hc : ∀ n, (I n).OrdConnected)
    (hp : ∀ n, ∀ x ∈ I n, 0 < x) (u : Good I r H) :
    ∀ᶠ n in atTop, ∀ a x, Roots (I n) (mix r H a n) (r+2) x → ∀ i ≤ r, a i = 0 := by
  induction r generalizing H with
  | zero =>
    have nz := Tendsto.eventually_ne (jet_limit (u 0 (by omega))) one_ne_zero
    apply ((along_iff I _).mp nz).mono
    intro n hn a x hx i hi
    obtain ⟨hm, hz⟩ := hx.1 0 (by omega)
    have hnz : H 0 n (x 0) ≠ 0 := hn _ hm
    simpa [mix, show i = 0 by omega, hnz] using hz
  | succ r ih =>
    obtain ⟨G, hG, hd⟩ := descent hp u
    apply (hd.and (ih hG)).mono
    intro n hn a x hx
    obtain ⟨y, hy, _⟩ := mix_step (hc n) hx hn.1
    have tail (j : ℕ) (hj : j ≤ r) : a (j+1) = 0 := by
      have h := hn.2 _ y hy j hj
      exact (mul_eq_zero.mp h).resolve_left (by positivity)
    intro i hi
    cases i with
    | succ j => exact tail j (by omega)
    | zero =>
      obtain ⟨hm, hz⟩ := hx.1 0 (by omega)
      have eq := normalized_zero (hn.1 _ hm).1 hz
      unfold normalized at eq
      rw [Finset.sum_eq_zero (fun j hj => by
        rw [tail j (by simpa using Finset.mem_range.mp hj), zero_mul, zero_mul]), zero_add] at eq
      exact eq
def Cluster (I : Domains) (F : Field) (p : ℕ) (z : ℝ) :=
  ∃ x : ℕ → ℕ → ℝ, (∀ᶠ n in atTop, Roots (I n) (F n) p (x n)) ∧
    ∀ i < p, Tendsto (fun n => x n i) atTop (𝓝 z)
noncomputable def poly (r : ℕ) (c : ℕ → ℝ) (x : ℝ) :=
  ∑ j ∈ Finset.range (r+1), c j * x^j
theorem poly_deriv (r : ℕ) (a : ℕ → ℝ) :
    deriv (poly (r+1) a) = poly r (next a) := by
  have h : poly (r+1) a = fun x =>
      (∑ j ∈ Finset.range (r+1), a (j+1) * x^(j+1)) + a 0 := by
    funext x
    unfold poly
    rw [Finset.sum_range_succ']
    simp
  rw [h]
  funext x
  apply HasDerivAt.deriv
  unfold poly
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro j _
  have e : next a j * x^j = a (j+1) * (↑(j+1) * x^(j+1-1)) := by
    simp only [next, Nat.add_sub_cancel]
    ring
  rw [e]
  exact (hasDerivAt_pow (j+1) x).const_mul _
theorem sample_limit {z : ℝ} {F : Field} (h : Limit I z F) {x : ℕ → ℝ}
    (hx : ∀ᶠ n in atTop, x n ∈ I n) : Tendsto (fun n => F n (x n)) atTop (𝓝 z) := by
  rw [tendsto_def]
  intro U hU
  have he : ∀ᶠ p in along I, F p.1 p.2 ∈ U := h hU
  exact (hx.and ((along_iff I _).mp he)).mono fun n hn => hn.2 _ hn.1
theorem cluster_root {r p : ℕ} {H : Frame} {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ} {z : ℝ}
    (u : Good I r H) (ha : ∀ i ≤ r, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (cl : Cluster I (fun n => mix r H (a n) n) (p+1) z) : poly r b z = 0 := by
  obtain ⟨x, hx, hl⟩ := cl
  have h0 := hx.mono fun n hn => hn.1 0 (by omega)
  have hmix : Tendsto (fun n => mix r H (a n) n (x n 0)) atTop (𝓝 (poly r b z)) := by
    apply tendsto_finsetSum
    intro i hi
    have le : i ≤ r := by simpa using Finset.mem_range.mp hi
    have hf := sample_limit (jet_limit (u i le)) (x := fun n => x n 0)
      (h0.mono fun _ hn => hn.1)
    simpa using ((ha i le).mul ((hl 0 (by omega)).pow i)).mul hf
  have hz : Tendsto (fun n => mix r H (a n) n (x n 0)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr' (h0.mono fun _ hn => hn.2.symm)
  exact tendsto_nhds_unique hmix hz
theorem cluster_step {r p : ℕ} {H : Frame} {a : ℕ → ℕ → ℝ} {z : ℝ}
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ x ∈ I n, 0 < x)
    (u : Good I (r+1) H) (cl : Cluster I (fun n => mix (r+1) H (a n) n) (p+1) z) :
    ∃ G, Good I r G ∧ Cluster I (fun n => mix r G (next (a n)) n) p z := by
  obtain ⟨x, hx, hl⟩ := cl
  obtain ⟨G, hG, hd⟩ := descent hp u
  have pick (n : ℕ) : ∃ y, (Roots (I n) (mix (r+1) H (a n) n) (p+1) (x n) ∧
      ∀ t ∈ I n, H 0 n t ≠ 0 ∧ ∀ c : ℕ → ℝ,
        HasDerivAt (normalized r H c n) (mix r G (next c) n t) t) →
      Roots (I n) (mix r G (next (a n)) n) p y ∧ Between p (x n) y := by
    classical
    by_cases h : Roots (I n) (mix (r+1) H (a n) n) (p+1) (x n) ∧
      ∀ t ∈ I n, H 0 n t ≠ 0 ∧ ∀ c : ℕ → ℝ,
        HasDerivAt (normalized r H c n) (mix r G (next c) n t) t
    · obtain ⟨y, hy⟩ := mix_step (hc n) h.1 h.2
      exact ⟨y, fun _ => hy⟩
    · exact ⟨fun _ => 0, fun u => False.elim (h u)⟩
  choose y hy using pick
  have he := (hx.and hd).mono fun n hn => hy n hn
  refine ⟨G, hG, y, he.mono (fun _ h => h.1), ?_⟩
  intro i hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hl i (by omega)) (hl (i+1) (by omega))
    (he.mono fun n hn => (hn.2 i hi).1.le) (he.mono fun n hn => (hn.2 i hi).2.le)
theorem iterated_zero (j : ℕ) :
    (deriv^[j]) (fun _ : ℝ => (0 : ℝ)) = (fun _ : ℝ => (0 : ℝ)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    exact deriv_const x 0
theorem cluster_multiplicity {r p : ℕ} {H : Frame} {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ} {z : ℝ}
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ x ∈ I n, 0 < x)
    (u : Good I r H) (ha : ∀ i ≤ r, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (cl : Cluster I (fun n => mix r H (a n) n) p z) :
    ∀ j < p, ((deriv^[j]) (poly r b)) z = 0 := by
  intro j
  induction j generalizing r p H a b with
  | zero =>
    cases p with
    | zero => omega
    | succ p => exact fun _ => cluster_root u ha cl
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply]
    cases r with
    | zero =>
      have he : deriv (poly 0 b) = fun _ : ℝ => (0 : ℝ) := by
        have h0 : poly 0 b = fun _ : ℝ => b 0 := by funext t; simp [poly]
        rw [h0]
        funext x
        exact deriv_const x _
      rw [he, iterated_zero]
    | succ r =>
      cases p with
      | zero => omega
      | succ p =>
        obtain ⟨G, hG, cG⟩ := cluster_step hc hp u cl
        rw [poly_deriv]
        apply ih hG _ cG (by omega)
        intro i hi
        exact tendsto_const_nhds.mul (ha (i+1) (by omega))
noncomputable def eulerD (f : Field) : Field := fun n x => x * deriv (f n) x
def Small (I : Domains) (r : ℕ) (f : Field) :=
  (∀ j ≤ r, Limit I 0 ((eulerD^[j]) f)) ∧
  (∀ j < r, ∀ᶠ t in along I, DifferentiableAt ℝ (((eulerD^[j]) f) t.1) t.2)
theorem jet_of_small (hp : ∀ n, ∀ x ∈ I n, 0 < x) (u : Small I m h) :
    Jet I m 0 h := by
  induction m generalizing h with
  | zero => exact u.1 0 (by omega)
  | succ m ih =>
    refine ⟨u.1 0 (by omega), eulerD h, ?_, ih ?_⟩
    · have hpos : ∀ᶠ t in along I, 0 < t.2 :=
        (along_iff I _).mpr (Eventually.of_forall hp)
      refine ((u.2 0 (by omega)).and hpos).mono fun t ht => ?_
      have der : DifferentiableAt ℝ (h t.1) t.2 := ht.1
      rw [eulerD, mul_div_cancel_left₀ _ ht.2.ne']
      exact der.hasDerivAt
    · constructor
      · intro j hj
        rw [← Function.iterate_succ_apply]
        exact u.1 (j+1) (by omega)
      · intro j hj
        rw [← Function.iterate_succ_apply]
        exact u.2 (j+1) (by omega)
theorem good_errors {r : ℕ} {ε : Frame} (hp : ∀ n, ∀ x ∈ I n, 0 < x)
    (small : ∀ i ≤ r, Small I r (ε i)) :
    Good I r (fun i n x => 1 + ε i n x) := by
  intro i hi
  simpa using jet_add (jet_const I r 1) (jet_of_small hp (small i hi))
theorem perturbed_monomials {r : ℕ} {ε : Frame}
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ x ∈ I n, 0 < x)
    (small : ∀ i ≤ r, Small I r (ε i)) :
    (∀ᶠ n in atTop, ∀ (a x : ℕ → ℝ), Roots (I n)
      (fun y => ∑ i ∈ Finset.range (r+1), a i * y^i * (1 + ε i n y)) (r+2) x →
        ∀ i ≤ r, a i = 0) ∧
    (∀ (p : ℕ) (z : ℝ) (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ),
      (∀ i ≤ r, Tendsto (fun n => a n i) atTop (𝓝 (b i))) →
      Cluster I (fun n y => ∑ i ∈ Finset.range (r+1), a n i * y^i * (1 + ε i n y)) p z →
      ∀ j < p, ((deriv^[j]) (poly r b)) z = 0) := by
  have hg := good_errors hp small
  exact ⟨zero_bound hc hp hg, fun _ _ _ _ ha cl => cluster_multiplicity hc hp hg ha cl⟩
end Coupon.RolleZeros
namespace Coupon.DiskZeros
open Metric Set
variable {s M : ℝ} {c : ℂ} {f : ℂ → ℂ}
theorem max_closed {K : Set ℂ} (hc : IsClosed K) (hb : Bornology.IsBounded K)
    (hd : DifferentiableOn ℂ f K) (h : ∀ z ∈ frontier K, ‖f z‖ ≤ M) :
    ∀ z ∈ K, ‖f z‖ ≤ M := by
  intro z hz
  exact Complex.norm_le_of_forall_mem_frontier_norm_le hb
    (DifferentiableOn.diffContOnCl (by rwa [hc.closure_eq])) h (subset_closure hz)
theorem remove_one (hs : 0 < s) {a : ℂ} (ha : dist a c ≤ s) (hz : f a = 0)
    (hd : DifferentiableOn ℂ f (closedBall c (5*s)))
    (hb : ∀ z ∈ closedBall c (5*s), ‖f z‖ ≤ M) :
    DifferentiableOn ℂ (dslope f a) (closedBall c (5*s)) ∧
    ∀ z ∈ closedBall c (5*s), ‖dslope f a z‖ ≤ M / (4*s) := by
  have hmem : a ∈ ball c (5*s) := mem_ball.mpr (by linarith)
  have hD := (Complex.differentiableOn_dslope (closedBall_mem_nhds_of_mem hmem)).mpr hd
  refine ⟨hD, max_closed isClosed_closedBall isBounded_closedBall hD ?_⟩
  intro z h
  have hdist := mem_sphere.mp (frontier_closedBall_subset_sphere h)
  have hz' := hb z (mem_closedBall.mpr hdist.le)
  rw [← sub_smul_dslope_of_zero hz z, norm_smul, ← dist_eq_norm_sub] at hz'
  rw [le_div_iff₀ (by positivity : 0 < 4*s), mul_comm]
  exact (mul_le_mul_of_nonneg_right (by linarith [dist_triangle z a c] : 4*s ≤ dist z a)
    (norm_nonneg _)).trans hz'
theorem disk_decay (hs : 0 < s) (Z : Finset ℂ)
    (hd : DifferentiableOn ℂ f (closedBall c (5*s)))
    (hb : ∀ z ∈ closedBall c (5*s), ‖f z‖ ≤ M)
    (hz : ∀ z ∈ Z, dist z c ≤ s ∧ f z = 0) :
    ∀ z ∈ closedBall c s, ‖f z‖ ≤ M / 2^Z.card := by
  classical
  induction Z using Finset.induction_on generalizing f M with
  | empty =>
    intro z h
    simpa using hb z (mem_closedBall.mpr (by linarith [mem_closedBall.mp h]))
  | @insert a Z ha ih =>
    obtain ⟨hda, hza⟩ := hz a (Finset.mem_insert_self _ _)
    obtain ⟨hD, hM⟩ := remove_one hs hda hza hd hb
    have hr (w : ℂ) (hw : w ∈ Z) : dist w c ≤ s ∧ dslope f a w = 0 := by
      obtain ⟨hdw, hzw⟩ := hz w (Finset.mem_insert_of_mem hw)
      have hne : w ≠ a := fun h => ha (h ▸ hw)
      exact ⟨hdw, by rw [dslope_of_ne _ hne, slope_def_module, hzw, hza, sub_zero, smul_zero]⟩
    intro z h
    have hdist : dist z a ≤ 2*s := by
      linarith [mem_closedBall.mp h, dist_triangle z c a, dist_comm c a]
    rw [← sub_smul_dslope_of_zero hza z, norm_smul, ← dist_eq_norm_sub,
      Finset.card_insert_of_notMem ha]
    calc
      _ ≤ 2*s * (M / (4*s) / 2^Z.card) :=
        mul_le_mul hdist (ih hD hM hr z h) (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ]; field_simp; ring
theorem double_disk (hs : 0 < s) (hm : 0 ≤ M) (q : ℕ)
    (hd : DifferentiableOn ℂ f (closedBall c (5*s)))
    (hb : ∀ z ∈ closedBall c (5*s), ‖f z‖ ≤ M)
    (hi : ∀ z ∈ closedBall c s, ‖f z‖ ≤ M / 2^(2*q)) :
    ∀ z ∈ closedBall c (2*s), ‖f z‖ ≤ M / 2^q := by
  let K := closedBall c (4*s) ∩ (ball c s)ᶜ
  let g := fun z : ℂ => f z / (z-c)^q
  have inner (z : ℂ) (hz : z ∈ K) : s ≤ dist z c :=
    not_lt.mp (fun h => hz.2 (mem_ball.mpr h))
  have sub : K ⊆ closedBall c (5*s) := fun z hz =>
    mem_closedBall.mpr (by linarith [mem_closedBall.mp hz.1])
  have d : DifferentiableOn ℂ g K := by
    apply (hd.mono sub).div ((differentiableOn_id.sub_const c).pow q)
    intro z hz
    have hne : z ≠ c := dist_pos.mp (lt_of_lt_of_le hs (inner z hz))
    exact pow_ne_zero _ (sub_ne_zero.mpr hne)
  have bound : ∀ z ∈ K, ‖g z‖ ≤ M / (4*s)^q := by
    apply max_closed (isClosed_closedBall.inter isOpen_ball.isClosed_compl)
      (isBounded_closedBall.subset inter_subset_left) d
    intro z hz
    simp only [g, norm_div, norm_pow, ← dist_eq_norm_sub]
    rcases frontier_inter_subset _ _ hz with ho | hi'
    · have eq := mem_sphere.mp (frontier_closedBall_subset_sphere ho.1)
      rw [eq]
      exact div_le_div_of_nonneg_right (hb z (mem_closedBall.mpr (by linarith))) (by positivity)
    · have hfr := hi'.2
      rw [frontier_compl] at hfr
      have eq := mem_sphere.mp (frontier_ball_subset_sphere hfr)
      rw [eq, show (4*s)^q = 2^(2*q)*s^q by rw [mul_pow, pow_mul]; norm_num, ← div_div]
      exact div_le_div_of_nonneg_right (hi z (mem_closedBall.mpr eq.le)) (by positivity)
  intro z hz
  by_cases h : dist z c < s
  · exact (hi z (mem_closedBall.mpr h.le)).trans (div_le_div_of_nonneg_left hm
      (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))
  · have h2 := mem_closedBall.mp hz
    have hk : z ∈ K := ⟨mem_closedBall.mpr (by linarith), fun p => h (mem_ball.mp p)⟩
    have hh := bound z hk
    simp only [g, norm_div, norm_pow, ← dist_eq_norm_sub] at hh
    have hpos := hs.trans_le (inner z hk)
    calc
      _ ≤ M / (4*s)^q * dist z c ^ q := (div_le_iff₀ (by positivity)).mp hh
      _ ≤ M / (4*s)^q * (2*s)^q := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ dist_nonneg h2 _) (by positivity)
      _ = _ := by
        rw [show (4*s)^q = 2^q*(2*s)^q by rw [← mul_pow]; ring, ← div_div,
          div_mul_cancel₀ _ (by positivity)]
theorem dist_real (x y : ℝ) : dist (x : ℂ) (y : ℂ) = |x-y| := by
  rw [dist_eq_norm_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
theorem step_center {a b x y : ℝ} {k : ℕ} (hs : 0 < s)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (h : |x-y| ≤ (↑(k+1 : ℕ) : ℝ)*s) :
    ∃ t ∈ Icc a b, |t-x| ≤ s ∧ |t-y| ≤ (k : ℝ)*s := by
  rw [Nat.cast_add, Nat.cast_one, add_mul] at h
  have hk : 0 ≤ (k : ℝ)*s := by positivity
  obtain ⟨ha, hb⟩ := hx
  obtain ⟨hc, hd⟩ := hy
  rw [abs_le] at h
  by_cases h1 : |x-y| ≤ s
  · exact ⟨y, ⟨hc, hd⟩, by rwa [abs_sub_comm], by simpa using hk⟩
  · by_cases hxy : x ≤ y
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at h1
      refine ⟨x+s, ?_, ?_, ?_⟩ <;> simp only [mem_Icc, abs_le] <;> constructor <;> linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (not_le.mp hxy).le)] at h1
      refine ⟨x-s, ?_, ?_, ?_⟩ <;> simp only [mem_Icc, abs_le] <;> constructor <;> linarith
theorem chain {a b x y : ℝ} (k q : ℕ) (hs : 0 < s) (hm : 0 ≤ M)
    (hd : ∀ t ∈ Icc a b, DifferentiableOn ℂ f (closedBall (t : ℂ) (5*s)))
    (hb : ∀ t ∈ Icc a b, ∀ z ∈ closedBall (t : ℂ) (5*s), ‖f z‖ ≤ M)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (h : |x-y| ≤ (k : ℝ)*s)
    (hi : ∀ z ∈ closedBall (x : ℂ) s, ‖f z‖ ≤ M / 2^(2^k*q)) :
    ‖f (y : ℂ)‖ ≤ M / 2^q := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, one_mul] at hi
    apply hi
    rw [mem_closedBall, dist_real, abs_sub_comm]
    simpa using h.trans (by simpa using hs.le : (↑(0 : ℕ) : ℝ)*s ≤ s)
  | succ k ih =>
    obtain ⟨t, ht, ht1, ht2⟩ := step_center hs hx hy h
    rw [pow_succ', mul_assoc] at hi
    apply ih ht ht2
    intro z hz
    apply double_disk hs hm _ (hd x hx) (hb x hx) hi
    rw [mem_closedBall]
    have htri := dist_triangle z (t : ℂ) (x : ℂ)
    rw [dist_real] at htri
    linarith [mem_closedBall.mp hz]
theorem disk_count {a b x y C N : ℝ} (k : ℕ) (hs : 0 < s) (hn : 2 ≤ N)
    (hd : ∀ t ∈ Icc a b, DifferentiableOn ℂ f (closedBall (t : ℂ) (5*s)))
    (hb : ∀ t ∈ Icc a b, ∀ z ∈ closedBall (t : ℂ) (5*s), ‖f z‖ ≤ N^C)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (h : |x-y| ≤ (k : ℝ)*s)
    (hl : N^(-C) ≤ ‖f (y : ℂ)‖) (Z : Finset ℂ)
    (hz : ∀ z ∈ Z, dist z (x : ℂ) ≤ s ∧ f z = 0) :
    (Z.card : ℝ) ≤ (2:ℝ)^k * (2*C + 1) / Real.log 2 * Real.log N := by
  have hn' : 0 < N := by linarith
  let q := Z.card / 2^k
  have hq : 2^k*q ≤ Z.card := Nat.mul_div_le _ _
  have small := disk_decay hs Z (hd x hx) (hb x hx) hz
  have bound : N^(-C) ≤ N^C / (2:ℝ)^q := by
    apply hl.trans
    refine chain k q hs (by positivity) hd hb hx hy h ?_
    exact fun z hh => (small z hh).trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_right₀ (by norm_num) hq))
  have hlog := Real.log_le_log (by positivity) bound
  rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hn',
    Real.log_rpow hn', Real.log_pow] at hlog
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn2 := Real.log_le_log (by norm_num) hn
  have hnq : (q:ℝ)+1 ≤ (2*C + 1) / Real.log 2 * Real.log N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h2]
    linarith
  have hc : Z.card < 2^k * (q+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^k)).mp (Nat.lt_succ_self q)
  have hc' : (Z.card : ℝ) < (2 : ℝ)^k * ((q:ℝ)+1) := by exact_mod_cast hc
  exact hc'.le.trans ((mul_le_mul_of_nonneg_left hnq (by positivity : 0 ≤ (2:ℝ)^k)).trans_eq
    (by ring))
theorem cover_count {a b B : ℝ} (k : ℕ) (hs : 0 < s) (hB : 0 ≤ B)
    (hlen : b-a ≤ (k:ℝ)*s) (Z : Finset ℝ) (hz : ∀ z ∈ Z, z ∈ Icc a b)
    (localBound : ∀ x ∈ Icc a b, ∀ T : Finset ℝ, T ⊆ Z →
      (∀ z ∈ T, |z-x| ≤ s) → (T.card : ℝ) ≤ B) :
    (Z.card : ℝ) ≤ ((k:ℝ)+1) * B := by
  induction k generalizing a Z with
  | zero =>
    by_cases hab : a ≤ b
    · have ha := localBound a ⟨le_rfl, hab⟩ Z (Finset.Subset.refl Z) (by
        intro z h
        obtain ⟨h1,h2⟩ := hz z h
        simp only [Nat.cast_zero, zero_mul] at hlen
        rw [abs_le]
        constructor <;> linarith)
      simpa using ha
    · have e : Z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z h =>
        hab ((hz z h).1.trans (hz z h).2)
      simpa [e] using hB
  | succ k ih =>
    by_cases hab : a ≤ b
    · let L := Z.filter (fun z => z ≤ a+s)
      let R := Z.filter (fun z => ¬z ≤ a+s)
      have hl : (L.card : ℝ) ≤ B := by
        apply localBound a ⟨le_rfl, hab⟩ L (Finset.filter_subset _ _)
        intro z h
        obtain ⟨hz', hle⟩ := Finset.mem_filter.mp h
        rw [abs_le]
        constructor <;> linarith [(hz z hz').1]
      have hr : (R.card : ℝ) ≤ ((k:ℝ)+1) * B := by
        apply ih (a := a+s) _ R
        · intro z h
          obtain ⟨hz', hle⟩ := Finset.mem_filter.mp h
          exact ⟨(not_le.mp hle).le, (hz z hz').2⟩
        · exact fun x hx T ht =>
            localBound x ⟨by linarith [hx.1], hx.2⟩ T (ht.trans (Finset.filter_subset _ _))
        · rw [Nat.cast_succ] at hlen
          linarith
      have hcard : L.card + R.card = Z.card := Finset.card_filter_add_card_filter_not _
      rw [← hcard, Nat.cast_add, Nat.cast_succ]
      linarith
    · have e : Z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z h =>
        hab ((hz z h).1.trans (hz z h).2)
      rw [e, Finset.card_empty, Nat.cast_zero]
      positivity
theorem interval_count {a b y C N : ℝ} (k : ℕ) (hs : 0 < s) (hn : 2 ≤ N)
    (hC : 0 ≤ C) (hlen : b-a ≤ (k:ℝ)*s)
    (hd : ∀ t ∈ Icc a b, DifferentiableOn ℂ f (closedBall (t : ℂ) (5*s)))
    (hb : ∀ t ∈ Icc a b, ∀ z ∈ closedBall (t : ℂ) (5*s), ‖f z‖ ≤ N^C)
    (hy : y ∈ Icc a b) (hl : N^(-C) ≤ ‖f (y : ℂ)‖)
    (Z : Finset ℝ) (hz : ∀ z ∈ Z, z ∈ Icc a b ∧ f (z : ℂ) = 0) :
    (Z.card : ℝ) ≤ ((k:ℝ)+1) * ((2:ℝ)^k * (2*C+1) / Real.log 2) * Real.log N := by
  have hn' : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [mul_assoc]
  apply cover_count k hs (by positivity) hlen Z (fun z h => (hz z h).1)
  intro x hx T ht hr
  have hdist : |x-y| ≤ (k : ℝ)*s := by
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have bound := disk_count k hs hn hd hb hx hy hdist hl (T.image Complex.ofReal)
  rw [Finset.card_image_of_injective _ Complex.ofReal_injective] at bound
  apply bound
  intro z hm
  obtain ⟨t, ht', rfl⟩ := Finset.mem_image.mp hm
  rw [dist_real]
  exact ⟨hr t ht', (hz t (ht ht')).2⟩
theorem logarithmic_zero_bound (a b C : ℝ) (hC : 0 ≤ C) (U : Set ℂ)
    (ho : IsOpen U) (hu : ∀ t ∈ Icc a b, (t : ℂ) ∈ U) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℝ, 2 ≤ N → ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f U → (∀ z ∈ U, ‖f z‖ ≤ N^C) →
      (∃ y ∈ Icc a b, N^(-C) ≤ ‖f (y : ℂ)‖) →
      {x : ℝ | x ∈ Icc a b ∧ f (x : ℂ) = 0}.Finite ∧
      ({x : ℝ | x ∈ Icc a b ∧ f (x : ℂ) = 0}.ncard : ℝ) ≤ B * Real.log N := by
  have hc : IsCompact (Complex.ofReal '' Icc a b) :=
    isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨δ, hδ, ht⟩ := hc.exists_cthickening_subset_open ho
    (by rintro _ ⟨x, hx, rfl⟩; exact hu _ hx)
  let s := δ / 5
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨k, hk⟩ := exists_nat_ge ((b-a)/s)
  have hlen : b-a ≤ (k:ℝ)*s := (div_le_iff₀ hs).mp hk
  have sub (t : ℝ) (h : t ∈ Icc a b) : closedBall (t : ℂ) (5*s) ⊆ U := by
    rw [show 5*s = δ by unfold s; ring]
    exact (closedBall_subset_cthickening (mem_image_of_mem Complex.ofReal h) δ).trans ht
  let B := ((k:ℝ)+1) * ((2:ℝ)^k * (2*C+1) / Real.log 2)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨B, by unfold B; positivity, ?_⟩
  rintro N hn f hd hb ⟨y, hy, hl⟩
  let S := {x : ℝ | x ∈ Icc a b ∧ f (x : ℂ) = 0}
  have bound (T : Finset ℝ) (hT : (T : Set ℝ) ⊆ S) : (T.card : ℝ) ≤ B * Real.log N :=
    interval_count k hs hn hC hlen (fun t h => hd.mono (sub t h))
      (fun t h z hz => hb z (sub t h hz)) hy hl T (fun _ hz => hT hz)
  have hfin : S.Finite := by
    by_contra hi
    obtain ⟨m, hm⟩ := exists_nat_gt (B * Real.log N)
    obtain ⟨T, hT, eq⟩ := Set.Infinite.exists_subset_card_eq hi m
    have h := bound T hT
    rw [eq] at h
    exact (not_le.mpr hm) h
  refine ⟨hfin, ?_⟩
  change (S.ncard : ℝ) ≤ _
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact bound _ (by simp)
end Coupon.DiskZeros
namespace Coupon.RootOrder
open Real Filter Topology
theorem region {r : ℕ} (x : Fin r → ℝ) (a b k : ℝ)
    (ha : 1 ≤ |a|) (hk : 4 ≤ k) (hb : (k + 2*r)*|b| ≤ 1)
    (roots : |b| * (∏ i, exp (-x i)) = |a|) :
    ∑ i, x i ≤ -log (4 + 2*(r:ℝ)) := by
  have hb' : (4 + 2*(r:ℝ))*|b| ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith : 4+2*(r:ℝ) ≤ k+2*r) (abs_nonneg b)) hb
  have h : 4 + 2*(r:ℝ) ≤ ∏ i, exp (-x i) := by
    calc
      _ ≤ (4+2*(r:ℝ))*|a| := le_mul_of_one_le_right (by positivity) ha
      _ = ((4+2*(r:ℝ))*|b|) * ∏ i, exp (-x i) := by rw [← roots, mul_assoc]
      _ ≤ 1 * ∏ i, exp (-x i) := mul_le_mul_of_nonneg_right hb' (by positivity)
      _ = _ := one_mul _
  have hlog := Real.log_le_log (by positivity) h
  rw [← Real.exp_sum, Real.log_exp, Finset.sum_neg_distrib] at hlog
  linarith
theorem first_bound {r : ℕ} (hr : 0 < r) (x : Fin r → ℝ) (sorted : Monotone x)
    (hx : ∑ i, x i ≤ -log (4 + 2*(r:ℝ))) :
    x ⟨0,hr⟩ ≤ -log (4+2*(r:ℝ)) / (r:ℝ) := by
  have h : ∑ _i : Fin r, x ⟨0,hr⟩ ≤ ∑ i, x i :=
    Finset.sum_le_sum (fun i _ => sorted (show (⟨0,hr⟩ : Fin r) ≤ i from Nat.zero_le _))
  rw [le_div_iff₀ (by positivity : 0 < (r:ℝ)), mul_comm]
  simpa using h.trans hx
theorem diagonal {r : ℕ} (hr : 0 < r) :
    (∑ _i : Fin r, -log (4+2*(r:ℝ)) / (r:ℝ)) = -log (4+2*(r:ℝ)) := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by positivity)
def inside {r : ℕ} (x : Fin r → ℝ) (δ : ℝ) (i : Fin r) :=
  x i - δ * ((r:ℝ) - i.val)
theorem inside_order {r : ℕ} (x : Fin r → ℝ) (sorted : Monotone x)
    (δ : ℝ) (hδ : 0 < δ) : StrictMono (inside x δ) := by
  intro i j hij
  have hs := sorted hij.le
  have h : (i.val : ℝ) < j.val := Nat.cast_lt.mpr hij
  unfold inside
  nlinarith [mul_pos hδ (sub_pos.mpr h)]
theorem inside_budget {r : ℕ} (hr : 0 < r) (x : Fin r → ℝ)
    (hx : ∑ i, x i ≤ -log (4 + 2*(r:ℝ))) (δ : ℝ) (hδ : 0 < δ) :
    ∑ i, inside x δ i < -log (4+2*(r:ℝ)) := by
  refine lt_of_lt_of_le (Finset.sum_lt_sum_of_nonempty
    (s := Finset.univ) ⟨⟨0,hr⟩,Finset.mem_univ _⟩ ?_) hx
  intro i _
  exact sub_lt_self _ (mul_pos hδ (sub_pos.mpr (Nat.cast_lt.mpr i.isLt)))
theorem inside_limit {r : ℕ} (x : Fin r → ℝ) (i : Fin r) :
    Tendsto (fun δ : ℝ => inside x δ i) (𝓝[>] 0) (𝓝 (x i)) := by
  have h : Continuous (fun δ : ℝ => inside x δ i) :=
    continuous_const.sub (continuous_id.mul continuous_const)
  simpa [inside] using (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
theorem leading_budget {r : ℕ} (x : Fin r → ℝ)
    (hx : ∑ i, x i < -log (4 + 2*(r:ℝ))) :
    (4+2*(r:ℝ)) * (∏ i, exp (x i)) < 1 := by
  rw [← Real.exp_sum]
  have h := Real.exp_lt_exp.mpr hx
  rw [Real.exp_neg, Real.exp_log (by positivity)] at h
  rw [mul_comm]
  rw [← one_div] at h
  exact (lt_div_iff₀ (by positivity : 0 < 4+2*(r:ℝ))).mp h
theorem root_iff {r : ℕ} (x : Fin r → ℝ) (w : ℝ) :
    (∏ i, (1 - exp (x i) * w)) = 0 ↔ ∃ i, w = exp (-x i) := by
  rw [Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero, exp_neg]
  apply exists_congr
  intro i
  rw [← one_div, eq_div_iff (exp_ne_zero _), mul_comm w]
  exact eq_comm
theorem diagonal_inside {r : ℕ} (hr : 0 < r) :
    let x : Fin r → ℝ := fun _ => -log (4+2*(r:ℝ)) / (r:ℝ)
    (∀ δ > 0, StrictMono (inside x δ) ∧ (4+2*(r:ℝ)) * (∏ i, exp (inside x δ i)) < 1)
    ∧ (∀ i, Tendsto (fun δ : ℝ => inside x δ i) (𝓝[>] 0) (𝓝 (x i))) := by
  intro x
  refine ⟨fun δ hδ => ⟨inside_order x monotone_const δ hδ, ?_⟩, inside_limit x⟩
  exact leading_budget _ (inside_budget hr x (diagonal hr).le δ hδ)
theorem after_normalization {r : ℕ} {a b : ℝ} (u v k m : ℕ → ℝ)
    (lower : ∀ n, 1 ≤ |u n|) (upper : ∀ n, (k n + 2*r)*|v n| ≤ 1)
    (short : ∀ n, 4 ≤ k n) (pos : ∀ n, 0 < m n)
    (lim₀ : Tendsto (fun n => u n / m n) atTop (𝓝 a))
    (lim₁ : Tendsto (fun n => v n / m n) atTop (𝓝 b)) :
    (4+2*(r:ℝ))*|b| ≤ |a| := by
  apply le_of_tendsto_of_tendsto (lim₁.abs.const_mul _) lim₀.abs
  filter_upwards with n
  simp only [abs_div, abs_of_pos (pos n), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right
       (show 4+2*(r:ℝ) ≤ k n+2*r by linarith [short n]) (abs_nonneg _)).trans
        ((upper n).trans (lower n))) (pos n).le
theorem normalized_region {r : ℕ} (x : Fin r → ℝ) (a b : ℝ) (hb : b ≠ 0)
    (bound : (4+2*(r:ℝ))*|b| ≤ |a|)
    (roots : |b| * (∏ i, exp (-x i)) = |a|) :
    ∑ i, x i ≤ -log (4 + 2*(r:ℝ)) := by
  rw [← roots, mul_comm _ |b|] at bound
  have h := le_of_mul_le_mul_left bound (abs_pos.mpr hb)
  have hh := Real.log_le_log (by positivity) h
  rw [← Real.exp_sum, Real.log_exp, Finset.sum_neg_distrib] at hh
  linarith
end Coupon.RootOrder
namespace Coupon.LimitPolynomial
open Polynomial Filter Topology Real
noncomputable section
def P (r : ℕ) (b : ℕ → ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range (r+1), C (b i) * X^i
def locations {r : ℕ} (z : Fin r → ℝ) : Multiset ℝ := Finset.univ.val.map z
theorem locations_card {r : ℕ} (z : Fin r → ℝ) : (locations z).card = r := by
  simp [locations]
theorem coeff_P (r : ℕ) (b : ℕ → ℝ) (i : ℕ) :
    (P r b).coeff i = if i ≤ r then b i else 0 := by
  simp only [P, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
theorem degree_le (r : ℕ) (b : ℕ → ℝ) : (P r b).natDegree ≤ r := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_P, ite_eq_right (by omega)]
theorem eval_P (r : ℕ) (b : ℕ → ℝ) :
    (fun x => (P r b).eval x) = RolleZeros.poly r b := by
  funext x
  simp [P, RolleZeros.poly, Polynomial.eval_finsetSum]
theorem iter_deriv (p : ℝ[X]) (j : ℕ) :
    ((deriv^[j]) (fun x => p.eval x)) =
      fun x => ((derivative^[j]) p).eval x := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have e : deriv (fun x => p.eval x) = fun x => p.derivative.eval x := by
      funext x
      exact p.deriv
    rw [e, ih]
variable {r : ℕ} {b : ℕ → ℝ} {z : Fin r → ℝ}
def Vanishes (b : ℕ → ℝ) (z : Fin r → ℝ) : Prop :=
  ∀ w : ℝ, ∀ j < (locations z).count w, ((deriv^[j]) (RolleZeros.poly r b)) w = 0
theorem P_ne (nonzero : ∃ i ≤ r, b i ≠ 0) : P r b ≠ 0 := by
  obtain ⟨i,hi,h⟩ := nonzero
  intro e
  have v := coeff_P r b i
  rw [e, coeff_zero, ite_eq_left hi] at v
  exact h v.symm
theorem roots_le (nonzero : ∃ i ≤ r, b i ≠ 0) (zeros : Vanishes b z) :
    locations z ≤ (P r b).roots := by
  apply Multiset.le_iff_count.mpr
  intro w
  rw [Polynomial.count_roots]
  by_contra! h
  have bad := Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative
    (P_ne nonzero) (t := w) (n := (P r b).rootMultiplicity w) (by
      intro j hj
      have e := zeros w j (lt_of_le_of_lt hj h)
      rw [← eval_P, iter_deriv] at e
      exact e)
  exact lt_irrefl _ bad
theorem full_degree (nonzero : ∃ i ≤ r, b i ≠ 0) (zeros : Vanishes b z) :
    (P r b).natDegree = r ∧ (P r b).roots = locations z := by
  have h := roots_le nonzero zeros
  have e := Multiset.card_le_card h
  rw [locations_card] at e
  have u := (P r b).card_roots'
  have v := degree_le r b
  refine ⟨by omega, (Multiset.eq_of_le_of_card_le h ?_).symm⟩
  rw [locations_card]
  exact u.trans v
theorem factorization (nonzero : ∃ i ≤ r, b i ≠ 0) (zeros : Vanishes b z) :
    b r ≠ 0 ∧ ∀ w : ℝ, RolleZeros.poly r b w = b r * ∏ i, (w - z i) := by
  obtain ⟨d,h⟩ := full_degree nonzero zeros
  have lead : (P r b).leadingCoeff = b r := by
    rw [Polynomial.leadingCoeff, d, coeff_P, ite_eq_left (Nat.le_refl _)]
  refine ⟨lead ▸ (Polynomial.leadingCoeff_ne_zero.mpr (P_ne nonzero)), ?_⟩
  have fac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P r b)
    (by rw [h, locations_card, d])
  rw [h,lead,locations,Multiset.map_map] at fac
  intro w
  rw [← eval_P]
  change (P r b).eval w = _
  rw [← fac, Polynomial.eval_mul, Polynomial.eval_C,
    ← Finset.prod_eq_multiset_prod, Polynomial.eval_prod]
  simp
theorem root_product (nonzero : ∃ i ≤ r, b i ≠ 0) (zeros : Vanishes b z) :
    b r ≠ 0 ∧ |b r| * (∏ i, |z i|) = |b 0| := by
  obtain ⟨lead,fac⟩ := factorization nonzero zeros
  have c : RolleZeros.poly r b 0 = b 0 := by
    unfold RolleZeros.poly
    rw [Finset.sum_range_succ']
    simp
  have e := congrArg abs (fac 0)
  rw [c,abs_mul,Finset.abs_prod] at e
  exact ⟨lead, by simpa using e.symm⟩
theorem no_zero_limit (nonzero : ∃ i ≤ r, b i ≠ 0) (zeros : Vanishes b z)
    (bound : (4+2*(r:ℝ))*|b r| ≤ |b 0|) :
    b 0 ≠ 0 ∧ ∀ i, z i ≠ 0 := by
  obtain ⟨lead,e⟩ := root_product nonzero zeros
  have h : 0 < |b 0| := lt_of_lt_of_le
    (mul_pos (by positivity) (abs_pos.mpr lead)) bound
  refine ⟨abs_pos.mp h, ?_⟩
  intro i hi
  have zero : (∏ j, |z j|) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi,abs_zero])
  rw [zero,mul_zero] at e
  exact h.ne e
theorem roots_eq (x : Fin r → ℝ) (nonzero : ∃ i ≤ r, b i ≠ 0)
    (zeros : Vanishes b (fun i => exp (-x i))) :
    b r ≠ 0 ∧ |b r| * (∏ i, exp (-x i)) = |b 0| := by
  simpa only [abs_of_pos (exp_pos _)] using root_product nonzero zeros
open RolleZeros
def Clusters (I : Domains) (f : RolleZeros.Field) (z : Fin r → ℝ) :=
  ∀ w : ℝ, 0 < (locations z).count w → Cluster I f ((locations z).count w) w
theorem cluster_vanishes {I : Domains} {ε : Frame} {a : ℕ → ℕ → ℝ}
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ y ∈ I n, 0 < y)
    (small : ∀ i ≤ r, Small I r (ε i))
    (ha : ∀ i ≤ r, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (clusters : Clusters I (fun n => mix r (fun i n y => 1 + ε i n y) (a n) n) z) :
    Vanishes b z := by
  intro w j hj
  exact (perturbed_monomials hc hp small).2 _ w a b ha
    (clusters w (by omega)) j hj
theorem cluster_region {I : Domains} {ε : Frame} {a : ℕ → ℕ → ℝ} (x : Fin r → ℝ)
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ y ∈ I n, 0 < y)
    (small : ∀ i ≤ r, Small I r (ε i))
    (ha : ∀ i ≤ r, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (clusters : Clusters I (fun n => mix r (fun i n y => 1 + ε i n y) (a n) n)
      (fun i => exp (-x i)))
    (nonzero : ∃ i ≤ r, b i ≠ 0) (bound : (4+2*(r:ℝ))*|b r| ≤ |b 0|) :
    ∑ i, x i ≤ -log (4+2*(r:ℝ)) := by
  obtain ⟨lead,prod⟩ := roots_eq x nonzero (cluster_vanishes hc hp small ha clusters)
  exact RootOrder.normalized_region x (b 0) (b r) lead bound prod
theorem roots_strict {J : Set ℝ} {f : ℝ → ℝ} {u : ℕ → ℝ} (h : Roots J f r u) :
    StrictMono (fun i : Fin r => u i.val) := by
  cases r with
  | zero => intro i; exact Fin.elim0 i
  | succ k =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact h.2 i.val (Nat.succ_lt_succ i.isLt)
theorem extract_clusters {I : Domains} {f : RolleZeros.Field} {u : ℕ → ℕ → ℝ}
    (roots : ∀ᶠ n in atTop, Roots (I n) (f n) r (u n))
    (lim : ∀ i : Fin r, Tendsto (fun n => u n i.val) atTop (𝓝 (z i))) :
    Clusters I f z := by
  intro w _
  let S := Finset.univ.filter (fun i : Fin r => w = z i)
  let p := (locations z).count w
  have card : S.card = p := by
    exact (Multiset.count_map z Finset.univ.val w).symm
  let e : Fin p ↪o Fin r := S.orderEmbOfFin card
  let v := fun n i => if hi : i < p then u n (e ⟨i,hi⟩).val else (0:ℝ)
  have ev (n i : ℕ) (hi : i < p) : v n i = u n (e ⟨i,hi⟩).val := dite_eq_left hi
  refine ⟨v, roots.mono ?_, ?_⟩
  · intro n hn
    constructor
    · intro i hi
      rw [ev n i hi]
      exact hn.1 _ (e ⟨i,hi⟩).isLt
    · intro i hi
      have hs : i < p := by omega
      rw [ev n i hs, ev n (i+1) hi]
      exact roots_strict hn (e.strictMono (show (⟨i,hs⟩ : Fin p) < ⟨i+1,hi⟩ from Nat.lt_succ_self _))
  · intro i hi
    have mem : e ⟨i,hi⟩ ∈ S := Finset.orderEmbOfFin_mem S card _
    have eq : w = z (e ⟨i,hi⟩) := (Finset.mem_filter.mp mem).2
    have t := lim (e ⟨i,hi⟩)
    rw [← eq] at t
    simpa only [ev _ i hi] using t
theorem ordered_region {I : Domains} {ε : Frame} {a u : ℕ → ℕ → ℝ} (x : Fin r → ℝ)
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ y ∈ I n, 0 < y)
    (small : ∀ i ≤ r, Small I r (ε i))
    (ha : ∀ i ≤ r, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (roots : ∀ᶠ n in atTop, Roots (I n)
      (mix r (fun i n y => 1 + ε i n y) (a n) n) r (u n))
    (lim : ∀ i : Fin r, Tendsto (fun n => u n i.val) atTop (𝓝 (exp (-x i))))
    (nonzero : ∃ i ≤ r, b i ≠ 0) (bound : (4+2*(r:ℝ))*|b r| ≤ |b 0|) :
    ∑ i, x i ≤ -log (4+2*(r:ℝ)) :=
  cluster_region x hc hp small ha (extract_clusters roots lim) nonzero bound
theorem normalized_nonzero {a : ℕ → ℕ → ℝ} {M : ℕ → ℝ}
    (pos : ∀ n, 0 < M n)
    (attain : ∀ n, ∃ i ≤ r, |a n i| = M n)
    (lim : ∀ i ≤ r, Tendsto (fun n => a n i / M n) atTop (𝓝 (b i))) :
    ∃ i ≤ r, b i ≠ 0 := by
  by_contra! h
  have small : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (r+1), |a n i / M n| < 1 := by
    rw [eventually_all_finset]
    intro i hi
    have hr : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have t := (lim i hr).abs
    exact t.eventually (gt_mem_nhds (by rw [h i hr, abs_zero]; exact zero_lt_one))
  obtain ⟨n,hn⟩ := small.exists
  obtain ⟨i,hi,e⟩ := attain n
  have bad := hn i (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi))
  rw [abs_div, e, abs_of_pos (pos n), div_self (pos n).ne'] at bad
  exact lt_irrefl _ bad
theorem eventual_bounds {a : ℕ → ℕ → ℝ} {M k : ℕ → ℝ}
    (lead : b r ≠ 0)
    (pos : ∀ n, 1 ≤ M n)
    (short : ∀ n, 4 ≤ k n)
    (upper : ∀ n, (k n + 2*r)*|a n r| ≤ 1)
    (lim : Tendsto (fun n => a n r / M n) atTop (𝓝 (b r))) :
    ∀ᶠ n in atTop, M n ≤ 2 / |b r| ∧ k n ≤ 2 / |b r| := by
  have h := abs_pos.mpr lead
  have e := lim.abs.eventually (lt_mem_nhds (show |b r|/2 < |b r| by linarith))
  filter_upwards [e] with n hn
  have p := pos n
  have pm : 0 < M n := by linarith
  rw [abs_div, abs_of_pos pm, lt_div_iff₀ pm] at hn
  have s := short n
  have q : k n * |a n r| ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith : k n ≤ k n + 2*r) (abs_nonneg _)) (upper n)
  have t : |a n r| ≤ 1 :=
    le_trans (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ k n by linarith)) q
  have w : |b r|/2 ≤ |a n r| :=
    le_trans (le_mul_of_one_le_right (by positivity) p) hn.le
  constructor
  · rw [le_div_iff₀ h]
    linarith
  · rw [le_div_iff₀ h]
    linarith [mul_le_mul_of_nonneg_left w (show 0 ≤ k n by linarith)]
theorem normalized_limits {I : Domains} {ε : Frame} {a u : ℕ → ℕ → ℝ} {M k : ℕ → ℝ}
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ y ∈ I n, 0 < y)
    (small : ∀ i ≤ r, Small I r (ε i))
    (pos : ∀ n, 1 ≤ M n)
    (attain : ∀ n, ∃ i ≤ r, |a n i| = M n)
    (lower : ∀ n, 1 ≤ |a n 0|) (short : ∀ n, 4 ≤ k n)
    (upper : ∀ n, (k n + 2*r)*|a n r| ≤ 1)
    (ha : ∀ i ≤ r, Tendsto (fun n => a n i / M n) atTop (𝓝 (b i)))
    (roots : ∀ᶠ n in atTop, Roots (I n)
      (mix r (fun i n y => 1 + ε i n y) (fun i => a n i / M n) n) r (u n))
    (lim : ∀ i : Fin r, Tendsto (fun n => u n i.val) atTop (𝓝 (z i))) :
    b r ≠ 0 ∧ b 0 ≠ 0 ∧ (∀ i, z i ≠ 0) ∧ |b r| * (∏ i, |z i|) = |b 0| ∧
      (4+2*(r:ℝ))*|b r| ≤ |b 0| ∧
      ∀ᶠ n in atTop, M n ≤ 2 / |b r| ∧ k n ≤ 2 / |b r| := by
  have p (n : ℕ) : 0 < M n := lt_of_lt_of_le zero_lt_one (pos n)
  have nz := normalized_nonzero p attain ha
  have top := ha r le_rfl
  have bound := RootOrder.after_normalization (r := r) (fun n => a n 0)
    (fun n => a n r) k M lower upper short p (ha 0 (Nat.zero_le _)) top
  have vanish := cluster_vanishes (a := fun n i => a n i / M n)
    hc hp small ha (extract_clusters roots lim)
  obtain ⟨lead,prod⟩ := root_product nz vanish
  obtain ⟨base,none⟩ := no_zero_limit nz vanish bound
  exact ⟨lead,base,none,prod,bound,eventual_bounds lead pos short upper top⟩
theorem scale_roots {J : Set ℝ} {H : Frame} {a u : ℕ → ℝ} {n : ℕ}
    (s : ℝ) (h : Roots J (mix r H a n) r u) :
    Roots J (mix r H (fun i => a i / s) n) r u := by
  refine ⟨fun i hi => ⟨(h.1 i hi).1, ?_⟩, h.2⟩
  have e := congrArg (fun t : ℝ => s⁻¹ * t) (h.1 i hi).2
  simp only [mix, Finset.mul_sum, mul_zero] at e
  unfold mix
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro j _
  ring
theorem normalized_region {I : Domains} {ε : Frame} {a u : ℕ → ℕ → ℝ} {M k : ℕ → ℝ}
    (x : Fin r → ℝ)
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ y ∈ I n, 0 < y)
    (small : ∀ i ≤ r, Small I r (ε i))
    (pos : ∀ n, 1 ≤ M n)
    (attain : ∀ n, ∃ i ≤ r, |a n i| = M n)
    (lower : ∀ n, 1 ≤ |a n 0|) (short : ∀ n, 4 ≤ k n)
    (upper : ∀ n, (k n + 2*r)*|a n r| ≤ 1)
    (ha : ∀ i ≤ r, Tendsto (fun n => a n i / M n) atTop (𝓝 (b i)))
    (roots : ∀ᶠ n in atTop, Roots (I n)
      (mix r (fun i n y => 1 + ε i n y) (a n) n) r (u n))
    (lim : ∀ i : Fin r, Tendsto (fun n => u n i.val) atTop (𝓝 (exp (-x i)))) :
    ∑ i, x i ≤ -log (4+2*(r:ℝ)) := by
  obtain ⟨lead,_,_,prod,bound,_⟩ :=
    normalized_limits (z := fun i => exp (-x i)) hc hp small pos attain lower short upper ha
      (roots.mono fun n hn => scale_roots (M n) hn) lim
  simp only [abs_of_pos (exp_pos _)] at prod
  exact RootOrder.normalized_region x (b 0) (b r) lead bound prod
end
end Coupon.LimitPolynomial
namespace Coupon.CauchyGrid
open Finset Metric
open scoped Real
noncomputable section
def weight (s : Finset ℕ) (x : ℕ → ℂ) (i : ℕ) : ℂ :=
  ∏ j ∈ s.erase i, (-x j) / (x i - x j)
theorem partial_fraction {x : ℕ → ℂ} (hx : Function.Injective x) (s : Finset ℕ)
    (z : ℂ) (hz : ∀ i ∈ s, z ≠ x i) :
    (∏ j ∈ s, (-x j) / (z - x j)) =
      1 - ∑ i ∈ s, weight s x i * (z / (z - x i)) := by
  induction s using Finset.induction_on generalizing z with
  | empty => simp
  | @insert a s ha ih =>
    have hza := sub_ne_zero.mpr (hz a (mem_insert_self _ _))
    have hxs (i : ℕ) (hi : i ∈ s) : x a ≠ x i := fun e => ha (hx e ▸ hi)
    have hzs (i : ℕ) (hi : i ∈ s) : z ≠ x i := hz i (mem_insert_of_mem hi)
    have hw : weight (insert a s) x a =
        1 - ∑ i ∈ s, weight s x i * (x a / (x a - x i)) := by
      rw [weight, erase_insert ha, ih (x a) hxs]
    rw [prod_insert ha, ih z hzs, sum_insert ha, hw, mul_sub, mul_one, sub_mul, one_mul,
        ← sub_sub, sub_sub_eq_add_sub, mul_sum, sum_mul]
    have hi : ∀ i ∈ s, weight (insert a s) x i * (z / (z - x i)) =
        weight s x i * (x a / (x a - x i)) * (z / (z - x a)) +
        -x a / (z - x a) * (weight s x i * (z / (z - x i))) := by
      intro i hi
      have hia : i ≠ a := fun e => ha (e ▸ hi)
      have hd := sub_ne_zero.mpr (hxs i hi)
      have hd' := sub_ne_zero.mpr (hzs i hi)
      rw [weight, erase_insert_of_ne hia.symm, prod_insert (fun h => ha (mem_erase.mp h).2),
        weight, ← neg_sub (x a) (x i)]
      field_simp
      ring
    rw [sum_congr rfl hi, sum_add_distrib]
    have he : -x a / (z - x a) = 1 - z / (z - x a) := by field_simp; ring
    rw [he]
    ring
theorem circle_sum (s : Finset ℕ) (g : ℕ → ℂ → ℂ)
    (hg : ∀ i ∈ s, ContinuousOn (g i) (sphere 0 (1/2))) :
    ContinuousOn (fun z => ∑ i ∈ s, g i z) (sphere 0 (1/2)) ∧
    (∮ z in C(0, 1/2), ∑ i ∈ s, g i z) = ∑ i ∈ s, ∮ z in C(0, 1/2), g i z := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨continuousOn_const, by simp [circleIntegral]⟩
  | @insert a s ha ih =>
    obtain ⟨hc, he⟩ := ih (fun i hi => hg i (mem_insert_of_mem hi))
    have hb := hg a (mem_insert_self _ _)
    simp_rw [sum_insert ha]
    exact ⟨hb.add hc, (circleIntegral.integral_add
      (hb.circleIntegrable (by norm_num)) (hc.circleIntegrable (by norm_num))).trans
      (by rw [he])⟩
theorem integral_error {x : ℕ → ℂ} (hx : Function.Injective x) (s : Finset ℕ)
    (hs : ∀ i ∈ s, ‖x i‖ ≤ 1/16) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (closedBall 0 (1/2))) :
    (∮ z in C(0, 1/2), (∏ j ∈ s, -x j / (z - x j)) * (z⁻¹ * f z)) =
      (2 * (π : ℂ) * Complex.I) * (f 0 - ∑ i ∈ s, weight s x i * f (x i)) := by
  let g (i : ℕ) (z : ℂ) := weight s x i * ((z - x i)⁻¹ * f z)
  have hc := hd.continuousOn.mono sphere_subset_closedBall
  have hn (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (1/2)) : ‖z‖ = 1/2 := by
    simpa using mem_sphere.mp hz
  have h0 (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (1/2)) : z ≠ 0 := by
    intro e
    simpa [e] using hn z hz
  have he (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (1/2)) (i : ℕ) (hi : i ∈ s) : z ≠ x i := by
    intro e
    linarith [hs i hi, show ‖x i‖ = 1/2 by rw [← e, hn z hz]]
  obtain ⟨hcont, hsum⟩ := circle_sum s g fun i hi => continuousOn_const.mul
    (((continuousOn_id.sub continuousOn_const).inv₀ (fun z hz =>
      sub_ne_zero.mpr (he z hz i hi))).mul hc)
  have hint : CircleIntegrable (fun z : ℂ => z⁻¹ * f z) 0 (1/2) := ((continuousOn_id.inv₀ h0).mul hc).circleIntegrable (by norm_num)
  have cv {a : ℂ} (ha : ‖a‖ < 1/2) :
      (∮ z in C(0, 1/2), (z-a)⁻¹ * f z) = 2 * (π : ℂ) * Complex.I * f a :=
    hd.circleIntegral_sub_inv_smul (mem_ball.mpr (by simpa using ha))
  have cv0 := cv (a := 0) (by norm_num)
  simp only [sub_zero] at cv0
  trans ∮ z in C(0, 1/2), z⁻¹ * f z - ∑ i ∈ s, g i z
  · apply circleIntegral.integral_congr (by norm_num)
    intro z hz
    dsimp only
    rw [partial_fraction hx s z (he z hz), sub_mul, one_mul, sum_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    dsimp only [g]
    have := h0 z hz
    rw [mul_assoc, div_eq_mul_inv]
    field_simp
  · rw [circleIntegral.integral_sub hint (hcont.circleIntegrable (by norm_num)), hsum,
      cv0, mul_sub, mul_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    dsimp only [g]
    rw [circleIntegral.integral_const_mul, cv (a := x i) (by linarith [hs i hi])]
    ring
theorem remainder {x : ℕ → ℂ} (hx : Function.Injective x) (s : Finset ℕ)
    (hs : ∀ i ∈ s, ‖x i‖ ≤ 1/16) {f : ℂ → ℂ} {M : ℝ}
    (hd : DifferentiableOn ℂ f (closedBall 0 (1/2)))
    (hb : ∀ z ∈ sphere (0 : ℂ) (1/2), ‖f z‖ ≤ M) :
    ‖f 0 - ∑ i ∈ s, weight s x i * f (x i)‖ ≤ M / 7 ^ s.card := by
  let G (z : ℂ) := (∏ j ∈ s, -x j / (z - x j)) * (z⁻¹ * f z)
  have bd (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (1/2)) :
      ‖G z‖ ≤ (1/7)^s.card * ((1/2 : ℝ)⁻¹ * M) := by
    have hn : ‖z‖ = 1/2 := by simpa using mem_sphere.mp hz
    dsimp only [G]
    rw [norm_mul, norm_prod, norm_mul, norm_inv, hn, ← prod_const]
    refine mul_le_mul (prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
      (mul_le_mul_of_nonneg_left (hb z hz) (by norm_num)) (by positivity)
      (prod_nonneg fun _ _ => by norm_num)
    intro i hi
    rw [norm_div, norm_neg]
    have h := hs i hi
    have h' := norm_sub_norm_le z (x i)
    rw [div_le_iff₀ (by linarith : 0 < ‖z - x i‖)]
    linarith
  have H := circleIntegral.norm_integral_le_of_norm_le_const (by norm_num) bd
  dsimp only [G] at H
  rw [integral_error hx s hs hd, norm_mul, norm_mul, norm_mul,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_ofNat, mul_one] at H
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * π)
  exact H.trans_eq (by rw [div_pow, one_pow]; field_simp)
end
end Coupon.CauchyGrid
namespace Coupon.GridWeights
open Finset CauchyGrid
noncomputable section
def point (m i : ℕ) : ℝ := ((m : ℝ) + i) / (32 * m)
def node (m i : ℕ) : ℂ := point m i
theorem node_inj {m : ℕ} (hm : 0 < m) : Function.Injective (node m) := by
  intro i j h
  have eq := Complex.ofReal_injective h
  unfold point at eq
  have e := (div_left_inj₀ (by positivity : (32 : ℝ) * m ≠ 0)).mp eq
  exact Nat.cast_injective (add_left_cancel e)
theorem point_bounds {m i : ℕ} (hm : 0 < m) (hi : i ∈ range (m+1)) :
    1/32 ≤ point m i ∧ point m i ≤ 1/16 := by
  have le : (i : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
  unfold point
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith
theorem distance_prod {m i : ℕ} (hi : i ≤ m) :
    (∏ j ∈ (range (m+1)).erase i, |(i : ℝ) - j|) = i.factorial * ((m-i).factorial : ℝ) := by
  let d (j : ℕ) := if j = i then (1:ℝ) else |(i:ℝ) - j|
  have H (k : ℕ) : (∏ j ∈ range k, ((j:ℝ)+1)) = k.factorial := by
    exact_mod_cast prod_range_add_one_eq_factorial k
  have left : (∏ j ∈ range i, d j) = i.factorial := by
    rw [← H, ← prod_range_reflect d i]
    apply prod_congr rfl
    intro j hj
    have lt := mem_range.mp hj
    have sub : i - 1 - j < i := by omega
    have eq : ((i - 1 - j:ℕ):ℝ) + ((j:ℝ)+1) = i := by
      exact_mod_cast (show i - 1 - j + (j + 1) = i by omega)
    simp only [d, ite_eq_right sub.ne]
    rw [abs_of_nonneg (by linarith)]
    linarith
  have right : (∏ j ∈ range (m-i), d (i+1+j)) = (m-i).factorial := by
    rw [← H]
    apply prod_congr rfl
    intro j _
    simp only [d, ite_eq_right (show i+1+j ≠ i by omega), Nat.cast_add, Nat.cast_one]
    rw [abs_of_nonpos (by linarith)]
    ring
  trans ∏ j ∈ range (m+1), d j
  · rw [← prod_erase_mul _ d (show i ∈ range (m+1) by simp [hi]), show d i = 1 by simp [d], mul_one]
    exact prod_congr rfl fun j hj => (ite_eq_right (mem_erase.mp hj).1).symm
  · rw [show m+1 = i+1+(m-i) by omega, prod_range_add, prod_range_succ, left, right]
    simp [d]
theorem weight_bound {m i : ℕ} (hm : 0 < m) (hi : i ∈ range (m+1)) :
    ‖weight (range (m+1)) (node m) i‖ ≤
      (2 * (m:ℝ))^m / m.factorial * m.choose i := by
  have le : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have he (j : ℕ) :
      ‖-node m j / (node m i - node m j)‖ = ((m:ℝ) + j) / |(i:ℝ) - j| := by
    rw [norm_div, norm_neg, node, node, ← Complex.ofReal_sub, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, point, point, ← sub_div,
        add_sub_add_left_eq_sub, abs_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)+j),
        div_div_div_cancel_right₀ (by positivity)]
  have fac : (m.choose i : ℝ) * i.factorial * (m-i).factorial = m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
  have hmf : 0 < (m.factorial:ℝ) := by positivity
  have hif : 0 < (i.factorial:ℝ) := by positivity
  have hdf : 0 < ((m-i).factorial:ℝ) := by positivity
  rw [weight, norm_prod]
  simp_rw [he]
  rw [prod_div_distrib, distance_prod le]
  calc
    _ ≤ (∏ _j ∈ (range (m+1)).erase i, 2 * (m:ℝ)) /
        (i.factorial * ((m-i).factorial:ℝ)) := by
      refine div_le_div_of_nonneg_right (prod_le_prod₀ (fun _ _ => by positivity) ?_) (by positivity)
      intro j hj
      have hh : (j:ℝ) ≤ m := by
        exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp (mem_erase.mp hj).2)
      linarith
    _ = _ := by
      rw [prod_const, card_erase_of_mem hi, card_range, Nat.add_sub_cancel]
      field_simp
      rw [← fac]
      ring
theorem total {m : ℕ} (hm : 0 < m) :
    (∑ i ∈ range (m+1), ‖weight (range (m+1)) (node m) i‖) ≤
      (4 * Real.exp 1)^m := by
  have sm : (∑ i ∈ range (m+1), (m.choose i:ℝ)) = 2^m := by
    exact_mod_cast Nat.sum_range_choose m
  calc
    _ ≤ ∑ i ∈ range (m+1), (2 * (m:ℝ))^m / m.factorial * m.choose i :=
      sum_le_sum (fun _ hi => weight_bound hm hi)
    _ = 4^m * ((m:ℝ)^m / m.factorial) := by
      rw [← mul_sum, sm, mul_pow, show (4:ℝ) = 2*2 by norm_num, mul_pow]
      ring
    _ ≤ 4^m * Real.exp m :=
      mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) _) (by positivity)
    _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul, mul_one]
theorem at_origin {m : ℕ} (hm : 0 < m) {f : ℂ → ℂ} {M δ : ℝ}
    (hd : DifferentiableOn ℂ f (Metric.closedBall 0 (1/2)))
    (hb : ∀ z ∈ Metric.sphere (0 : ℂ) (1/2), ‖f z‖ ≤ M)
    (hδ : 0 ≤ δ) (small : ∀ i ∈ range (m+1), ‖f (node m i)‖ ≤ δ) :
    ‖f 0‖ ≤ M / 7^(m+1) + (4 * Real.exp 1)^m * δ := by
  have hs (i : ℕ) (hi : i ∈ range (m+1)) : ‖node m i‖ ≤ 1/16 := by
    obtain ⟨h,h'⟩ := point_bounds hm hi
    rw [node, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < point m i)]
    exact h'
  have h := remainder (node_inj hm) _ hs hd hb
  rw [card_range] at h
  calc
    _ ≤ _ := norm_le_norm_sub_add (f 0)
      (∑ i ∈ range (m+1), weight (range (m+1)) (node m) i * f (node m i))
    _ ≤ _ := by
      refine add_le_add h ((norm_sum_le _ _).trans ?_)
      apply le_trans _ (mul_le_mul_of_nonneg_right (total hm) hδ)
      rw [sum_mul]
      exact sum_le_sum fun i hi => by rw [norm_mul]; gcongr; exact small i hi
theorem degree_bounds {n : ℝ} (hn : 8 ≤ n) :
    ∃ m : ℕ, 0 < m ∧ m+1 = ⌈3 * Real.log n⌉₊ ∧
    n^3 ≤ (7:ℝ)^(m+1) ∧ (4 * Real.exp 1)^m ≤ n^9 := by
  have hn' : 0 < n := by linarith
  have e : Real.exp 1 ≤ 4 := by
    have h := Real.exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
    have p := Real.exp_pos (1/2)
    rw [show (1:ℝ) = 1/2+1/2 by norm_num, Real.exp_add]
    nlinarith
  have hl : 1 < Real.log n := by
    apply Real.exp_strictMono.lt_iff_lt.mp
    rw [Real.exp_log hn']
    linarith
  let p := ⌈3 * Real.log n⌉₊
  have hu : (p:ℝ) < 3 * Real.log n + 1 := Nat.ceil_lt_add_one (by linarith)
  have hd : 3 * Real.log n ≤ (p:ℝ) := Nat.le_ceil _
  have hp : 1 < p := by exact_mod_cast (show (1:ℝ) < p by linarith)
  let m := p - 1
  have eq : m+1 = p := by omega
  have hm : (m:ℝ) + 1 = p := by exact_mod_cast eq
  refine ⟨m, by omega, eq, ?_, ?_⟩
  · calc
      _ = Real.exp ((3:ℕ) * Real.log n) := by
        rw [Real.exp_natCast_mul, Real.exp_log hn']
      _ ≤ Real.exp (((m+1:ℕ):ℝ) * 1) := by
        apply Real.exp_le_exp.mpr
        push_cast
        linarith
      _ ≤ _ := by
        rw [Real.exp_natCast_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) _
  · have d : 4 * Real.exp 1 ≤ Real.exp 3 := by
      rw [show (3:ℝ) = 1+1+1 by norm_num, Real.exp_add, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (by nlinarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
    calc
      _ ≤ (Real.exp 3)^m := pow_le_pow_left₀ (by positivity) d _
      _ = Real.exp ((m:ℝ) * 3) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp ((9:ℕ) * Real.log n) := Real.exp_le_exp.mpr (by push_cast; linarith)
      _ = _ := by rw [Real.exp_natCast_mul, Real.exp_log hn']
theorem detect {n : ℝ} (hn : 8 ≤ n) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (Metric.closedBall 0 (1/2)))
    (hb : ∀ z ∈ Metric.sphere (0 : ℂ) (1/2), ‖f z‖ ≤ 4*n)
    (h0 : 1 ≤ ‖f 0‖) :
    ∃ r : ℝ, 1/32 ≤ r ∧ r ≤ 1/16 ∧ 1/n^10 ≤ ‖f (r:ℂ)‖ := by
  obtain ⟨m,hm,_,h₁,h₂⟩ := degree_bounds hn
  have hn' : 0 < n := by linarith
  by_contra! H
  have h := at_origin hm hd hb (by positivity : 0 ≤ 1/n^10)
    (fun i hi => (H (point m i) (point_bounds hm hi).1 (point_bounds hm hi).2).le)
  have hq := h.trans (add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) h₁)
    (mul_le_mul_of_nonneg_right h₂ (by positivity)))
  have ha : 4*n/n^3 ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ n^2-16 by nlinarith) hn'.le]
  have he : n^9*(1/n^10) = 1/n := by field_simp
  rw [he] at hq
  linarith [show 1/n ≤ 1/8 by gcongr]
end
end Coupon.GridWeights
namespace Coupon.LogContrast
open Metric
noncomputable section
def quotient := dslope (fun z : ℂ => Complex.log (1+z)) 0
theorem derivative (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (1/2)) :
    HasDerivAt (fun w : ℂ => Complex.log (1+w)) (1/(1+z)) z := by
  have h : ‖z‖ ≤ 1/2 := by simpa using mem_closedBall.mp hz
  apply ((hasDerivAt_id' z).const_add 1).clog
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  simp only [Complex.add_re, Complex.one_re]
  linarith [(abs_le.mp ((Complex.abs_re_le_norm z).trans h)).1]
theorem at_zero : quotient 0 = 1 := by
  rw [quotient, dslope_same, (derivative 0 (mem_closedBall_self (by norm_num))).deriv]
  norm_num
theorem regular : DifferentiableOn ℂ quotient (closedBall 0 (1/2)) := by
  apply (Complex.differentiableOn_dslope (closedBall_mem_nhds _ (by norm_num))).mpr
  exact fun z hz => (derivative z hz).differentiableAt.differentiableWithinAt
theorem cancel (z : ℂ) : z * quotient z = Complex.log (1+z) := by
  simpa [quotient] using sub_smul_dslope_of_zero
    (f := fun w : ℂ => Complex.log (1+w)) (a := 0) (by simp) z
theorem bound (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (1/2)) : ‖quotient z‖ ≤ 2 := by
  by_cases he : z = 0
  · rw [he, at_zero, norm_one]; norm_num
  have bd (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) (1/2)) : ‖1/(1+w)‖ ≤ 2 := by
    have h : ‖w‖ ≤ 1/2 := by simpa using mem_closedBall.mp hw
    have h' := norm_sub_norm_le (1:ℂ) (-w)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h'
    rw [norm_div, norm_one, div_le_iff₀ (by linarith : 0 < ‖1+w‖)]
    linarith
  have B := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (derivative w hw).hasDerivWithinAt) bd (convex_closedBall 0 (1/2))
    (mem_closedBall_self (by norm_num)) hz
  simp only [add_zero, Complex.log_one, sub_zero, ← cancel z, norm_mul] at B
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr he)
  exact B.trans_eq (mul_comm _ _)
def series (k : ℕ) (l : List ℕ) (z : ℂ) :=
  (l.map fun i => z^(i-k) * quotient (z^i)).sum
theorem inside {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (1/2)) {i : ℕ} (hi : 0 < i) :
    z^i ∈ closedBall (0 : ℂ) (1/2) := by
  have h : ‖z‖ ≤ 1/2 := by simpa using mem_closedBall.mp hz
  rw [mem_closedBall, dist_zero_right, norm_pow]
  exact (pow_le_of_le_one (norm_nonneg _) (by linarith) hi.ne').trans h
theorem series_regular (k : ℕ) (l : List ℕ) (hl : ∀ i ∈ l, 0 < i) :
    DifferentiableOn ℂ (series k l) (closedBall 0 (1/2)) := by
  induction l with
  | nil => exact differentiableOn_const _
  | cons a l ih =>
    have ha := hl a (by simp)
    exact ((differentiableOn_id.pow (a-k)).mul
      (regular.comp (differentiableOn_id.pow a) (fun _ hz => inside hz ha))).add
      (ih (fun i hi => hl i (by simp [hi])))
theorem series_norm (k : ℕ) (l : List ℕ) (hl : ∀ i ∈ l, 0 < i)
    (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (1/2)) : ‖series k l z‖ ≤ 2 * l.length := by
  induction l with
  | nil => simp [series]
  | cons a l ih =>
    have h : ‖z‖ ≤ 1/2 := by simpa using mem_closedBall.mp hz
    have h₁ := ih (fun i hi => hl i (by simp [hi]))
    have h₂ := bound (z^a) (inside hz (hl a (by simp)))
    change ‖z^(a-k) * quotient (z^a) + series k l z‖ ≤ _
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_pow, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h₃ := mul_le_mul (pow_le_one₀ (norm_nonneg z) (by linarith : ‖z‖ ≤ 1) (n := a-k))
      h₂ (norm_nonneg _) zero_le_one
    linarith
theorem series_zero {k : ℕ} (hk : 0 < k) (l : List ℕ) (hl : ∀ i ∈ l, k ≤ i) :
    series k l 0 = l.count k := by
  induction l with
  | nil => simp [series]
  | cons a l ih =>
    have ha := hl a (by simp)
    change (0:ℂ)^(a-k) * quotient (0^a) + series k l 0 = _
    rw [ih (fun i hi => hl i (by simp [hi])), List.count_cons, Nat.cast_add]
    rcases ha.eq_or_lt with rfl | lt
    · simp [zero_pow hk.ne', at_zero, add_comm]
    · simp [lt.ne', zero_pow (show a-k ≠ 0 by omega)]
def factors (l : List ℕ) (r : ℝ) := (l.map fun j => 1 + r^j).prod
theorem factors_one (l : List ℕ) {r : ℝ} (hr : 0 ≤ r) : 1 ≤ factors l r := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    change 1 ≤ (1+r^a)*factors l r
    exact one_le_mul_of_one_le_of_one_le (by simp [pow_nonneg hr]) ih
theorem series_real (k : ℕ) (l : List ℕ) (hl : ∀ i ∈ l, k ≤ i)
    {r : ℝ} (hr : 0 < r) :
    (r:ℂ)^k * series k l (r:ℂ) = (Real.log (factors l r) : ℂ) := by
  induction l with
  | nil => simp [series, factors]
  | cons a l ih =>
    have h := ih (fun i hi => hl i (by simp [hi]))
    have hp : 0 < factors l r := lt_of_lt_of_le zero_lt_one (factors_one l hr.le)
    change (r:ℂ)^k * ((r:ℂ)^(a-k) * quotient ((r:ℂ)^a) + series k l r) =
      (Real.log ((1+r^a) * factors l r) : ℂ)
    rw [mul_add, h, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (hl a (by simp)),
      cancel, Real.log_mul (by positivity) hp.ne', Complex.ofReal_add,
      Complex.ofReal_log (by positivity : 0 ≤ 1 + r^a)]
    push_cast
    rfl
theorem counts {a b : ℕ} (hne : a ≠ b) : 1 ≤ ‖(a:ℂ) - b‖ := by
  have h : (a:ℂ) - b = (((a:ℝ)-b:ℝ):ℂ) := by push_cast; rfl
  rw [h, Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hne with lt|gt
  · exact (show (1:ℝ) ≤ -((a:ℝ)-b) by
      linarith [show (a:ℝ) + 1 ≤ b by exact_mod_cast lt]).trans (neg_le_abs _)
  · exact (show (1:ℝ) ≤ (a:ℝ)-b by
      linarith [show (b:ℝ) + 1 ≤ a by exact_mod_cast gt]).trans (le_abs_self _)
theorem detect {k n : ℕ} (hk : 0 < k) (hn : 8 ≤ n)
    (l r : List ℕ) (hl : ∀ i ∈ l, k ≤ i) (hr : ∀ i ∈ r, k ≤ i)
    (hl' : l.length ≤ n) (hr' : r.length ≤ n) (hne : l.count k ≠ r.count k) :
    ∃ w : ℝ, 1/32 ≤ w ∧ w ≤ 1/16 ∧
      w^k * (1/(n:ℝ)^10) ≤ |Real.log (factors l w) - Real.log (factors r w)| := by
  have a (i : ℕ) (hi : i ∈ l) := hk.trans_le (hl i hi)
  have b (i : ℕ) (hi : i ∈ r) := hk.trans_le (hr i hi)
  let f (z : ℂ) := series k l z - series k r z
  have hd : DifferentiableOn ℂ f (closedBall 0 (1/2)) :=
    (series_regular k l a).sub (series_regular k r b)
  have hb (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (1/2)) : ‖f z‖ ≤ 4*(n:ℝ) := by
    apply (norm_sub_le _ _).trans
    have h₁ := series_norm k l a z (sphere_subset_closedBall hz)
    have h₂ := series_norm k r b z (sphere_subset_closedBall hz)
    linarith [show (l.length:ℝ) ≤ n by exact_mod_cast hl',
      show (r.length:ℝ) ≤ n by exact_mod_cast hr']
  have h₀ : 1 ≤ ‖f 0‖ := by
    rw [show f 0 = (l.count k:ℂ) - r.count k by
      dsimp only [f]; rw [series_zero hk l hl, series_zero hk r hr]]
    exact counts hne
  obtain ⟨w,h₁,h₂,h⟩ := GridWeights.detect (by exact_mod_cast hn) hd hb h₀
  have hw : 0 < w := by linarith
  refine ⟨w,h₁,h₂,?_⟩
  have e : (w:ℂ)^k * f w =
      ((Real.log (factors l w) - Real.log (factors r w) : ℝ) : ℂ) := by
    dsimp only [f]
    rw [mul_sub, series_real k l hl hw, series_real k r hr hw, Complex.ofReal_sub]
  have t := congrArg norm e
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw,
      Complex.norm_real, Real.norm_eq_abs] at t
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ w^k)).trans_eq t
end
end Coupon.LogContrast
namespace Coupon.ContrastField
open LogContrast LogSwitch Real
noncomputable section
def tilt (w : ℝ) := log (1+(1-w)^2 / w)
theorem roots {w : ℝ} (hl : 1/32 ≤ w) (hh : w ≤ 1/16) :
    log 13 ≤ tilt w ∧ tilt w ≤ log 33 ∧ 0 < exp (tilt w)-1 ∧
    V (exp (tilt w)-1) = -w * U (exp (tilt w)-1) ∧
    exp (tilt w)-1 = U (exp (tilt w)-1)^2 * w := by
  have hw : 0 < w := by linarith
  let y := (1-w)^2/w
  have ha : 12 ≤ y := by
    dsimp only [y]
    rw [le_div_iff₀ hw]
    nlinarith
  have hb : y ≤ 32 := by
    dsimp only [y]
    rw [div_le_iff₀ hw]
    nlinarith
  have hp : 0 < y := by linarith
  have he : exp (tilt w)-1 = y := by
    change exp (log (1+y))-1 = y
    rw [exp_log (by linarith)]
    ring
  rw [he]
  refine ⟨log_le_log (by norm_num) (show 13 ≤ 1+y by linarith),
    log_le_log (by linarith : 0 < 1+y) (by linarith), hp, ?_⟩
  have sq : √(y^2+4*y) = (1-w^2)/w := by
    have t : y^2+4*y = ((1-w^2)/w)^2 := by
      dsimp only [y]
      field_simp
      ring
    rw [t, sqrt_sq (div_nonneg (by nlinarith) hw.le)]
  rw [U,V,sq]
  dsimp only [y]
  constructor <;> field_simp <;> ring
theorem factor (u v w : ℝ) (h : v = -w*u) (l : List ℕ)
    (hl : ∀ i ∈ l, i%2 = 0) : F u v l = u^l.sum * factors l w := by
  induction l with
  | nil => simp [F, factors]
  | cons a l ih =>
    have hh := ih (fun i hi => hl i (by simp [hi]))
    have ha := Nat.even_iff.mpr (hl a (by simp))
    change (u^a+v^a) * F u v l = u^(a+l.sum) * ((1+w^a)*factors l w)
    rw [hh, h, mul_pow, ha.neg_pow, pow_add]
    ring
theorem log_gap {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : |log a - log b| ≤ |a-b| := by
  have h (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) : log x - log y ≤ |a-b| ∨ |a-b| < x-y := by
    have p : 0 < x := by linarith
    have q : 0 < y := by linarith
    by_cases h' : x-y ≤ |a-b|
    · left
      rw [← log_div p.ne' q.ne']
      apply (log_le_sub_one_of_pos (div_pos p q)).trans
      rw [sub_le_iff_le_add, div_le_iff₀ q]
      nlinarith [abs_nonneg (a-b)]
    · exact Or.inr (lt_of_not_ge h')
  have hu := (h a b ha hb).resolve_right (not_lt_of_ge (le_abs_self _))
  have hd := (h b a hb ha).resolve_right (not_lt_of_ge (by linarith [neg_le_abs (a-b)]))
  exact abs_le.mpr ⟨by linarith, hu⟩
def base (g : List ℕ) (k q : ℕ) (y : ℝ) :=
  coverProduct y g * y^k * (if q = 0 then 1 else cycle y q)
def extra (w : ℝ) (q : ℕ) := if q = 0 then 1 else 1+w^q
theorem base_eq (g : List ℕ) (m k : ℕ) (hs : 2*k ≤ m) (he : m%2 = 0)
    {w y : ℝ} (hy : 0 < y) (hv : V y = -w * U y) (hu : y = U y^2*w) :
    base g k (m-2*k) y = (coverProduct y g * U y^m) * w^k * extra w (m-2*k) := by
  have hz : (if m-2*k = 0 then 1 else cycle y (m-2*k)) =
      U y^(m-2*k) * extra w (m-2*k) := by
    by_cases h : m-2*k = 0
    · simp [h, extra]
    · have e := Nat.even_iff.mpr (show (m-2*k)%2 = 0 by omega)
      rw [extra, ite_eq_right h, ite_eq_right h, cycle_trace, trace_roots hy, hv, mul_pow, e.neg_pow]
      ring
  rw [base, hz]
  have b : y^k = U y^(2*k) * w^k := by
    calc
      _ = (U y^2*w)^k := congrArg (fun x : ℝ => x^k) hu
      _ = _ := by rw [mul_pow, pow_mul]
  have c : U y^m = U y^(2*k) * U y^(m-2*k) := by
    rw [← pow_add, Nat.add_sub_of_le hs]
  rw [b,c]
  ring
theorem scale {w y : ℝ} (hy : 0 < y) (hw : 0 ≤ w) (hv : V y = -w * U y)
    (g : List ℕ) (hg : ∀ i ∈ g, i%2 = 0) (m : ℕ) :
    0 < coverProduct y g * U y^m := by
  have hp := (root_bounds hy).1
  have h : 0 < factors g w := zero_lt_one.trans_le (factors_one g hw)
  rw [cover_eq_F hy, factor _ _ w hv g hg]
  positivity
theorem decompose {w y : ℝ} (hy : 0 < y) (hv : V y = -w * U y)
    (A g l : List ℕ) (pa : A.Perm (g++l)) (hl : ∀ i ∈ l, i%2 = 0) :
    coverProduct y A = (coverProduct y g * U y^l.sum) * factors l w := by
  have p : F (U y) (V y) A = F (U y) (V y) (g++l) :=
    (pa.map (fun i => U y^i+V y^i)).prod_eq
  rw [cover_eq_F hy, cover_eq_F hy, p, F_append, factor _ _ w hv l hl, mul_assoc]
theorem both {n k : ℕ} (hn : 8 ≤ n) (hk : 0 < k)
    (A B g l r : List ℕ) (pa : A.Perm (g++l)) (pb : B.Perm (g++r))
    (hg : ∀ i ∈ g, i%2 = 0) (hl : ∀ i ∈ l, k ≤ i ∧ i%2 = 0)
    (hr : ∀ i ∈ r, k ≤ i ∧ i%2 = 0) (hl' : l.length ≤ n) (hr' : r.length ≤ n)
    (hcount : l.count k ≠ r.count k) (he : r.sum = l.sum) (hs : 2*k ≤ l.sum)
    (hm : l.sum%2 = 0) :
    ∃ t : ℝ, log 13 ≤ t ∧ t ≤ log 33 ∧
      let y := exp t-1
      let C := base g k (l.sum-2*k) y
      let a := coverProduct y A
      let b := coverProduct y B
      0 < C ∧ 0 < a ∧ 0 < b ∧
      (1/32)^k * (1/(n:ℝ)^10) ≤ |log (a/b)| ∧
      1/(2*(n:ℝ)^10) ≤ |a-b|/C := by
  obtain ⟨w,hw,hw',hd⟩ := detect hk hn l r (fun i hi => (hl i hi).1)
    (fun i hi => (hr i hi).1) hl' hr' hcount
  obtain ⟨ha,hb,hy,hv,hu⟩ := roots hw hw'
  refine ⟨tilt w,ha,hb,?_⟩
  let y := exp (tilt w)-1
  let P := coverProduct y g * U y^l.sum
  let d := extra w (l.sum-2*k)
  have hw₀ : 0 < w := by linarith
  have hP : 0 < P := scale hy hw₀.le hv g hg _
  have hl₁ := factors_one l hw₀.le
  have hr₁ := factors_one r hw₀.le
  have hl₀ := zero_lt_one.trans_le hl₁
  have hr₀ := zero_lt_one.trans_le hr₁
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have de : 1 ≤ d ∧ d ≤ 2 := by
    unfold d extra
    split
    · norm_num
    · have le := pow_le_one₀ hw₀.le (by linarith : w ≤ 1) (n := l.sum-2*k)
      have := pow_nonneg hw₀.le (l.sum-2*k)
      constructor <;> linarith
  have dp := zero_lt_one.trans_le de.1
  dsimp only
  rw [base_eq g l.sum k hs hm hy hv hu, decompose hy hv A g l pa (fun i hi => (hl i hi).2),
      decompose hy hv B g r pb (fun i hi => (hr i hi).2), he]
  change 0 < P*w^k*d ∧ 0 < P*factors l w ∧ 0 < P*factors r w ∧
    _ ≤ |log (P*factors l w/(P*factors r w))| ∧
    _ ≤ |P*factors l w - P*factors r w|/(P*w^k*d)
  refine ⟨by positivity,by positivity,by positivity,?_,?_⟩
  · rw [mul_div_mul_left _ _ hP.ne', log_div hl₀.ne' hr₀.ne']
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hw k)
      (by positivity)).trans hd
  · rw [← mul_sub, abs_mul, abs_of_pos hP, le_div_iff₀ (by positivity)]
    calc
      _ = P * (w^k * (1/(n:ℝ)^10)) * (d/2) := by ring
      _ ≤ P * (w^k * (1/(n:ℝ)^10)) := mul_le_of_le_one_right (by positivity)
        (by linarith [de.2])
      _ ≤ _ := mul_le_mul_of_nonneg_left (hd.trans (log_gap hl₁ hr₁)) hP.le
end
end Coupon.ContrastField
namespace Coupon.ContrastLists
open ContrastField LogSwitch Real
noncomputable section
def common (A B : List ℕ) := A.diff (A.diff B)
theorem split (A B : List ℕ) :
    A.Perm (common A B ++ A.diff B) ∧ B.Perm (common A B ++ B.diff A) := by
  constructor <;> rw [List.perm_iff_count] <;> intro i <;>
    simp only [List.count_append,common,List.count_diff] <;> omega
theorem rest (A B : List ℕ) (k : ℕ) (ha : ∀ i ∈ A, i%2=0)
    (h : ∀ i < k, A.count i = B.count i) : ∀ i ∈ A.diff B, k ≤ i ∧ i%2=0 := by
  intro i hi
  refine ⟨?_,ha i (List.diff_subset _ _ hi)⟩
  by_contra! p
  have w : 0 < (A.diff B).count i := List.count_pos_iff.mpr hi
  rw [List.count_diff,h i p,Nat.sub_self] at w
  omega
theorem length_bound (l : List ℕ) (k : ℕ) (hl : ∀ i ∈ l, k ≤ i ∧ i%2=0) :
    k*l.length ≤ l.sum ∧ l.sum%2=0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨p,q⟩ := ih (fun i hi => hl i (by simp [hi]))
    obtain ⟨s,t⟩ := hl a (by simp)
    rw [List.length_cons, List.sum_cons, Nat.mul_succ]
    omega
theorem size (l : List ℕ) (k : ℕ) (hl : ∀ i ∈ l, k ≤ i ∧ i%2=0)
    (h : l.sum < 2*k) : l = [] ∨ l = [l.sum] := by
  have h₁ : l.length < 2 := by
    by_contra! p
    have := Nat.mul_le_mul_left k p
    have := (length_bound l k hl).1
    rw [Nat.mul_comm 2] at h
    omega
  match l with
  | [] => simp
  | [a] => simp
  | _::_::_ => simp at h₁
theorem detect {n k : ℕ} (hn : 8 ≤ n) (hk : 0 < k)
    (A B : List ℕ) (ha : ∀ i ∈ A, i%2=0) (hb : ∀ i ∈ B, i%2=0)
    (ea : A.sum = n) (eb : B.sum = n)
    (hc : ∀ i < k, A.count i = B.count i) (hne : A.count k ≠ B.count k) :
    ∃ t : ℝ, log 13 ≤ t ∧ t ≤ log 33 ∧
      let y := exp t-1
      let C := base (common A B) k ((A.diff B).sum-2*k) y
      let a := coverProduct y A
      let b := coverProduct y B
      0 < C ∧ 0 < a ∧ 0 < b ∧
      (1/32)^k * (1/(n:ℝ)^10) ≤ |log (a/b)| ∧
      1/(2*(n:ℝ)^10) ≤ |a-b|/C := by
  obtain ⟨pa,pb⟩ := split A B
  have la := rest A B k ha hc
  have lb := rest B A k hb (fun i hi => (hc i hi).symm)
  have x := pa.sum_eq
  have y := pb.sum_eq
  rw [List.sum_append] at x y
  have e : (B.diff A).sum = (A.diff B).sum := by omega
  have ne : (A.diff B).count k ≠ (B.diff A).count k := by
    rw [List.count_diff, List.count_diff]
    omega
  have h₁ := length_bound (A.diff B) k la
  have h₂ := length_bound (B.diff A) k lb
  have ba : (A.diff B).length ≤ n :=
    (Nat.le_mul_of_pos_left _ hk).trans (h₁.1.trans (by omega))
  have bb : (B.diff A).length ≤ n :=
    (Nat.le_mul_of_pos_left _ hk).trans (h₂.1.trans (by omega))
  have hs : 2*k ≤ (A.diff B).sum := by
    by_contra! p
    have ha' := size (A.diff B) k la p
    have hb' := size (B.diff A) k lb (by omega)
    have np : (A.diff B).sum ≠ 0 := by
      intro h
      have eq : (A.diff B).length = 0 := by
        have u := Nat.le_mul_of_pos_left (A.diff B).length hk
        omega
      have eq' : (B.diff A).length = 0 := by
        have u := Nat.le_mul_of_pos_left (B.diff A).length hk
        omega
      exact ne (by rw [List.length_eq_zero_iff.mp eq, List.length_eq_zero_iff.mp eq'])
    have a' := ha'.resolve_left (fun u => np (by rw [u]; rfl))
    have b' := hb'.resolve_left (fun u => np (by rw [← e, u]; rfl))
    exact ne (congrArg (List.count k) (a'.trans ((congrArg (fun i => [i]) e.symm).trans b'.symm)))
  exact both hn hk A B _ _ _ pa pb (fun i hi => ha i (List.diff_subset _ _ hi))
    la lb ba bb ne e hs h₁.2
theorem short_scale {n : ℝ} (hn : 0 < n) (K : ℝ) {k : ℕ} (hk : k ≤ K * log n) :
    n ^ (-(10 + K * log 32)) ≤ (1/32)^k * (1/n^10) := by
  have ht : 0 ≤ log 32 := log_nonneg (by norm_num)
  calc
    _ = exp (log n * (-(10 + K * log 32))) := Real.rpow_def_of_pos hn _
    _ ≤ exp ((k:ℝ) * log (1/32) - (10:ℕ) * log n) := by
      apply exp_le_exp.mpr
      rw [log_div (by norm_num) (by norm_num), log_one]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hk ht]
    _ = _ := by
      rw [exp_sub, exp_natCast_mul, exp_natCast_mul, exp_log hn, exp_log (by norm_num)]
      ring
end
end Coupon.ContrastLists
namespace Coupon
def Sign (s : Bool) (x : Int) : Prop := if s then 0 < x else x < 0
def Alt (f : Nat → Int) : Nat → Bool → Nat → Prop
  | 0, _, _ => True
  | r+1, s, lo => ∃ i, lo ≤ i ∧ Sign s (f i) ∧ Alt f r (!s) (i+1)
theorem opposite {s : Bool} {x : Int} (h : Sign s x) : ¬ Sign (!s) x := by
  cases s <;> simp [Sign] at * <;> omega
def Local (f g : Nat → Int) :=
  ∀ i s, Sign s (g i) → ∃ j, j ≤ i ∧ i ≤ j+1 ∧ Sign s (f j)
theorem pull {f g : Nat → Int} (h : Local f g) (r : Nat) (s : Bool) (lo : Nat)
    (avoid : ∀ j, lo = j+1 → ¬ Sign s (f j)) (a : Alt g r s lo) :
    Alt f r s lo := by
  induction r generalizing s lo with
  | zero => trivial
  | succ r ih =>
    obtain ⟨i, hi, si, tail⟩ := a
    obtain ⟨j, ji, ij, sj⟩ := h i s si
    have lj : lo ≤ j := by
      by_cases hj : lo = j+1
      · exact False.elim (avoid j hj sj)
      · omega
    refine ⟨j, lj, sj, ih (!s) (j+1) ?_ ?_⟩
    · intro k eq
      have e : k = j := by omega
      rw [e]
      exact opposite sj
    · cases r with
      | zero => trivial
      | succ r =>
        obtain ⟨k, hk, u, v⟩ := tail
        exact ⟨k, by omega, u, v⟩
def step (b : Nat → Int) (i : Nat) : Int :=
  (i : Int) * b i + ((i+1 : Nat) : Int) * b (i+1)
def row (b : Nat → Int) : Nat → Nat → Int
  | 0 => b
  | d+1 => step (row b d)
def output (b : Nat → Int) (i : Nat) : Int := row b i 0
def frontier (b : Nat → Int) (d i : Nat) : Int :=
  if i < d then output b i else row b d (i-d)
theorem witness (i : Nat) (b : Nat → Int) (s : Bool) (h : Sign s (step b i)) :
    Sign s (b i) ∨ Sign s (b (i+1)) := by
  have k : (0:Int) ≤ i := by omega
  have l : (0:Int) ≤ ((i:Int)+1) := by omega
  apply Classical.byContradiction
  intro hn
  cases s <;> simp [Sign, step] at h hn ⊢
  · have x := Int.mul_nonneg k hn.1
    have y := Int.mul_nonneg l hn.2
    omega
  · have x := Int.mul_nonpos_of_nonneg_of_nonpos k hn.1
    have y := Int.mul_nonpos_of_nonneg_of_nonpos l hn.2
    omega
theorem frontier_local (b : Nat → Int) (d : Nat) :
    Local (frontier b d) (frontier b (d+1)) := by
  intro i s h
  by_cases e : i ≤ d
  · refine ⟨i, Nat.le_refl _, by omega, ?_⟩
    by_cases lt : i < d
    · simpa [frontier, lt, show i < d+1 by omega] using h
    · have u : i = d := by omega
      subst i
      simpa [frontier, output] using h
  · let j := i-(d+1)
    have hi : i = d+1+j := by omega
    have hs : Sign s (step (row b d) j) := by
      simpa [frontier, row, j, show ¬ i < d+1 by omega] using h
    rcases witness j (row b d) s hs with a | a
    · exact ⟨d+j, by omega, by omega, by simpa [frontier, show ¬ d+j < d by omega] using a⟩
    · exact ⟨d+(j+1), by omega, by omega, by simpa [frontier, show ¬ d+(j+1) < d by omega] using a⟩
theorem frontier_bound (b : Nat → Int) (d r : Nat) (s : Bool)
    (a : Alt (frontier b d) r s 0) : Alt b r s 0 := by
  induction d with
  | zero =>
    have e : frontier b 0 = b := by funext i; simp [frontier, row]
    rwa [e] at a
  | succ d ih => exact ih (pull (frontier_local b d) r s 0 (by intros; omega) a)
theorem finite_prefix {f : Nat → Int} {r lo : Nat} {s : Bool} (a : Alt f r s lo) :
    ∃ d, ∀ g : Nat → Int, (∀ i, i < d → g i = f i) → Alt g r s lo := by
  induction r generalizing lo s with
  | zero => exact ⟨0, fun _ _ => trivial⟩
  | succ r ih =>
    obtain ⟨i, hi, si, t⟩ := a
    obtain ⟨d, hd⟩ := ih t
    refine ⟨d+i+1, fun g e => ⟨i, hi, ?_, hd g (fun j h => e j (by omega))⟩⟩
    rwa [e i (by omega)]
theorem variation (b : Nat → Int) (r : Nat) (s : Bool)
    (a : Alt (output b) r s 0) : Alt b r s 0 := by
  obtain ⟨d, hd⟩ := finite_prefix a
  exact frontier_bound b d r s (hd _ (by intro i h; simp [frontier, h]))
def dot (a b : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => dot a b n + a n * b n
def advance (a : Nat → Int) (j : Nat) : Int :=
  (j : Int) * (a j + a (j-1))
def onto : Nat → Nat → Int
  | 0 => fun k => if k = 0 then 1 else 0
  | d+1 => advance (onto d)
theorem support (d k : Nat) (h : d < k) : onto d k = 0 := by
  induction d generalizing k with
  | zero => simp [onto, show k ≠ 0 by omega]
  | succ d ih =>
    simp [onto, advance, ih k (by omega), ih (k-1) (by omega)]
theorem adjoint (a b : Nat → Int) (n : Nat) :
    dot a (step b) n =
    dot (advance a) b n + (n:Int) * a (n-1) * b n := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot, dot, ih]
    simp only [step, advance, Nat.add_sub_cancel]
    grind only
theorem shift (b : Nat → Int) (d : Nat) :
    row b (d+1) = row (step b) d := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg step ih
theorem fibres (b : Nat → Int) (d : Nat) :
    output b d = dot (onto d) b (d+1) := by
  induction d generalizing b with
  | zero => simp [output, row, dot, onto]
  | succ d ih =>
    change row b (d+1) 0 = _
    rw [shift]
    change output (step b) d = _
    rw [ih, adjoint]
    conv => rhs; rw [dot, onto]
    simp only [advance, support d (d+1) (by omega)]
    grind only
theorem variation_fibres (b : Nat → Int) (r : Nat) (s : Bool)
    (h : Alt (fun d => dot (onto d) b (d+1)) r s 0) : Alt b r s 0 := by
  apply variation b r s
  rwa [show output b = fun d => dot (onto d) b (d+1) from funext (fibres b)]
end Coupon
namespace Coupon.Example
def G : List Nat := [4,4,10,10,12,12,12,12,20,32,36]
def H : List Nat := [6,6,6,6,8,16,16,18,18,24,40]
theorem geometry :
    G.sum = 164 ∧ H.sum = 164 ∧ G.length = 11 ∧ H.length = 11 ∧
    (G ++ H).all (fun r => r % 2 == 0 && 4 ≤ r) = true := by decide +kernel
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
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
theorem initial :
    List.zipWith sign (matching G) (matching H) =
    List.replicate 4 0 ++ List.replicate 68 1 ++ List.replicate 7 (-1) ++ [1,1,-1,0] := by
  decide +kernel
def update (i : Nat) : List Nat → List Nat
  | [] => []
  | [_] => []
  | a::b::xs => (i*a+(i+1)*b) :: update (i+1) (b::xs)
def draws : Nat → List Nat → List Nat
  | 0, _ => []
  | _+1, [] => []
  | d+1, a::xs => a :: draws d (update 0 (a::xs))
def counts (g : List Nat) :=
  draws 98 ((List.replicate 82 0 ++ (matching g).reverse).take 98)
theorem signs :
    List.zipWith sign (counts G) (counts H) =
    List.replicate 83 0 ++ [-1,1,1,1] ++ List.replicate 10 (-1) ++ [1] := by
  decide +kernel
end Coupon.Example
namespace Coupon.Example
open Coupon
def base (g : List Nat) := List.replicate 82 0 ++ (matching g).reverse
def atIndex (xs : List Nat) (i : Nat) : Int :=
  (xs[i]?.getD 0 : Nat)
def coeffDiff (i : Nat) := atIndex (base G) i - atIndex (base H) i
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
theorem four_witnesses :
    output coeffDiff 83 < 0 ∧ 0 < output coeffDiff 84 ∧
    output coeffDiff 87 < 0 ∧ 0 < output coeffDiff 97 := by
  decide +kernel
def pattern (i : Nat) (x : Int) :=
  (x < 0 → (i = 83 ∨ (86 ≤ i ∧ i ≤ 92))) ∧
  (0 < x → (84 ≤ i ∧ i ≤ 85) ∨ (93 ≤ i ∧ i ≤ 160))
instance (i : Nat) (x : Int) : Decidable (pattern i x) := by unfold pattern; infer_instance
theorem all_indices (i : Nat) : pattern i (coeffDiff i) := by
  by_cases l : i < 165
  · have h : ∀ j : Fin 165, pattern j.val (coeffDiff j.val) := by decide +kernel
    exact h ⟨i,l⟩
  · have g : (base G).length = 165 := by decide +kernel
    have h : (base H).length = 165 := by decide +kernel
    have hg : (base G)[i]? = none := List.getElem?_eq_none (by omega)
    have hh : (base H)[i]? = none := List.getElem?_eq_none (by omega)
    simp [pattern, coeffDiff, atIndex, hg, hh]
theorem block (s : Bool) (i : Nat) (h : Sign s (coeffDiff i)) :
    (s = false ∧ (i = 83 ∨ (86 ≤ i ∧ i ≤ 92))) ∨
    (s = true ∧ ((84 ≤ i ∧ i ≤ 85) ∨ (93 ≤ i ∧ i ≤ 160))) := by
  have p := all_indices i
  cases s
  · exact Or.inl ⟨rfl, p.1 h⟩
  · exact Or.inr ⟨rfl, p.2 h⟩
theorem no_five (s : Bool) : ¬ Alt (output coeffDiff) 5 s 0 := by
  intro h
  obtain ⟨i, _, hi, j, ij, hj, k, jk, hk, l, kl, hl, m, lm, hm, _⟩ :=
    variation coeffDiff 5 s h
  have a := block _ i hi
  have b := block _ j hj
  have c := block _ k hk
  have d := block _ l hl
  have e := block _ m hm
  cases s <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
    Bool.true_eq_false, false_and, true_and, or_false, false_or] at a b c d e <;> omega
theorem exact_alternation :
    Alt (output coeffDiff) 4 false 0 ∧
    (∀ s, ¬ Alt (output coeffDiff) 5 s 0) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := four_witnesses
  exact ⟨⟨83, by decide, h₁, 84, by decide, h₂, 87, by decide, h₃, 97, by decide, h₄,
      trivial⟩, no_five⟩
theorem exact_prefix :
    ∀ d : Fin 98,
      (if output coeffDiff d.val < 0 then (-1:Int)
       else if 0 < output coeffDiff d.val then 1 else 0) =
      (if d.val < 83 then 0 else if d.val = 83 then -1
       else if d.val < 87 then 1 else if d.val < 97 then -1 else 1) := by
  decide +kernel
end Coupon.Example
namespace Coupon.CycleCount
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)
theorem mem_words (n : Nat) (w : List Bool) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]
theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.Nodup, List.pairwise_map]
      exact ih.imp fun h he => h (List.cons.inj he).2
    · rw [List.Nodup, List.pairwise_map]
      exact ih.imp fun h he => h (List.cons.inj he).2
    · simp
def valid (l r : Bool) : List Bool → Bool
  | [] => !(l && r)
  | b :: w => !(l && b) && valid b r w
def cyclic : List Bool → Bool
  | [] => true
  | b :: w => valid b b w
theorem valid_iff (l r : Bool) (w : List Bool) :
    valid l r w = true ↔
      ∀ i, i ≤ w.length → ¬ ((l::w)[i]? = some true ∧ (w ++ [r])[i]? = some true) := by
  induction w generalizing l with
  | nil => cases l <;> cases r <;> simp [valid]
  | cons b w ih =>
    rw [valid, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, hw⟩ i hi
      cases i with
      | zero => cases l <;> cases b <;> simp_all
      | succ i =>
        simp only [List.getElem?_cons_succ, List.cons_append]
        exact hw i (Nat.le_of_succ_le_succ hi)
    · intro h
      constructor
      · have h0 := h 0 (Nat.zero_le _)
        cases l <;> cases b <;> simp at h0 ⊢
      · intro i hi
        exact h (i+1) (Nat.succ_le_succ hi)
theorem next_bit (b : Bool) (w : List Bool) (i : Nat) (hi : i < (b::w).length) :
    (w ++ [b])[i]? = (b::w)[(i+1) % (b::w).length]? := by
  rw [List.length_cons] at hi ⊢
  by_cases h : i < w.length
  · rw [List.getElem?_append_left h, Nat.mod_eq_of_lt (Nat.succ_lt_succ h)]
    rfl
  · rw [show i = w.length by omega, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, Nat.mod_self]
    rfl
theorem cyclic_iff (w : List Bool) :
    cyclic w = true ↔
      ∀ i, i < w.length → ¬ (w[i]? = some true ∧ w[(i+1) % w.length]? = some true) := by
  cases w with
  | nil => simp [cyclic]
  | cons b w =>
    rw [cyclic, valid_iff]
    constructor
    · intro h i hi
      rw [← next_bit b w i hi]
      exact h i (Nat.le_of_lt_succ hi)
    · intro h i hi
      rw [next_bit b w i (Nat.lt_succ_of_le hi)]
      exact h i (Nat.lt_succ_of_le hi)
def count (l r : Bool) (n k : Nat) : Nat :=
  (words n).countP fun w => valid l r w && (w.count true == k)
def coeff (n k : Nat) : Nat :=
  (words n).countP fun w => cyclic w && (w.count true == k)
def matchings (n k : Nat) : List (List Bool) :=
  (words n).filter fun w => cyclic w && (w.count true == k)
theorem mem_matchings (n k : Nat) (w : List Bool) :
    w ∈ matchings n k ↔ w.length = n ∧ w.count true = k ∧
      ∀ i, i < n → ¬ (w[i]? = some true ∧ w[(i+1) % n]? = some true) := by
  simp only [matchings, List.mem_filter, mem_words, Bool.and_eq_true, beq_iff_eq, cyclic_iff]
  constructor
  · rintro ⟨rfl, h, e⟩
    exact ⟨rfl, e, h⟩
  · rintro ⟨rfl, e, h⟩
    exact ⟨rfl, h, e⟩
theorem matchings_nodup (n k : Nat) : (matchings n k).Nodup :=
  (words_nodup n).filter _
theorem coeff_card (n k : Nat) : coeff n k = (matchings n k).length :=
  List.countP_eq_length_filter
theorem count_forced (r : Bool) (n k : Nat) :
    count true r (n+1) k = count false r n k := by
  simp [count, words, List.countP_map, Function.comp_def, valid]
theorem count_step (r : Bool) (n k : Nat) :
    count false r (n+1) (k+1) = count false r n (k+1) + count true r n k := by
  simp [count, words, List.countP_map, Function.comp_def, valid]
theorem count_zero_step (r : Bool) (n : Nat) :
    count false r (n+1) 0 = count false r n 0 := by
  simp [count, words, List.countP_map, Function.comp_def, valid]
theorem coeff_step (n k : Nat) :
    coeff (n+1) (k+1) = count false false n (k+1) + count true true n k := by
  simp [coeff, count, words, List.countP_map, Function.comp_def, cyclic]
theorem coeff_zero_step (n : Nat) : coeff (n+1) 0 = count false false n 0 := by
  simp [coeff, count, words, List.countP_map, Function.comp_def, cyclic]
theorem count_right_forced (l : Bool) (n k : Nat) :
    count l true (n+1) k = count l false n k := by
  induction n generalizing l k with
  | zero => cases l <;> cases k <;> simp [count, words, valid]
  | succ n ih =>
    cases l with
    | true => rw [count_forced, count_forced, ih]
    | false =>
      cases k with
      | zero => rw [count_zero_step true, count_zero_step false, ih]
      | succ k => rw [count_step true, count_step false, ih, ih]
def path (n k : Nat) := count false false n k
theorem path_zero (n : Nat) : path n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (count_zero_step false n).trans ih
theorem path_rec (n k : Nat) :
    path (n+2) (k+1) = path (n+1) (k+1) + path n k := by
  unfold path
  rw [count_step, count_forced]
theorem coeff_zero (n : Nat) : coeff n 0 = 1 := by
  cases n with
  | zero => rfl
  | succ n => exact (coeff_zero_step n).trans (path_zero n)
theorem coeff_paths (n k : Nat) :
    coeff (n+3) (k+1) = path (n+2) (k+1) + path n k := by
  rw [coeff_step, count_forced, count_right_forced]
  rfl
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n (k+1) + binom n k
theorem binom_step (n k : Nat) : binom (n+1) (k+1) = binom n (k+1) + binom n k := by
  rfl
theorem binom_large (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> first | omega | rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [binom, ih _ (by omega), ih _ (by omega)]
theorem binom_mul (n k : Nat) :
    (k+1) * binom (n+1) (k+1) = (n+1) * binom n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih =>
    cases k with
    | zero =>
      have hi := ih 0
      rw [binom_step (n+1) 0]
      simp only [show ∀ i, binom i 0 = 1 by intro i; rw [binom], Nat.mul_one] at hi ⊢
      omega
    | succ k =>
      have h₁ := ih (k+1)
      have h₂ := ih k
      rw [binom_step (n+1) (k+1)]
      rw [Nat.mul_add, h₁, Nat.succ_mul (k+1), h₂, Nat.succ_mul (n+1)]
      rw [← Nat.add_assoc, ← Nat.mul_add, ← binom_step]
theorem path_closed (n k : Nat) : path n k = binom (n+1-k) k := by
  match n, k with
  | _, 0 => exact path_zero _
  | 0, k+1 =>
    rw [show 0 + 1 - (k + 1) = 0 by omega]
    simp [path, count, words, binom]
  | 1, 1 => rfl
  | 1, k+2 =>
    rw [show 1 + 1 - (k + 2) = 0 by omega]
    simp [path, count, words, binom]
  | n+2, k+1 =>
    rw [path_rec, path_closed (n+1), path_closed n]
    by_cases h : k ≤ n+1
    · rw [show n+2+1-(k+1) = n+1-k+1 by omega,
          show n+1+1-(k+1) = n+1-k by omega, binom_step (n+1-k)]
    · rw [binom_large _ (k+1) (by omega), binom_large _ k (by omega),
          binom_large _ (k+1) (by omega)]
theorem coeff_binom (n k : Nat) :
    coeff (n+3) (k+1) = binom (n+3-(k+1)) (k+1) + binom (n+1-k) k := by
  rw [coeff_paths, path_closed, path_closed]
theorem coeff_mul (n k : Nat) (hn : 3 ≤ n) (hk : k < n) :
    (n-k) * coeff n k = n * binom (n-k) k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
  cases k with
  | zero => rw [coeff_zero, Nat.sub_zero, binom]
  | succ k =>
    have h := binom_mul (m+1-k) k
    rw [coeff_binom, show m+3-(k+1) = m+1-k+1 by omega, Nat.mul_add, ← h,
        ← Nat.add_mul, show m+1-k+1+(k+1) = m+3 by omega]
theorem coeff_closed (n k : Nat) (hn : 3 ≤ n) (hk : k < n) :
    coeff n k = n * binom (n-k) k / (n-k) := by
  rw [← coeff_mul n k hn hk, Nat.mul_div_cancel_left _ (by omega)]
theorem coeff_large (n k : Nat) (hn : 3 ≤ n) (hk : n < 2*k) : coeff n k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
  cases k with
  | zero => omega
  | succ k =>
    rw [coeff_binom, binom_large _ (k+1) (by omega), binom_large _ k (by omega)]
theorem path_empty (k : Nat) : path 0 (k+1) = 0 := by
  simp [path, count, words]
theorem coeff_one (k : Nat) : coeff 1 (k+1) = 0 := by
  simp [coeff, words, cyclic, valid]
theorem coeff_two (k : Nat) : coeff 2 (k+1) = 2 * path 0 k := by
  rw [coeff_step, count_forced, count_step]
  change path 0 (k+1) + _ + _ = _
  rw [path_empty, Nat.zero_add, Nat.two_mul]
  simp [path, count, words, valid]
theorem coeff_rec (n k : Nat) :
    coeff (n+3) (k+1) = coeff (n+2) (k+1) + coeff (n+1) k := by
  rw [coeff_paths, path_rec]
  match n, k with
  | 0, k =>
    rw [coeff_two]
    cases k with
    | zero => rfl
    | succ k =>
      rw [coeff_one, path_empty]
      have h : path 1 (k+2) = 0 := by simp [path, count, words, valid]
      rw [h]
  | n+1, 0 => rw [coeff_paths, coeff_zero, path_zero, path_zero]
  | 1, k+1 =>
    rw [coeff_paths, coeff_two, path_empty]
    have h : path 1 (k+1) = path 0 k := by
      unfold path
      rw [count_step]
      change path 0 (k+1) + _ = _
      rw [path_empty, Nat.zero_add]
      simp [count, words, valid]
    rw [h]
    simp only [Nat.reduceAdd]
    omega
  | n+2, k+1 =>
    rw [coeff_paths, coeff_paths, path_rec n k]
    rw [show n+2+1 = n+1+2 by omega]
    omega
def entry (p : List Nat) (i : Nat) := p[i]?.getD 0
theorem plus_entry (p q : List Nat) (i : Nat) :
    entry (Example.plus p q) i = entry p i + entry q i := by
  induction p generalizing q i with
  | nil => simp [Example.plus, entry]
  | cons x p ih =>
    cases q with
    | nil => simp [Example.plus, entry]
    | cons y q => cases i with
      | zero => rfl
      | succ i => exact ih q i
theorem ring_zero (n : Nat) : entry (Example.ring (n+1)) 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Example.ring, plus_entry, ih]
    rfl
theorem ring_entry (n k : Nat) : entry (Example.ring (n+1)) k = coeff (n+1) k := by
  match n, k with
  | n, 0 => rw [ring_zero, coeff_zero]
  | 0, k+1 => rw [coeff_one]; rfl
  | 1, 1 => rfl
  | 1, k+2 => rw [coeff_two, path_empty]; rfl
  | n+2, k+1 =>
    rw [Example.ring, plus_entry, coeff_rec, ring_entry (n+1)]
    exact congrArg (_ + ·) (ring_entry n k)
theorem ring_card (n k : Nat) (hn : 0 < n) :
    (Example.ring n)[k]?.getD 0 = (matchings n k).length := by
  cases n with
  | zero => omega
  | succ n => exact (ring_entry n k).trans (coeff_card _ _)
end Coupon.CycleCount
namespace Coupon.Words
def words (A : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | d+1 => A.flatMap (fun x => (words A d).map (x :: ·))
def seen (w : List Nat) : Nat → Prop := fun x => x ∈ w
theorem mem_words (A w : List Nat) (d : Nat) :
    w ∈ words A d ↔ w.length = d ∧ w ⊆ A := by
  induction d generalizing w with
  | zero => cases w <;> simp [words]
  | succ d ih =>
    cases w with
    | nil => simp [words, List.mem_flatMap]
    | cons x w =>
      simp [words, List.mem_flatMap, ih, List.cons_subset]
      grind
theorem length_words (A : List Nat) (d : Nat) :
    (words A d).length = A.length ^ d := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    rw [words, List.length_flatMap]
    simp only [List.length_map, ih]
    rw [show (fun _ : Nat => A.length ^ d) = Function.const Nat (A.length ^ d) by rfl,
      List.map_const, List.sum_replicate_nat, Nat.pow_succ, Nat.mul_comm]
theorem nodup_prefix (x : Nat) {W : List (List Nat)} (h : W.Nodup) :
    (W.map (x :: ·)).Nodup := by
  simpa [List.Nodup, List.pairwise_map, Ne] using h
theorem nodup_blocks {A : List Nat} {W : List (List Nat)} (ha : A.Nodup) (hw : W.Nodup) :
    (A.flatMap (fun x => W.map (x :: ·))).Nodup := by
  induction A with
  | nil => simp
  | cons x A ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp ha
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_prefix x hw, ih hn, ?_⟩
    intro u hu v hv h
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨y, hy, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv
    exact hx ((List.cons.inj h).1.symm ▸ hy)
theorem nodup_words {A : List Nat} (ha : A.Nodup) (d : Nat) : (words A d).Nodup := by
  induction d with
  | zero => simp [words]
  | succ d ih => exact nodup_blocks ha ih
def total {α : Type} (L : List α) (f : α → Int) : Int := (L.map f).sum
theorem total_congr {α : Type} (L : List α) {f g : α → Int}
    (h : ∀ x ∈ L, f x = g x) : total L f = total L g :=
  congrArg List.sum (List.map_congr_left h)
theorem total_zero {α : Type} (L : List α) : total L (fun _ => 0) = 0 := by
  induction L <;> simp_all [total]
theorem total_add {α : Type} (L : List α) (f g : α → Int) :
    total L (fun x => f x + g x) = total L f + total L g := by
  induction L with
  | nil => simp [total]
  | cons x L ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [ih]
    omega
theorem total_mul {α : Type} (L : List α) (c : Int) (f : α → Int) :
    total L (fun x => c * f x) = c * total L f := by
  induction L with
  | nil => simp [total]
  | cons x L ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [ih, Int.mul_add]
theorem total_swap {α β : Type} (L : List α) (R : List β) (f : α → β → Int) :
    total L (fun x => total R (f x)) = total R (fun y => total L (fun x => f x y)) := by
  induction L with
  | nil => simp [total_zero, show ∀ g : α → Int, total [] g = 0 by intro g; rfl]
  | cons x L ih =>
    have eq : ∀ g : α → Int, total (x :: L) g = g x + total L g :=
      fun g => by simp [total]
    simp only [eq]
    rw [total_add, ih]
theorem total_blocks (A : List Nat) (W : List (List Nat)) (f : List Nat → Int) :
    total (A.flatMap (fun x => W.map (x :: ·))) f =
      total A (fun x => total W (fun w => f (x :: w))) := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    simp only [total, List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, List.map_cons, List.sum_cons] at *
    rw [ih]
noncomputable def flag (P : Prop) : Int := by
  classical
  exact if P then 1 else 0
theorem flag_true {P : Prop} (h : P) : flag P = 1 := by simp [flag, h]
theorem flag_false {P : Prop} (h : ¬P) : flag P = 0 := by simp [flag, h]
noncomputable def count {α : Type} (L : List α) (p : α → Prop) : Nat := by
  classical
  exact (L.filter (fun x => decide (p x))).length
theorem count_eq {α : Type} (L : List α) (p : α → Prop) :
    (count L p : Int) = total L (fun x => flag (p x)) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases h : p x <;>
      simp [count, flag, total, h] at *
    all_goals omega
theorem total_letters {A S : List Nat} (ha : A.Nodup) (hs : S.Nodup) (sub : S ⊆ A)
    (c : Int) : total A (fun x => if x ∈ S then c else 0) = (S.length : Int) * c := by
  let T := A.filter (fun x => decide (x ∈ S))
  have ht : T.Nodup := ha.sublist List.filter_sublist
  have hperm : T.Perm S := (List.perm_ext_iff_of_nodup ht hs).mpr (by
    intro x
    simp [T]
    exact fun hx => sub hx)
  have hlen : count A (fun x => x ∈ S) = S.length := by
    classical
    have eq : count A (fun x => x ∈ S) = T.length := by
      unfold count T
      congr 1
      apply List.filter_congr
      intro x _
      simp
    exact eq.trans hperm.length_eq
  rw [← hlen, count_eq, Int.mul_comm, ← total_mul]
  apply total_congr
  intro x _
  by_cases h : x ∈ S <;> simp [flag, h]
theorem flag_prefix {S : List Nat} (hs : S.Nodup) (w : List Nat) (x : Nat) :
    flag (seen (x :: w) = seen S) =
      if x ∈ S then flag (seen w = seen S) + flag (seen w = seen (S.erase x))
      else 0 := by
  have test (a b : List Nat) : seen a = seen b ↔ ∀ y, y ∈ a ↔ y ∈ b := by
    constructor
    · intro e y
      exact Iff.of_eq (congrFun e y)
    · intro e
      exact funext fun y => propext (e y)
  have key : seen (x :: w) = seen S ↔
      x ∈ S ∧ (seen w = seen S ∨ seen w = seen (S.erase x)) := by
    simp only [test, List.mem_cons, hs.mem_erase_iff]
    by_cases hx : x ∈ w <;> grind
  have disj : seen w = seen S → seen w = seen (S.erase x) → x ∉ S := by
    intro a b h
    exact hs.not_mem_erase (((test _ _).mp (a.symm.trans b) x).mp h)
  by_cases h : x ∈ S
  · by_cases a : seen w = seen S
    · simp [key, h, a, flag_false (show seen S ≠ seen (S.erase x) from
        fun b => disj a (a.trans b) h), flag_true]
    · simp [key, h, a, flag_false]
  · simp [key, h, flag_false]
theorem total_prefix {S : List Nat} (hs : S.Nodup) (W : List (List Nat)) (x : Nat) :
    total W (fun w => flag (seen (x :: w) = seen S)) =
      if x ∈ S then total W (fun w => flag (seen w = seen S)) +
        total W (fun w => flag (seen w = seen (S.erase x))) else 0 := by
  by_cases h : x ∈ S
  · rw [ite_eq_left h, ← total_add]
    exact total_congr W fun w _ => by rw [flag_prefix hs, ite_eq_left h]
  · rw [ite_eq_right h, ← total_zero W]
    exact total_congr W fun w _ => by rw [flag_prefix hs, ite_eq_right h]
theorem total_onto {A S : List Nat} (ha : A.Nodup) (hs : S.Nodup) (sub : S ⊆ A)
    (d : Nat) : total (words A d) (fun w => flag (seen w = seen S)) = onto d S.length := by
  induction d generalizing S with
  | zero =>
    cases S with
    | nil => simp [words, total, flag, onto]
    | cons x S =>
      have h : seen [] ≠ seen (x :: S) := by
        intro e
        have t := congrFun e x
        simp [seen] at t
      simp [words, total, flag_false h, onto]
  | succ d ih =>
    rw [words, total_blocks, onto, advance, ← total_letters ha hs sub]
    apply total_congr
    intro x _
    rw [total_prefix hs]
    by_cases h : x ∈ S
    · rw [ite_eq_left h, ite_eq_left h, ih hs sub, ih (hs.erase x) (List.erase_subset.trans sub),
        List.length_erase_of_mem h]
    · rw [ite_eq_right h, ite_eq_right h]
theorem exact_support {A S : List Nat} (ha : A.Nodup) (hs : S.Nodup) (sub : S ⊆ A)
    (d : Nat) :
    (count (words A d) (fun w => seen w = seen S) : Int) = onto d S.length := by
  rw [count_eq, total_onto ha hs sub]
def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: A => subsets A ++ (subsets A).map (x :: ·)
theorem mem_subsets (A S : List Nat) : S ∈ subsets A ↔ S.Sublist A := by
  induction A generalizing S with
  | nil => simp [subsets]
  | cons x A ih =>
    simp only [subsets, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
    grind
theorem nodup_subsets {A : List Nat} (ha : A.Nodup) : (subsets A).Nodup := by
  induction A with
  | nil => simp [subsets]
  | cons x A ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp ha
    rw [subsets, List.nodup_append]
    refine ⟨ih hn, nodup_prefix x (ih hn), ?_⟩
    intro u hu v hv h
    obtain ⟨S, _, rfl⟩ := List.mem_map.mp hv
    subst u
    exact hx (((mem_subsets A _).mp hu).subset List.mem_cons_self)
def picked (A w : List Nat) := A.filter (fun x => decide (x ∈ w))
theorem picked_mem (A w : List Nat) : picked A w ∈ subsets A :=
  (mem_subsets A _).mpr List.filter_sublist
theorem seen_picked {A w : List Nat} (sub : w ⊆ A) : seen (picked A w) = seen w := by
  funext x
  apply propext
  simp [seen, picked]
  exact fun h => sub h
theorem picked_sublist {A S : List Nat} (ha : A.Nodup) (hs : S.Sublist A) :
    picked A S = S := by
  induction A generalizing S with
  | nil =>
    obtain rfl := List.sublist_nil.mp hs
    rfl
  | cons x A ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp ha
    rcases List.sublist_cons_iff.mp hs with h | ⟨T, rfl, h⟩
    · have e : x ∉ S := fun hm => hx (h.subset hm)
      simpa [picked, e] using ih hn h
    · have e : picked A (x :: T) = picked A T := by
        apply List.filter_congr
        intro y hy
        have ne : y ≠ x := by intro eq; exact hx (eq ▸ hy)
        simp [ne]
      change ((x :: A).filter (fun y => decide (y ∈ x :: T))) = _
      rw [List.filter_cons, ite_eq_left (by simp)]
      exact congrArg (x :: ·) (e.trans (ih hn h))
theorem support_unique {A S w : List Nat} (ha : A.Nodup) (hs : S ∈ subsets A)
    (hw : w ⊆ A) : seen w = seen S ↔ picked A w = S := by
  constructor
  · intro e
    have he : picked A w = picked A S := by
      apply List.filter_congr
      intro x _
      have h : x ∈ w ↔ x ∈ S := Iff.of_eq (congrFun e x)
      simp [h]
    exact he.trans (picked_sublist ha ((mem_subsets A S).mp hs))
  · intro h
    rw [← h, seen_picked hw]
theorem total_at {α : Type} {L : List α} (hn : L.Nodup) (a : α) (ha : a ∈ L) (f : α → Int) :
    total L (fun x => flag (a = x) * f x) = f a := by
  induction L with
  | nil => contradiction
  | cons x L ih =>
    obtain ⟨hx, hL⟩ := List.nodup_cons.mp hn
    have eq : ∀ g : α → Int, total (x :: L) g = g x + total L g :=
      fun g => by simp [total]
    rw [eq]
    rcases List.mem_cons.mp ha with rfl | hm
    · have z : total L (fun y => flag (a = y) * f y) = 0 := by
        rw [← total_zero L]
        apply total_congr
        intro y hy
        have ne : a ≠ y := fun e => hx (e ▸ hy)
        simp [flag_false ne]
      rw [z, flag_true rfl, Int.one_mul, Int.add_zero]
    · have ne : a ≠ x := fun e => hx (e ▸ hm)
      rw [ih hL hm, flag_false ne, Int.zero_mul, Int.zero_add]
theorem by_support {A : List Nat} (ha : A.Nodup) (d : Nat) (f : (Nat → Prop) → Int) :
    total (words A d) (fun w => f (seen w)) =
      total (subsets A) (fun S => onto d S.length * f (seen S)) := by
  let term := fun w S => flag (seen w = seen S) * f (seen S)
  calc
    _ = total (words A d) (fun w => total (subsets A) (term w)) := by
      apply total_congr
      intro w hw
      have sub := ((mem_words A w d).mp hw).2
      have e := total_at (nodup_subsets ha) (picked A w) (picked_mem A w)
        (fun S => f (seen S))
      rw [seen_picked sub] at e
      rw [← e]
      apply total_congr
      intro S hs
      simp only [term, support_unique ha hs sub]
    _ = total (subsets A) (fun S => total (words A d) (fun w => term w S)) :=
      total_swap _ _ term
    _ = _ := by
      apply total_congr
      intro S hs
      have sub := (mem_subsets A S).mp hs
      rw [← total_onto ha (ha.sublist sub) sub.subset, Int.mul_comm, ← total_mul]
      apply total_congr
      intro w _
      exact Int.mul_comm _ _
noncomputable def successes (A : List Nat) (ok : (Nat → Prop) → Prop) (d : Nat) : Nat :=
  count (words A d) (fun w => ok (seen w))
noncomputable def feasible (A : List Nat) (ok : (Nat → Prop) → Prop) (k : Nat) : Nat :=
  count (subsets A) (fun S => S.length = k ∧ ok (seen S))
theorem dot_total {α : Type} (a : Nat → Int) (L : List α) (f : α → Nat → Int) (n : Nat) :
    dot a (fun k => total L (fun x => f x k)) n = total L (fun x => dot a (f x) n) := by
  induction n with
  | zero => simp [dot, total_zero]
  | succ n ih =>
    simp only [dot, total_add, total_mul, ih]
theorem dot_single (a : Nat → Int) (k n : Nat) (c : Int) :
    dot a (fun i => if i = k then c else 0) n = if k < n then a k * c else 0 := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot, ih]
    by_cases h : n = k
    · subst n
      simp
    · rw [ite_eq_right h, Int.mul_zero, Int.add_zero]
      simp only [show k < n+1 ↔ k < n by omega]
theorem dot_indicator (d k : Nat) (p : Prop) :
    dot (onto d) (fun i => flag (k = i ∧ p)) (d+1) = onto d k * flag p := by
  have e : (fun i => flag (k = i ∧ p)) = (fun i => if i = k then flag p else 0) := by
    funext i
    by_cases h : i = k
    · simp [h]
    · simp [h, Ne.symm h, flag_false]
  rw [e, dot_single]
  by_cases h : k < d+1
  · exact ite_eq_left h
  · simp [h, Coupon.support d k (by omega)]
theorem success_dot {A : List Nat} (ha : A.Nodup) (ok : (Nat → Prop) → Prop) (d : Nat) :
    (successes A ok d : Int) = dot (onto d) (fun k => (feasible A ok k : Int)) (d+1) := by
  unfold successes feasible
  rw [count_eq, by_support ha d (fun s => flag (ok s))]
  simp only [count_eq]
  rw [dot_total (onto d) (subsets A)
    (fun S k => flag (S.length = k ∧ ok (seen S))) (d+1)]
  simp only [dot_indicator]
theorem dot_sub (a b c : Nat → Int) (n : Nat) :
    dot a (fun i => b i - c i) n = dot a b n - dot a c n := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot, dot, dot, ih, Int.mul_sub]
    omega
theorem variation_words {A B : List Nat} (ha : A.Nodup) (hb : B.Nodup)
    (okA okB : (Nat → Prop) → Prop) (r : Nat) (s : Bool)
    (h : Alt (fun d => (successes A okA d : Int) - successes B okB d) r s 0) :
    Alt (fun k => (feasible A okA k : Int) - feasible B okB k) r s 0 := by
  apply variation_fibres
  simpa only [dot_sub, success_dot ha, success_dot hb] using h
def complement (A S : List Nat) := A.filter (fun x => decide (x ∉ S))
theorem mem_complement (A S : List Nat) (x : Nat) :
    x ∈ complement A S ↔ x ∈ A ∧ x ∉ S := by
  simp [complement]
theorem complement_mem (A S : List Nat) : complement A S ∈ subsets A :=
  (mem_subsets A _).mpr List.filter_sublist
theorem complement_twice {A S : List Nat} (ha : A.Nodup) (hs : S ∈ subsets A) :
    complement A (complement A S) = S := by
  have h : complement A (complement A S) = picked A S := by
    apply List.filter_congr
    intro x hx
    simp [mem_complement, hx]
  exact h.trans (picked_sublist ha ((mem_subsets A S).mp hs))
theorem length_complement {A S : List Nat} (ha : A.Nodup) (hs : S ∈ subsets A) :
    (complement A S).length + S.length = A.length := by
  have h (L : List Nat) : (complement L S).length + (picked L S).length = L.length := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      by_cases hx : x ∈ S <;>
        simp [complement, picked, hx] at * <;> omega
  simpa only [picked_sublist ha ((mem_subsets A S).mp hs)] using h A
theorem total_complements {A : List Nat} (ha : A.Nodup) (f : List Nat → Int) :
    total (subsets A) f = total (subsets A) (fun S => f (complement A S)) := by
  have hn := nodup_subsets ha
  let t := fun S M => flag (complement A M = S) * f S
  calc
    _ = total (subsets A) (fun S => total (subsets A) (t S)) := by
      apply total_congr
      intro S hs
      have eq := total_at hn (complement A S) (complement_mem A S) (fun _ => f S)
      rw [← eq]
      apply total_congr
      intro M hm
      have h : complement A M = S ↔ complement A S = M := by
        constructor <;> intro e
        · rw [← e, complement_twice ha hm]
        · rw [← e, complement_twice ha hs]
      simp only [t, h]
    _ = total (subsets A) (fun M => total (subsets A) (fun S => t S M)) :=
      total_swap _ _ t
    _ = _ := by
      apply total_congr
      intro M _
      exact total_at hn _ (complement_mem A M) f
def covered {V : Type} (a b : V → Nat) (P : Nat → Prop) : Prop :=
  ∀ v, P (a v) ∨ P (b v)
def matching {V : Type} (a b : V → Nat) (M : List Nat) : Prop :=
  ∀ v, ¬(a v ∈ M ∧ b v ∈ M)
noncomputable def matchings {V : Type} (A : List Nat) (a b : V → Nat) (j : Nat) : Nat :=
  count (subsets A) (fun M => M.length = j ∧ matching a b M)
theorem covered_complement {V : Type} {A : List Nat} {a b : V → Nat}
    (ha : ∀ v, a v ∈ A) (hb : ∀ v, b v ∈ A) (M : List Nat) :
    covered a b (seen (complement A M)) ↔ matching a b M := by
  simp only [covered, seen, mem_complement, ha, hb, true_and, matching]
  constructor
  · intro h v hn
    exact (h v).elim (fun x => x hn.1) (fun x => x hn.2)
  · intro h v
    by_cases hx : a v ∈ M
    · exact Or.inr fun hy => h v ⟨hx, hy⟩
    · exact Or.inl hx
theorem feasible_matchings {V : Type} {A : List Nat} {a b : V → Nat}
    (hn : A.Nodup) (ha : ∀ v, a v ∈ A) (hb : ∀ v, b v ∈ A) (k : Nat) :
    feasible A (covered a b) k =
      if k ≤ A.length then matchings A a b (A.length-k) else 0 := by
  apply Int.ofNat_inj.mp
  unfold feasible matchings
  rw [count_eq, total_complements hn]
  by_cases h : k ≤ A.length
  · rw [ite_eq_left h, count_eq]
    apply total_congr
    intro M hm
    have hl := length_complement hn hm
    have he : (complement A M).length = k ↔ M.length = A.length-k := by omega
    simp only [he, covered_complement ha hb]
  · rw [ite_eq_right h, Int.natCast_zero, ← total_zero (subsets A)]
    apply total_congr
    intro M hm
    have hl := length_complement hn hm
    exact flag_false (by intro ht; omega)
theorem dot_flag (a : Nat → Int) (n k : Nat) (hk : k ≤ n) (p : Prop) :
    dot a (fun i => flag (k = i ∧ p)) (n+1) = a k * flag p := by
  have e : (fun i => flag (k = i ∧ p)) = (fun i => if i = k then flag p else 0) := by
    funext i
    by_cases h : i = k
    · simp [h]
    · simp [h, Ne.symm h, flag_false]
  rw [e, dot_single, ite_eq_left (show k < n+1 by omega)]
theorem matching_formula {V : Type} {A : List Nat} {a b : V → Nat}
    (hn : A.Nodup) (ha : ∀ v, a v ∈ A) (hb : ∀ v, b v ∈ A) (d : Nat) :
    (successes A (covered a b) d : Int) =
      dot (fun j => onto d (A.length-j)) (fun j => (matchings A a b j : Int)) (A.length+1) := by
  unfold successes matchings
  rw [count_eq, by_support hn d (fun P => flag (covered a b P)), total_complements hn]
  simp only [count_eq]
  rw [dot_total (fun j => onto d (A.length-j)) (subsets A)
    (fun M j => flag (M.length = j ∧ matching a b M)) (A.length+1)]
  apply total_congr
  intro M hm
  have hl := length_complement hn hm
  have he : (complement A M).length = A.length - M.length := by omega
  rw [covered_complement ha hb, he, dot_flag _ _ _ (by omega)]
end Coupon.Words
namespace Coupon.Words
def mask (A S : List Nat) : List Bool := A.map fun x => decide (x ∈ S)
theorem mask_length (A S : List Nat) : (mask A S).length = A.length := by
  simp [mask]
theorem mask_index (A S : List Nat) (i : Nat) :
    (mask A S)[i]? = some true ↔ ∃ x, A[i]? = some x ∧ x ∈ S := by
  simp [mask, List.getElem?_map]
theorem mask_size (A S : List Nat) (ha : A.Nodup) (hs : S.Sublist A) :
    (A.map fun x => decide (x ∈ S)).count true = S.length := by
  have h (L : List Nat) :
      (L.map fun x => decide (x ∈ S)).count true = (picked L S).length := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      by_cases hx : x ∈ S <;> simp [picked, hx] at * <;> omega
  rw [h A, picked_sublist ha hs]
theorem mask_insert {A : List Nat} {x : Nat} (h : x ∉ A) (S : List Nat) :
    mask (x :: A) (x :: S) = true :: mask A S := by
  have e : mask A (x :: S) = mask A S := by
    apply List.map_congr_left
    intro y hy
    have ne : y ≠ x := by intro eq; exact h (eq ▸ hy)
    simp [ne]
  change (decide (x ∈ x :: S) :: mask A (x :: S)) = _
  simp [e]
theorem mask_skip {A : List Nat} {x : Nat} (h : x ∉ A) {S : List Nat}
    (hs : S ∈ subsets A) : mask (x :: A) S = false :: mask A S := by
  have hn : x ∉ S := fun hx => h (((mem_subsets A S).mp hs).subset hx)
  simp [mask, hn]
theorem masks_enum (A : List Nat) (ha : A.Nodup) :
    (subsets A).map (mask A) = CycleCount.words A.length := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp ha
    rw [subsets, List.map_append, List.length_cons, CycleCount.words, ← ih hn]
    congr 1
    · rw [List.map_map]
      exact List.map_congr_left fun _ hs => mask_skip hx hs
    · rw [List.map_map, List.map_map]
      exact List.map_congr_left fun S _ => mask_insert hx S
theorem count_map {α β : Type} (L : List α) (f : α → β) (p : β → Prop) :
    count L (fun x => p (f x)) = count (L.map f) p := by
  apply Int.ofNat_inj.mp
  rw [count_eq, count_eq]
  simp [total, Function.comp_def]
theorem mask_count (A : List Nat) (ha : A.Nodup) (p : List Bool → Prop) :
    count (subsets A) (fun S => p (A.map fun x => decide (x ∈ S))) =
      count (CycleCount.words A.length) p := by
  rw [← masks_enum A ha, ← count_map]
  rfl
end Coupon.Words
namespace Coupon.Unions
open CycleCount
def ok : List Nat → List Bool → Prop
  | [], w => w = []
  | n :: g, w => n ≤ w.length ∧ cyclic (w.take n) = true ∧ ok g (w.drop n)
theorem ok_length (g : List Nat) (w : List Bool) (h : ok g w) : w.length = g.sum := by
  induction g generalizing w with
  | nil => simp [ok] at h; simp [h]
  | cons n g ih =>
    obtain ⟨hle, _, htail⟩ := h
    have he := ih _ htail
    rw [List.length_drop] at he
    rw [List.sum_cons]
    omega
def block (P Q : List (List Bool)) :=
  P.flatMap (fun u => Q.map (u ++ ·))
theorem block_length (P Q : List (List Bool)) :
    (block P Q).length = P.length * Q.length := by
  unfold block
  rw [List.length_flatMap]
  simp only [List.length_map]
  rw [show (fun _ : List Bool => Q.length) = Function.const _ Q.length by rfl,
      List.map_const, List.sum_replicate_nat]
theorem block_nodup (P Q : List (List Bool)) (hp : P.Nodup) (hq : Q.Nodup)
    (n : Nat) (hn : ∀ u ∈ P, u.length = n) : (block P Q).Nodup := by
  induction P with
  | nil => simp [block]
  | cons u P ih =>
    obtain ⟨hu, hp⟩ := List.nodup_cons.mp hp
    have hu' := hn u List.mem_cons_self
    have hP : ∀ v ∈ P, v.length = n := fun v hv => hn v (List.mem_cons_of_mem _ hv)
    change ((Q.map (u ++ ·)) ++ block P Q).Nodup
    rw [List.nodup_append]
    refine ⟨?_, ih hp hP, ?_⟩
    · rw [List.Nodup, List.pairwise_map]
      exact hq.imp fun h e => h (List.append_cancel_left e)
    · intro a ha b hb he
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, hv, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
      have e := congrArg (List.take n) he
      rw [← hu', List.take_left, hu', ← hP _ hv, List.take_left] at e
      exact hu (e.symm ▸ hv)
theorem mem_block (n k : Nat) (Q : List (List Bool)) (w : List Bool) :
    w ∈ block (matchings n k) Q ↔
      n ≤ w.length ∧ cyclic (w.take n) = true ∧
      (w.take n).count true = k ∧ w.drop n ∈ Q := by
  have hm (u : List Bool) :
      u ∈ matchings n k ↔ u.length = n ∧ cyclic u = true ∧ u.count true = k := by
    simp [matchings, mem_words]
  constructor
  · intro hw
    obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    obtain ⟨rfl, hc, he⟩ := (hm u).mp hu
    simp [hc, he, hv]
  · rintro ⟨hle, hc, he, hq⟩
    apply List.mem_flatMap.mpr
    refine ⟨w.take n, (hm _).mpr ⟨List.length_take_of_le hle, hc, he⟩, ?_⟩
    exact List.mem_map.mpr ⟨w.drop n, hq, List.take_append_drop _ _⟩
def split (n : Nat) (R : Nat → List (List Bool)) (j : Nat) : Nat → List (List Bool)
  | 0 => block (matchings n 0) (R j)
  | k+1 => block (matchings n (k+1)) (R j) ++ split n R (j+1) k
theorem mem_split (n : Nat) (g : List Nat) (R : Nat → List (List Bool))
    (hr : ∀ j w, w ∈ R j ↔ ok g w ∧ w.count true = j)
    (j k : Nat) (w : List Bool) :
    w ∈ split n R j k ↔
      ok (n::g) w ∧ w.count true = j+k ∧ j ≤ (w.drop n).count true := by
  have hw : (w.take n).count true + (w.drop n).count true = w.count true := by
    rw [← List.count_append, List.take_append_drop]
  induction k generalizing j with
  | zero =>
    rw [split, mem_block, hr, ok]
    grind only
  | succ k ih =>
    rw [split, List.mem_append, mem_block, hr]
    simp only [ih (j+1), ok]
    grind only
theorem split_nodup (n : Nat) (g : List Nat) (R : Nat → List (List Bool))
    (hr : ∀ j w, w ∈ R j ↔ ok g w ∧ w.count true = j) (hd : ∀ j, (R j).Nodup)
    (j k : Nat) : (split n R j k).Nodup := by
  have hb (a b : Nat) := block_nodup _ _ (matchings_nodup n a) (hd b) n
    (fun u hu => ((mem_matchings n a u).mp hu).1)
  induction k generalizing j with
  | zero => exact hb 0 j
  | succ k ih =>
    rw [split, List.nodup_append]
    refine ⟨hb _ _, ih _, ?_⟩
    rintro x hx y hy rfl
    have h₁ := ((hr j _).mp ((mem_block _ _ _ _).mp hx).2.2.2).2
    have h₂ := ((mem_split n g R hr _ _ _).mp hy).2.2
    omega
def masks : List Nat → Nat → List (List Bool)
  | [], 0 => [[]]
  | [], _+1 => []
  | n::g, k => split n (masks g) 0 k
theorem mem_masks (g : List Nat) (k : Nat) (w : List Bool) :
    w ∈ masks g k ↔ ok g w ∧ w.count true = k := by
  induction g generalizing k w with
  | nil => cases k <;> cases w <;> simp [masks, ok]
  | cons n g ih => simp [masks, mem_split n g _ ih]
theorem masks_nodup (g : List Nat) (k : Nat) : (masks g k).Nodup := by
  induction g generalizing k with
  | nil => cases k <;> simp [masks]
  | cons n g ih => exact split_nodup n g _ (mem_masks g) ih _ _
theorem scale_entry (p : List Nat) (x k : Nat) :
    entry (p.map (· * x)) k = entry p k * x := by
  unfold entry
  rw [List.getElem?_map]
  cases p[k]? <;> simp
theorem times_zero (p q : List Nat) :
    entry (Example.times p q) 0 = entry p 0 * entry q 0 := by
  cases q with
  | nil => simp [entry, Example.times]
  | cons x q =>
    rw [Example.times, plus_entry, scale_entry]
    rfl
theorem times_step (p q : List Nat) (k : Nat) :
    entry (Example.times p q) (k+1) =
      entry p (k+1) * entry q 0 + entry (Example.times p q.tail) k := by
  cases q with
  | nil => simp [entry, Example.times]
  | cons x q =>
    rw [Example.times, plus_entry, scale_entry]
    rfl
theorem drop_zero (q : List Nat) (j : Nat) : entry (q.drop j) 0 = entry q j := by
  simp [entry]
theorem tail_drop (q : List Nat) (j : Nat) : (q.drop j).tail = q.drop (j+1) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_tail, List.getElem?_drop, List.getElem?_drop,
      show j+(i+1) = j+1+i by omega]
theorem split_length (n : Nat) (hn : 0 < n)
    (R : Nat → List (List Bool)) (q : List Nat)
    (h : ∀ j, entry q j = (R j).length) (j k : Nat) :
    entry (Example.times (Example.ring n) (q.drop j)) k = (split n R j k).length := by
  have he (i : Nat) : entry (Example.ring n) i = (matchings n i).length := ring_card n i hn
  induction k generalizing j with
  | zero => rw [times_zero, drop_zero, h, he, split, block_length]
  | succ k ih =>
    rw [times_step, tail_drop, drop_zero, he, h, ih, split, List.length_append, block_length]
theorem matching_card (g : List Nat) (hg : ∀ n ∈ g, 0 < n) (k : Nat) :
    entry (Example.matching g) k = (masks g k).length := by
  induction g generalizing k with
  | nil => cases k <;> rfl
  | cons n g ih =>
    have hg' : ∀ m ∈ g, 0 < m := fun m hm => hg m (List.mem_cons_of_mem _ hm)
    exact split_length n (hg n List.mem_cons_self) _ _ (ih hg') 0 k
theorem plus_length (p q : List Nat) :
    (Example.plus p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [Example.plus]
  | cons x p ih =>
    cases q with
    | nil => simp [Example.plus]
    | cons y q =>
      rw [Example.plus, List.length_cons, ih, List.length_cons, List.length_cons]
      omega
theorem times_length (p q : List Nat) (hp : 0 < p.length) (hq : 0 < q.length) :
    (Example.times p q).length + 1 = p.length + q.length := by
  induction q with
  | nil => simp at hq
  | cons y q ih =>
    rw [Example.times, plus_length, List.length_map, List.length_cons, List.length_cons]
    cases q with
    | nil => simp [Example.times]; omega
    | cons z q => have h := ih (by simp); omega
theorem ring_length (n : Nat) : (Example.ring n).length = n/2 + 1 := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    rw [Example.ring, plus_length, List.length_cons, ring_length (n+1), ring_length n]
    omega
theorem matching_length (g : List Nat) (hg : ∀ n ∈ g, n % 2 = 0) :
    (Example.matching g).length = g.sum/2 + 1 := by
  induction g with
  | nil => rfl
  | cons n g ih =>
    have he := hg n List.mem_cons_self
    have h := ih fun m hm => hg m (List.mem_cons_of_mem _ hm)
    have hm := ring_length n
    have ht := times_length (Example.ring n) (Example.matching g) (by omega) (by omega)
    rw [Example.matching, List.sum_cons]
    omega
def admissible (g : List Nat) : Prop := ∀ n ∈ g, n % 2 = 0 ∧ 4 ≤ n
theorem positive (g : List Nat) (hg : admissible g) : ∀ n ∈ g, 0 < n := by
  intro n hn
  have h := (hg n hn).2
  omega
theorem even_sum (g : List Nat) (hg : admissible g) : g.sum % 2 = 0 := by
  induction g with
  | nil => rfl
  | cons n g ih =>
    have he := (hg n List.mem_cons_self).1
    have ht := ih fun m hm => hg m (List.mem_cons_of_mem _ hm)
    rw [List.sum_cons]
    omega
theorem half_length (g : List Nat) (hg : admissible g) :
    (Example.matching g).length = g.sum/2 + 1 :=
  matching_length g (fun n hn => (hg n hn).1)
theorem matching_cutoff (g : List Nat) (hg : admissible g)
    (k : Nat) (hk : g.sum/2 < k) : entry (Example.matching g) k = 0 := by
  have h := half_length g hg
  unfold entry
  rw [List.getElem?_eq_none (by omega)]
  rfl
theorem masks_cutoff (g : List Nat) (hg : admissible g)
    (k : Nat) (hk : g.sum/2 < k) : masks g k = [] := by
  have h := matching_cutoff g hg k hk
  rw [matching_card g (positive _ hg)] at h
  exact List.length_eq_zero_iff.mp h
def supports (g : List Nat) : List Nat :=
  List.replicate (g.sum/2) 0 ++ (Example.matching g).reverse
theorem supports_length (g : List Nat) (hg : admissible g) :
    (supports g).length = g.sum + 1 := by
  have he := even_sum g hg
  rw [supports, List.length_append, List.length_replicate, List.length_reverse, half_length g hg]
  omega
theorem supports_entry (g : List Nat) (hg : admissible g) (j : Nat) :
    entry (supports g) j =
      if j ≤ g.sum then entry (Example.matching g) (g.sum-j) else 0 := by
  have he := even_sum g hg
  have hm := half_length g hg
  by_cases hu : j ≤ g.sum
  · rw [ite_eq_left hu]
    by_cases hl : j < g.sum/2
    · rw [matching_cutoff _ hg _ (by omega), entry, supports,
          List.getElem?_append_left (by simp [hl]), List.getElem?_replicate, ite_eq_left hl]
      rfl
    · rw [entry, supports, List.getElem?_append_right (by simp; omega), List.length_replicate,
          List.getElem?_reverse' (j := g.sum-j) (by omega)]
      rfl
  · have hs := supports_length g hg
    rw [ite_eq_right hu, entry, List.getElem?_eq_none (by omega)]
    rfl
theorem supports_card (g : List Nat) (hg : admissible g) (j : Nat) :
    (supports g)[j]?.getD 0 =
      if j ≤ g.sum then (masks g (g.sum-j)).length else 0 := by
  rw [← matching_card g (positive _ hg)]
  exact supports_entry g hg j
theorem prefix_card (g : List Nat) (hg : admissible g) (d j : Nat) (hj : j < d) :
    ((supports g).take d)[j]?.getD 0 =
      if j ≤ g.sum then (masks g (g.sum-j)).length else 0 := by
  rw [List.getElem?_take, ite_eq_left hj, supports_card g hg]
def following : List Nat → Nat → Nat
  | [], i => i
  | n::g, i => if i < n then (i+1) % n else n + following g (i-n)
theorem following_lt (g : List Nat) (i : Nat) (hi : i < g.sum) : following g i < g.sum := by
  induction g generalizing i with
  | nil => simp at hi
  | cons n g ih =>
    rw [List.sum_cons] at hi ⊢
    rw [following]
    by_cases h : i < n
    · rw [ite_eq_left h]
      have hm := Nat.mod_lt (i+1) (show 0 < n by omega)
      omega
    · rw [ite_eq_right h]
      exact Nat.add_lt_add_left (ih (i-n) (by omega)) _
theorem following_tail (n : Nat) (g : List Nat) (i : Nat) :
    following (n::g) (n+i) = n + following g i := by
  rw [following, ite_eq_right (by omega), Nat.add_sub_cancel_left]
theorem first_cycle (n : Nat) (g : List Nat) (w : List Bool) (hn : n ≤ w.length) :
    cyclic (w.take n) = true ↔
      ∀ i, i < n → ¬ (w[i]? = some true ∧ w[following (n::g) i]? = some true) := by
  rw [cyclic_iff, List.length_take_of_le hn]
  have ht (i : Nat) (hi : i < n) :
      (w.take n)[i]? = w[i]? ∧
      (w.take n)[(i+1)%n]? = w[following (n::g) i]? := by
    rw [List.getElem?_take, ite_eq_left hi, List.getElem?_take,
        ite_eq_left (Nat.mod_lt (i+1) (show 0 < n by omega)), following, ite_eq_left hi]
    exact ⟨rfl, rfl⟩
  constructor
  · intro h i hi
    rw [← (ht i hi).1, ← (ht i hi).2]
    exact h i hi
  · intro h i hi
    rw [(ht i hi).1, (ht i hi).2]
    exact h i hi
theorem ok_iff (g : List Nat) (w : List Bool) (hw : w.length = g.sum) :
    ok g w ↔ ∀ i, i < g.sum → ¬ (w[i]? = some true ∧ w[following g i]? = some true) := by
  induction g generalizing w with
  | nil => simp [ok, List.length_eq_zero_iff.mp (show w.length = 0 from hw)]
  | cons n g ih =>
    rw [List.sum_cons] at hw
    have hn : n ≤ w.length := by omega
    have hd : (w.drop n).length = g.sum := by rw [List.length_drop]; omega
    rw [ok, first_cycle n g w hn, ih _ hd, List.sum_cons]
    simp only [List.getElem?_drop]
    constructor
    · rintro ⟨_, h₁, h₂⟩ i hi
      by_cases h : i < n
      · exact h₁ i h
      · obtain ⟨j, rfl⟩ : ∃ j, i = n+j := ⟨i-n, by omega⟩
        rw [following_tail]
        exact h₂ j (by omega)
    · intro h
      refine ⟨hn, fun i hi => h i (by omega), ?_⟩
      intro i hi
      rw [← following_tail]
      exact h (n+i) (by omega)
def left (g : List Nat) (v : Fin g.sum) : Nat := v.val
def right (g : List Nat) (v : Fin g.sum) : Nat := following g v.val
theorem left_mem (g : List Nat) (v : Fin g.sum) : left g v ∈ List.range g.sum :=
  List.mem_range.mpr v.isLt
theorem right_mem (g : List Nat) (v : Fin g.sum) : right g v ∈ List.range g.sum :=
  List.mem_range.mpr (following_lt g v.val v.isLt)
theorem mask_range (n : Nat) (S : List Nat) (i : Nat) (hi : i < n) :
    (Words.mask (List.range n) S)[i]? = some true ↔ i ∈ S := by
  simp [Words.mask_index, List.getElem?_range hi]
theorem mask_ok (g S : List Nat) :
    ok g (Words.mask (List.range g.sum) S) ↔ Words.matching (left g) (right g) S := by
  rw [ok_iff _ _ (by simp [Words.mask_length])]
  constructor
  · intro h v
    have hv := h v.val v.isLt
    rw [mask_range _ _ _ v.isLt, mask_range _ _ _ (following_lt g _ v.isLt)] at hv
    exact hv
  · intro h i hi
    rw [mask_range _ _ _ hi, mask_range _ _ _ (following_lt g _ hi)]
    exact h ⟨i, hi⟩
theorem masks_count (g : List Nat) (k : Nat) :
    Words.count (words g.sum) (fun w => ok g w ∧ w.count true = k) = (masks g k).length := by
  classical
  unfold Words.count
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup ((words_nodup g.sum).filter _) (masks_nodup g k)).mpr
  intro w
  simp only [List.mem_filter, mem_words, decide_eq_true_eq, mem_masks]
  exact ⟨fun h => h.2, fun h => ⟨ok_length g w h.1, h⟩⟩
theorem subset_masks (g : List Nat) (k : Nat) :
    Words.matchings (List.range g.sum) (left g) (right g) k = (masks g k).length := by
  let A := List.range g.sum
  have ha : A.Nodup := List.nodup_range
  let p := fun w : List Bool => ok g w ∧ w.count true = k
  calc
    _ = Words.count (Words.subsets A) (fun S => p (Words.mask A S)) := by
      unfold Words.matchings Words.count
      apply congrArg List.length
      apply List.filter_congr
      intro S hS
      have hs : S.Sublist A := (Words.mem_subsets A S).mp hS
      have hw : (Words.mask A S).count true = S.length := Words.mask_size A S ha hs
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, p, hw, A, mask_ok, and_comm]
    _ = Words.count (words A.length) p := Words.mask_count A ha p
    _ = _ := by rw [show A.length = g.sum from List.length_range]; exact masks_count g k
theorem matching_entry (g : List Nat) (hg : ∀ n ∈ g, 0 < n) (k : Nat) :
    (Example.matching g)[k]?.getD 0 =
      Words.matchings (List.range g.sum) (left g) (right g) k := by
  rw [subset_masks]
  exact matching_card g hg k
theorem support_feasible (g : List Nat) (hg : admissible g) (j : Nat) :
    (supports g)[j]?.getD 0 =
      Words.feasible (List.range g.sum) (Words.covered (left g) (right g)) j := by
  rw [supports_card g hg, Words.feasible_matchings List.nodup_range (left_mem g) (right_mem g),
      List.length_range, subset_masks]
theorem prefix_feasible (g : List Nat) (hg : admissible g) (d j : Nat) (hj : j < d) :
    ((supports g).take d)[j]?.getD 0 =
      Words.feasible (List.range g.sum) (Words.covered (left g) (right g)) j := by
  rw [List.getElem?_take, ite_eq_left hj, support_feasible g hg]
noncomputable def successes (g : List Nat) (d : Nat) : Nat :=
  Words.successes (List.range g.sum) (Words.covered (left g) (right g)) d
theorem successes_dot (g : List Nat) (hg : admissible g) (d : Nat) :
    (successes g d : Int) =
      dot (onto d) (fun j => ((supports g)[j]?.getD 0 : Int)) (d+1) := by
  simp only [successes, Words.success_dot List.nodup_range, support_feasible g hg]
theorem following_head (n : Nat) (g : List Nat) (i : Nat) (hi : i < n) :
    following (n::g) i = if i+1 = n then 0 else i+1 := by
  rw [following, ite_eq_left hi]
  by_cases h : i+1 = n
  · rw [ite_eq_left h, h, Nat.mod_self]
  · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]
theorem following_preimage (g : List Nat) (j : Nat) (hj : j < g.sum) :
    ∃ i, i < g.sum ∧ following g i = j ∧
      ∀ k, k < g.sum → following g k = j → k = i := by
  induction g generalizing j with
  | nil => simp at hj
  | cons n g ih =>
    rw [List.sum_cons] at hj ⊢
    by_cases h : j < n
    · let i := if j = 0 then n-1 else j-1
      have hi : i < n := by unfold i; split <;> omega
      refine ⟨i, by omega, ?_, ?_⟩
      · rw [following_head _ _ _ hi]
        unfold i
        split <;> split <;> omega
      · intro k hk he
        by_cases hl : k < n
        · rw [following_head _ _ _ hl] at he
          unfold i
          split at he <;> split <;> omega
        · rw [following, ite_eq_right hl] at he
          omega
    · obtain ⟨i, hi, he, hu⟩ := ih (j-n) (by omega)
      refine ⟨n+i, by omega, ?_, ?_⟩
      · rw [following_tail, he]
        omega
      · intro k hk hk'
        by_cases hl : k < n
        · rw [following_head _ _ _ hl] at hk'
          split at hk' <;> omega
        · rw [following, ite_eq_right hl] at hk'
          have hki := hu (k-n) (by omega) (by omega)
          omega
theorem following_distinct (g : List Nat) (hg : admissible g) (i : Nat) (hi : i < g.sum) :
    following g i ≠ i ∧ following g (following g i) ≠ i := by
  induction g generalizing i with
  | nil => simp at hi
  | cons n g ih =>
    have hn := (hg n List.mem_cons_self).2
    have ht : admissible g := fun m hm => hg m (List.mem_cons_of_mem _ hm)
    rw [List.sum_cons] at hi
    by_cases h : i < n
    · have hh : following (n::g) i < n := by
        rw [following_head _ _ _ h]
        split <;> omega
      rw [following_head _ _ _ hh, following_head _ _ _ h]
      split <;> split <;> omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = n+j := ⟨i-n, by omega⟩
      obtain ⟨h₁, h₂⟩ := ih ht j (by omega)
      rw [following_tail, following_tail]
      omega
def incident (g : List Nat) (x : Nat) (v : Fin g.sum) : Prop :=
  left g v = x ∨ right g v = x
theorem two_labels (g : List Nat) (hg : admissible g) (v : Fin g.sum) :
    left g v ≠ right g v := Ne.symm (following_distinct g hg _ v.isLt).1
theorem two_vertices (g : List Nat) (hg : admissible g) (x : Nat) (hx : x < g.sum) :
    ∃ u v : Fin g.sum, u ≠ v ∧ ∀ w, incident g x w ↔ w = u ∨ w = v := by
  obtain ⟨i, hi, he, hu⟩ := following_preimage _ _ hx
  refine ⟨⟨x, hx⟩, ⟨i, hi⟩, ?_, ?_⟩
  · intro h
    exact (following_distinct g hg i hi).1 (he.trans (congrArg Fin.val h))
  · intro w
    constructor
    · rintro (h|h)
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (hu _ w.isLt h))
    · rintro (rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr he
theorem distinct_packets (g : List Nat) (hg : admissible g) (x y : Nat)
    (hx : x < g.sum) (hy : y < g.sum) (h : ∀ v, incident g x v ↔ incident g y v) :
    x = y := by
  apply Classical.byContradiction
  intro hne
  have hxy : following g x = y :=
    ((h ⟨x, hx⟩).mp (Or.inl rfl)).resolve_left hne
  have hyx : following g y = x :=
    ((h ⟨y, hy⟩).mpr (Or.inl rfl)).resolve_left (Ne.symm hne)
  exact (following_distinct g hg x hx).2 (by rw [hxy, hyx])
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
noncomputable section
def good (g : List ℕ) : List (List ℕ) := by
  classical
  let A := List.range g.sum
  exact (Words.subsets A).filter (fun M =>
    decide (Words.covered (left g) (right g) (Words.seen (Words.complement A M))))
def wt (g : List ℕ) (y : ℝ) (w : List Bool) : ℝ := by classical exact if ok g w then y^(w.count false) else 0
end
end Coupon.WordBridgeTest
namespace Coupon.SmallProbability
open Real LogSwitch Unions
noncomputable section
def prob (g : List ℕ) (d : ℕ) : ℝ := (successes g d:ℝ) / GraphVariation.denominator g d
end
end Coupon.SmallProbability
namespace Coupon.ProbabilityBridge
open Real Unions SeriesCoefficient
noncomputable section
def probability (g : List ℕ) (d : ℕ) := (successes g d:ℝ) / GraphVariation.denominator g d
def coefficient (g : List ℕ) (d : ℕ) := iteratedDeriv d (fun t : ℝ => LogSwitch.coverProduct (exp t-1) g) 0 / (d.factorial:ℝ)
end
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
open Filter Set RolleZeros
open scoped Topology
noncomputable section
variable {I : Domains}
end
end Coupon.SharpRolle
namespace Coupon.DrawGrid
open Set RolleZeros
open scoped Classical
noncomputable section
def Crossing (s : ℕ → ℝ) (a b : ℕ) : Prop := a < b ∧ s a * s b < 0 ∧ ∀ i, a < i → i < b → s i = 0
def Reversal (s : ℕ → ℝ) (b : ℕ) : Prop := ∃ a, Crossing s a b
def InWindow (s : ℕ → ℝ) (L U b : ℕ) : Prop := ∃ a, L ≤ a ∧ Crossing s a b ∧ b ≤ U
variable {s : ℕ → ℝ} {a b c d L U r : ℕ} {J : Set ℝ} {f : ℝ → ℝ} {w : ℕ → ℝ}
def Models (s : ℕ → ℝ) (J : Set ℝ) (f : ℝ → ℝ) (w : ℕ → ℝ) (L U : ℕ) := J.OrdConnected ∧ ContinuousOn f J ∧ StrictAntiOn w (Icc L U) ∧ ∀ i ∈ Icc L U, w i ∈ J ∧ ∃ t : ℝ, 0 < t ∧ f (w i) = t * s i
def AtMost (J : Set ℝ) (f : ℝ → ℝ) (r : ℕ) := ∀ y, ¬ Roots J f (r+1) y
end
end Coupon.DrawGrid
namespace Coupon.CompactDraw
open Set DrawGrid
open scoped Classical
noncomputable section
def reversals (s : ℕ → ℝ) (n : ℕ) (a b : ℝ) := {d : ℕ | ∃ c, Crossing s c d ∧ (c:ℝ)/n ∈ Icc a b ∧ (d:ℝ)/n ∈ Icc a b}
variable {s : ℕ → ℝ} {n : ℕ} {a b : ℝ} {f : ℂ → ℂ}
def Interpolates (s : ℕ → ℝ) (n : ℕ) (a b : ℝ) (f : ℂ → ℂ) := (∀ x ∈ Icc a b, (f (x:ℂ)).im = 0) ∧ ∀ d : ℕ, (d:ℝ)/n ∈ Icc a b → ∃ t : ℝ, 0 < t ∧ (f ((d:ℂ)/n)).re = t*s d
end
end Coupon.CompactDraw
namespace Coupon.TailCounts
open Deletion TailWindow Real Filter Finset
noncomputable section
variable {α : Type} [DecidableEq α]
end
end Coupon.TailCounts
namespace Coupon.TailOnto
open Deletion TailWindow Real Filter
noncomputable section
variable {α : Type}
def codeLetter (f : α → ℕ) : Option α → ℕ
  | none => 0
  | some a => f a + 1
def singletons (A : List ℕ) := A.map fun i => [i]
def weight (d k : ℕ) : ℝ := (k.factorial : ℝ) * WordSeries.stirling d k
end
end Coupon.TailOnto
namespace Coupon.TailTrace
open TailWindow TailOnto Real Filter
noncomputable section
def tr (W : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => W j + W j
  | 1, j => W (j+1)
  | r+2, j => tr W (r+1) (j+1) + tr W r (j+1)
def prod (W : ℕ → ℝ) : List ℕ → ℕ → ℝ
  | [] => W
  | r :: g => tr (prod W g) r
def rest (g : List ℕ) (r : ℕ) := if r = 0 then g else r :: g
def K (g : List ℕ) (j r d : ℕ) := prod (weight d) (rest g r) j
end
end Coupon.TailTrace
namespace Coupon.TailKernel
open TailTrace TailWindow TailOnto Real Filter
noncomputable section
def egf (W : ℕ → ℝ) (t v : ℝ) := HasSum (fun d : ℕ => W d * t^d / d.factorial) v
def Bfun (g : List ℕ) (j r : ℕ) (t : ℝ) :=
  let y := exp t - 1
  coverProduct y g * y^j * (if r = 0 then 1 else Coupon.cycle y r)
def kernel (g : List ℕ) (j r d : ℕ) := (d.factorial : ℝ) * (iteratedDeriv d (Bfun g j r) 0 / d.factorial)
end
end Coupon.TailKernel
namespace Coupon.TiltBounds
open Real TailTrace TailKernel
noncomputable section
end
end Coupon.TiltBounds
namespace Coupon.WindowMass
open TailKernel TailTrace Real Finset
noncomputable section
def term (W : ℕ → ℝ) (t : ℝ) (d : ℕ) := W d * t^d / d.factorial
def grid (n : ℕ) := (range (8*n+1)).filter fun d => 3*n ≤ 4*d
def cut (n : ℕ) (W : ℕ → ℝ) (t : ℝ) := ∑ d ∈ grid n, term W t d
end
end Coupon.WindowMass
namespace Coupon.WindowRatios
open Real Filter WindowMass TailTrace TailKernel
noncomputable section
def loss (n : ℕ) := 2 / (2:ℝ)^(n/4)
end
end Coupon.WindowRatios
namespace Coupon.WindowPositive
open TailTrace TailOnto WindowMass TiltBounds
noncomputable section
end
end Coupon.WindowPositive
namespace Coupon.TailWords
open TailKernel WordSeries WordBridgeTest Unions Real
noncomputable section
def blocks (g : List ℕ) (j r : ℕ) := List.replicate j 1 ++ TailTrace.rest g r
def clauses (g : List ℕ) := (List.finRange g.sum).map fun v => [left g v, right g v]
def hits (g : List ℕ) (P : ℕ → Prop) := Words.covered (left g) (right g) P
open TailOnto
def renumber := codeLetter (codeLetter (id : ℕ → ℕ))
end
end Coupon.TailWords
namespace Coupon.ShortSignal
open Real Filter WindowMass WindowRatios TailTrace TailKernel ProbabilityBridge Unions
noncomputable section
end
end Coupon.ShortSignal
namespace Coupon.IntegralGrowth
open Set Metric Real LogConjugate UniformSaddle SaddleArcs ContourAnalytic SaddleRelative
noncomputable section
variable {a C u c δ ε b : ℝ} {n l : ℕ} {g : List ℕ} {A : List ℝ} {x : Ici a → ℝ} {Z : ℂ → ℂ}
def amplitude (u b : ℝ) := coef u 0 * (1+b) + (b+1) * (|log u|+2*(1+b)+1) + (2+2*cap u*(1+b)+π)
end
end Coupon.IntegralGrowth
namespace Coupon.CompactPatch
open Set Metric Filter Real LogConjugate UniformSaddle SaddleArcs ContourAnalytic
open SaddleRelative TubeInterpolation ProbabilityBridge Unions
noncomputable section
def patch (a b ε : ℝ) : Set ℂ := {z | ∃ i : Ici a, centers a i ≤ b ∧ z ∈ ball (centers a i:ℂ) ε}
variable {a b C u c δ ε : ℝ} {n : ℕ}
def Fits (a b D ε : ℝ) (n : ℕ) (g : List ℕ) (f : ℂ → ℂ) : Prop := DifferentiableOn ℂ f (patch a b ε) ∧ (∀ z ∈ patch a b ε, ‖f z‖ ≤ D*n) ∧ (∀ t ∈ Icc a b, (f (t:ℂ)).im = 0) ∧ ∀ d : ℕ, (d:ℝ)/n ∈ Icc a b → 0 < probability g d ∧ (f ((d:ℂ)/n)).re = log (SeriesCoefficient.scale n d * probability g d)
end
end Coupon.CompactPatch
namespace Coupon.CompactShort
open Set Filter Real CompactDraw ProbabilityBridge Unions
noncomputable section
end
end Coupon.CompactShort
namespace Coupon.TailSign
open Finset Real Filter TailKernel TailWindow
noncomputable section
def sequence (g : List ℕ) (m k d i : ℕ) := kernel g (k+2*i) (m-2*(k+2*i)) d
end
end Coupon.TailSign
namespace Coupon.TailSubsets
open Finset Filter
noncomputable section
def choices (g : List ℕ) (j : ℕ) := (pairs g).countP (fun p => decide (p.2 = j))
def diff (l r : List ℕ) (j : ℕ) := (choices l j:ℝ) - choices r j
end
end Coupon.TailSubsets
namespace Coupon.TailPair
open Finset TailSubsets
noncomputable section
def fold (m : ℕ) (F : ℕ → ℂ) (j : ℕ) := (if 2*j ≤ m then F j else 0) + (if 2*j < m then F (m-j) else 0)
def part (l r : List ℕ) (u v : ℂ) (i : ℕ) := (diff l r i:ℂ) * (u^(l.sum-i)*v^i)
end
end Coupon.TailPair
namespace Coupon.PairContour
open Metric Set UniformSaddle LogConjugate ContourAnalytic SaddleArcs SaddleRelative
open scoped Real
noncomputable section
variable {a b C u c δ ε : ℝ} {n l : ℕ} {g : List ℕ} {A : List ℝ} {x : Ici a → ℝ} {Z : ℂ → ℂ}
end
end Coupon.PairContour
namespace Coupon.RootTube
open Set Metric RemoteRoots Real SaddleArcs LogSwitch ContourAnalytic UniformSaddle SaddleRelative
noncomputable section
def sizeRatio (z : ℂ) := ‖ratio (Complex.exp z)‖
def Good (v : ℝ) (w : ℂ) := largeRoot w ≠ 0 ∧ ‖ratio w‖ ≤ v
end
end Coupon.RootTube
namespace Coupon.PairedExtension
open Set Filter SaddleArcs SaddleRelative RemoteRoots RootTube TailTrace
open scoped Topology
noncomputable section
def remFactor (z : ℂ) (r : ℕ) := if r=0 then (1:ℂ) else 1+(-ratio z)^r
end
end Coupon.PairedExtension
namespace Coupon.KernelPatch
open Set Metric Filter Real LogConjugate UniformSaddle SaddleArcs ContourAnalytic
open SaddleRelative TubeInterpolation TailTrace TailKernel
open scoped ComplexConjugate
noncomputable section
def fit (a b η D v : ℝ) (n k m i : ℕ) (g : List ℕ) (f : ℂ → ℂ) := DifferentiableOn ℂ f (CompactPatch.patch a b η) ∧ (∀ z ∈ CompactPatch.patch a b η, ‖f z‖ ≤ v^(2*i) * (D*n)) ∧ (∀ t ∈ Icc a b, (f (t:ℂ)).im = 0) ∧ ∀ d : ℕ, (d:ℝ)/n ∈ Icc a b → 0 < K g k (m-2*k) d ∧ (f ((d:ℂ)/n)).re = K g (k+2*i) (m-2*(k+2*i)) d / K g k (m-2*k) d
variable {a b C u c δ ε : ℝ} {n l j r k i m : ℕ} {g h : List ℕ} {A P : List ℝ} {x y : Ici a → ℝ} {Z Y : ℂ → ℂ}
def ratio (A P : List ℝ) (n : ℕ) (Z : ℂ → ℂ) (α : ℂ) := IB (B A) (B P) n (Complex.exp ∘ Z) α / IB (B A) (B A) n (Complex.exp ∘ Z) α
end
end Coupon.KernelPatch
namespace Coupon.TailDifference
open TailKernel TailSubsets TailPair Finset Unions Real Filter
noncomputable section
def good (g : List ℕ) (k : ℕ) := ∀ i ∈ g, k ≤ i ∧ i%2 = 0
def sum (g l r : List ℕ) (k d : ℕ) := ∑ i ∈ Finset.range ((l.sum-2*k)/4+1), diff l r (k+2*i) * TailSign.sequence g l.sum k d i
def value (g l r : List ℕ) (t : ℝ) :=
  let y := exp t-1
  Coupon.coverProduct y g * (Coupon.coverProduct y l - Coupon.coverProduct y r)
end
end Coupon.TailDifference
namespace Coupon.TailFinish
open TailDifference TailSubsets ProbabilityBridge Unions Filter
noncomputable section
def common (A B : List ℕ) := A.diff (A.diff B)
end
end Coupon.TailFinish
namespace Coupon.SubsetMass
open Finset Real TailSubsets
noncomputable section
def partialSum (g : List ℕ) (w : ℝ) (q : ℕ) := ∑ j ∈ range q, (choices g j:ℝ) * w^j
end
end Coupon.SubsetMass
namespace Coupon.LongBounds
open Real Filter LogSwitch ContrastField TailKernel TailTrace WindowMass
noncomputable section
end
end Coupon.LongBounds
namespace Coupon.LongCut
open Real Finset TailTrace TailKernel WindowMass WindowRatios TailSubsets
noncomputable section
end
end Coupon.LongCut
namespace Coupon.LongSignal
open Filter Real TailTrace TailKernel WindowMass Unions
noncomputable section
end
end Coupon.LongSignal
namespace Coupon.KernelSum
open Set Filter Real TailTrace TailSubsets CompactDraw Unions ProbabilityBridge
noncomputable section
variable {a b η D v : ℝ} {g l r : List ℕ} {n p k : ℕ}
def combine (l r : List ℕ) (p k : ℕ) (f : ℕ → ℂ → ℂ) (z : ℂ) := ∑ i ∈ Finset.range p, (diff l r (k+2*i):ℂ) * f i z
end
end Coupon.KernelSum
namespace Coupon.ArcGaussian
open MeasureTheory Set Real Metric UniformSaddle LogConjugate ContourAnalytic SaddleArcs
open SaddleRelative PairContour
noncomputable section
def rate (c u : ℝ) := min (c/8) (beta u/8)
variable {a b C u c δ ε : ℝ} {n l : ℕ} {g : List ℕ} {A : List ℝ} {x : Ici a → ℝ} {Z : ℂ → ℂ}
end
end Coupon.ArcGaussian
namespace Coupon.SharpIntegral
open Set Metric Real LogConjugate UniformSaddle SaddleArcs ContourAnalytic SaddleRelative
open ArcGaussian RootTube RemoteRoots
noncomputable section
variable {a b C u c δ ε : ℝ} {n l : ℕ} {g : List ℕ} {A : List ℝ} {x : Ici a → ℝ} {Z : ℂ → ℂ}
def cost (u c b : ℝ) := 1/(2*π) * 2 * √(π / rate c u * cap u * (1+b))
end
end Coupon.SharpIntegral
namespace Coupon.FarSaddle
open Set Metric Real UniformSaddle LogConjugate SaddleArcs SaddleRelative
noncomputable section
def speed (n k : ℕ) := (n:ℝ)/(n-k)
def error (u : ℝ) := ((FamilyLog.floorD u)⁻¹ * 3 * exp 1) / FamilyLog.radius u
variable {n k : ℕ} {a b C u c δ ε : ℝ} {g : List ℕ} {A : List ℝ} {x : Ici a → ℝ} {Z : ℂ → ℂ} {α : ℂ}
open RemoteRoots ContourAnalytic
def envelope (s : ℝ) := exp (10-s)
end
end Coupon.FarSaddle
namespace Coupon.MovingGaussian
open Real Set Metric UniformSaddle LogConjugate ContourAnalytic SaddleArcs SaddleRelative
open PairContour FarSaddle ArcGaussian
noncomputable section
variable {a C u c δ ε : ℝ} {n l j : ℕ} {g h : List ℕ} {A P : List ℝ} {x y : Ici a → ℝ} {Z Y : ℂ → ℂ} {α : ℂ}
def Outside (a C u c δ η : ℝ) := ∀ {n l j : ℕ} {g h : List ℕ} {A P : List ℝ} {x y : Ici a → ℝ} {Z Y : ℂ → ℂ}, Model a u c δ n l g A x Z → Model a u c δ n j h P y Y → ∀ i : Ici a, centers a i ≤ C * log n → ∀ α ∈ ball (centers a i : ℂ) η, ∀ θ : ℝ, δ / size a i / 4 ≤ |θ| → |θ| ≤ π → ‖integrand (B A) (B P) (Complex.exp ∘ Z) n α θ‖ ≤ ‖B P (‖Complex.exp (Z α)‖:ℂ)‖ / ‖B A (‖Complex.exp (Z α)‖:ℂ)‖ * exp (-(rate c u*(n*size a i))*θ^2)
end
end Coupon.MovingGaussian
namespace Coupon.RootPower
open Real RemoteRoots RootTube FarSaddle PairedExtension
noncomputable section
open Set SaddleArcs SaddleRelative TailTrace
end
end Coupon.RootPower
namespace Coupon.FirstMoment
open Real Set Metric UniformSaddle LogConjugate ContourAnalytic SaddleArcs SaddleRelative
open PairContour FarSaddle ArcGaussian
noncomputable section
variable {a C u c δ ε : ℝ} {n l j : ℕ} {g h : List ℕ} {A P : List ℝ} {x y : Ici a → ℝ} {Z Y : ℂ → ℂ} {α : ℂ}
end
end Coupon.FirstMoment
namespace Coupon.RatioApprox
open Real Set Metric UniformSaddle LogConjugate ContourAnalytic SaddleArcs SaddleRelative
open PairContour FarSaddle ArcGaussian
noncomputable section
variable {a C u c δ ε : ℝ} {n l j : ℕ} {g h : List ℕ} {A P : List ℝ} {x y : Ici a → ℝ} {Z Y : ℂ → ℂ} {α : ℂ}
open MovingGaussian
end
end Coupon.RatioApprox
namespace Coupon.MovingFit
open Real Set Metric Filter UniformSaddle LogConjugate ContourAnalytic SaddleArcs SaddleRelative
open PairContour FarSaddle ArcGaussian MovingGaussian TubeInterpolation TailTrace TailKernel
open scoped Topology
noncomputable section
def interval (a : ℝ) (r n : ℕ) := Icc ((a+log n/r)/2) (log n)
def floor (a : ℝ) (r n : ℕ) := (a+log n/r)/2 - 1
def offset (u s : ℝ) := 4*error u * exp (2*error u - s/2)
def total (a u c : ℝ) (r n : ℕ) := envelope (floor a r n) + offset u (floor a r n) + √((1+1*log n)/(rate c u/2*n))
def weight (n k : ℕ) (z : ℂ) := Complex.exp (-((speed n k:ℂ)*z))
def bound (n k : ℕ) (z : ℂ) := envelope (speed n k * z.re)
variable {a u c δ ε η : ℝ} {r n k m i : ℕ} {g : List ℕ} {z : ℂ}
def Fit (a η D : ℝ) (E : ℕ → ℕ → ℝ) (r n k m i : ℕ) (g : List ℕ) (f : ℂ → ℂ) := (∀ y ∈ interval a r n, DifferentiableOn ℂ f (ball (y:ℂ) η) ∧ (f (y:ℂ)).im = 0 ∧ ∀ z ∈ ball (y:ℂ) η, (i=0 → f z = 1) ∧ ‖f z‖ ≤ D * bound n k z^(2*i) ∧ ‖f z / weight n k z^(2*i) - 1‖ ≤ E i n) ∧ ∀ d : ℕ, (d:ℝ)/n ∈ interval a r n → 0 < K g k (m-2*k) d ∧ (f ((d:ℂ)/n)).re = K g (k+2*i) (m-2*(k+2*i)) d / K g k (m-2*k) d
end
end Coupon.MovingFit
namespace Coupon.SplitKernel
open Real Set Metric Filter MovingFit TailTrace TailKernel Unions
open scoped Topology
noncomputable section
variable {g : List ℕ} {n j l m k r d : ℕ} {a η D : ℝ} {E : ℕ → ℕ → ℝ} {f : ℂ → ℂ}
def copies (j l : ℕ) : ℕ := if j=l then 2 else 1
def score (g : List ℕ) (d : ℕ) := log (successes g d)
def atom (c : ℕ) (f : ℂ → ℂ) (z : ℂ) := f z * LogContrast.quotient (c * f z)
end
end Coupon.SplitKernel
namespace Coupon.SplitAtom
open Real Metric Filter Set SplitKernel MovingFit LogContrast
open scoped Topology
noncomputable section
variable {a η D : ℝ} {E : ℕ → ℕ → ℝ} {r n j l : ℕ} {g : List ℕ} {z : ℂ} {f : ℂ → ℂ}
def major (a : ℝ) (r n : ℕ) := FarSaddle.envelope (MovingFit.floor a r n)
def Controlled (a η D : ℝ) (E : ℕ → ℕ → ℝ) (r n j : ℕ) (f : ℂ → ℂ) := ∀ y ∈ interval a r n, DifferentiableOn ℂ f (ball (y:ℂ) η) ∧ ∀ z ∈ ball (y:ℂ) η, ‖f z‖ ≤ D * FarSaddle.envelope z.re ^ j ∧ ‖f z / Complex.exp (-z)^j - 1‖ ≤ E j n
def Supply (a η D : ℝ) (E : ℕ → ℕ → ℝ) (r n : ℕ) := ∀ (g : List ℕ) (j l : ℕ), Unions.admissible g → 4 ≤ j → j%2=0 → j ≤ l → l%2=0 → n = j+l+g.sum → ∃ F, Controlled a η D E r n j F ∧ ∀ d : ℕ, (d:ℝ)/n ∈ interval a r n → 0 < (Unions.successes (j::l::g) d:ℝ) ∧ 0 < (Unions.successes ((j+l)::g) d:ℝ) ∧ (copies j l:ℝ) * (F (((d:ℝ)/n:ℝ):ℂ)).re = score (j::l::g) d - score ((j+l)::g) d
end
end Coupon.SplitAtom
namespace Coupon.LateMass
open Finset Real TailSubsets
noncomputable section
open Filter
open scoped Topology
end
end Coupon.LateMass
namespace Coupon.LateOmit
open Finset Late TailSubsets LateMass
noncomputable section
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
end
end Coupon.LateOmit
namespace Coupon.SplitForm
open Real Set Metric Filter MovingFit SplitAtom SplitKernel FarSaddle
noncomputable section
def w (z : ℂ) := Complex.exp (-z)
def mesh (k i : ℕ) := k+2*i
def eval (k r : ℕ) (l : List ℕ) (F : ℕ → ℂ → ℂ) (z : ℂ) := ∑ i ∈ Finset.range (r+1), w z ^ mesh k i * ((l.count (mesh k i):ℂ) + F i z)
def Form (a η D : ℝ) (E : ℕ → ℕ → ℝ) (r n k : ℕ) (l : List ℕ) (b : ℕ) (s : ℕ → ℝ) := ∃ (F : ℕ → ℂ → ℂ) (T : ℂ → ℂ), (∀ y ∈ interval a r n, (∀ i, DifferentiableOn ℂ (F i) (ball (y:ℂ) η) ∧ ∀ z ∈ ball (y:ℂ) η, ‖F i z‖ ≤ (l.count (mesh k i):ℝ) * |E (mesh k i) n|) ∧ DifferentiableOn ℂ T (ball (y:ℂ) η) ∧ ∀ z ∈ ball (y:ℂ) η, ‖T z‖ ≤ l.length*D*envelope z.re^(k+2*r+2) + b*envelope z.re^(k+2)) ∧ ∀ d : ℕ, (d:ℝ)/n ∈ interval a r n → (eval k r l F (((d:ℝ)/n:ℝ):ℂ) + T (((d:ℝ)/n:ℝ):ℂ)).re = s d
variable {a η D : ℝ} {E : ℕ → ℕ → ℝ} {r n k i j b c : ℕ} {l q : List ℕ} {s t : ℕ → ℝ} {f : ℂ → ℂ}
end
end Coupon.SplitForm
namespace Coupon.SplitChain
open Set Metric Real MovingFit SplitKernel SplitAtom SplitForm Unions TailTrace
noncomputable section
variable {a η D : ℝ} {E : ℕ → ℕ → ℝ} {r n k i j d : ℕ} {l q g : List ℕ}
end
end Coupon.SplitChain
namespace Coupon.SplitScale
open Real Set Metric Filter MovingFit SplitKernel SplitForm SplitAtom FarSaddle
open scoped Topology
noncomputable section
variable {a η D y : ℝ} {r n k i : ℕ} {z : ℂ}
def limit (r : ℕ) := 4*r+4
def remainder (a D : ℝ) (r n : ℕ) := exp 10 ^ limit r * (D * exp ((2*r+2:ℝ)*(11-a/2)-log n/r) + major a r n ^ 2)
def drift (r n : ℕ) := 2*(limit r:ℝ)*((n:ℝ)⁻¹ + log n/n)
def correction (n k : ℕ) (z : ℂ) := Complex.exp (((speed n k-1:ℝ):ℂ)*z)
end
end Coupon.SplitScale
namespace Coupon.SplitGlue
open Set Filter Metric Real SplitScale SplitForm MovingFit
open scoped Topology
noncomputable section
def coef (A B : List ℕ) (k i : ℕ) := (Late.delta A B (mesh k i):ℂ)
def surplus (k : ℕ) (F G : ℕ → ℂ → ℂ) (T U : ℂ → ℂ) (i : ℕ) (z : ℂ) := F i z - G i z + if i = 0 then Complex.exp z ^ k * (T z - U z) else 0
def shift (A B : List ℕ) (n k : ℕ) (F G : ℕ → ℂ → ℂ) (T U : ℂ → ℂ) (i : ℕ) (z : ℂ) := correction n k z ^ (2*i) * (1 + surplus k F G T U i z / coef A B k i) - 1
variable {r n k i : ℕ} {A B : List ℕ} {F G : ℕ → ℂ → ℂ} {T U : ℂ → ℂ} {z : ℂ} {H X : ℝ}
end
end Coupon.SplitGlue
namespace Coupon.SplitError
open Real Metric Set Filter SplitForm SplitScale MovingFit
open scoped Topology
noncomputable section
variable {a η D y : ℝ} {E : ℕ → ℕ → ℝ} {r n k i : ℕ} {A B : List ℕ} {F G : ℕ → ℂ → ℂ} {T U : ℂ → ℂ} {z : ℂ}
def size (a D : ℝ) (E : ℕ → ℕ → ℝ) (r i n : ℕ) := (∑ j ∈ Finset.range (limit r), |E (mesh j i) n|) + 2*|remainder a D r n|
end
end Coupon.SplitError
namespace Coupon.WindowGrid
open Set DrawGrid RolleZeros Filter Real
open scoped Topology Classical
noncomputable section
def center (r n d : ℕ) := 2*(d:ℝ)/n - log n / r
def start (r n : ℕ) (a : ℝ) := ⌈(a + log n / r)*n/2⌉₊
def model (r : ℕ) (ε : Frame) (n : ℕ) (A : ℕ → ℝ) (w : ℝ) := ∑ i ∈ Finset.range (r+1), A i * w^i * (1 + ε i n w)
end
end Coupon.WindowGrid
namespace Coupon.LastDraw
open DrawGrid WindowGrid Finset
open scoped Classical
noncomputable section
def Last (s : ℕ → ℝ) {r : ℕ} (x : Fin r → ℕ) : Prop := StrictMono x ∧ (∀ i, Reversal s (x i)) ∧ ∀ d, Reversal s d → (∀ i, d < x i) ∨ ∃ i, d = x i
end
end Coupon.LastDraw
namespace Coupon.GridLimits
open Set Finset Real Filter RolleZeros WindowGrid
open scoped Topology Classical
noncomputable section
variable {r : ℕ} {I : Domains} {φ : ℕ → ℕ}
end
end Coupon.GridLimits
namespace Coupon.ScaleLimits
open Real Filter WindowGrid DrawGrid GridLimits RolleZeros
open scoped Topology Classical
noncomputable section
def tau (n : ℕ) (k : ℝ) := (n:ℝ)/(n-k)
def coord (r n : ℕ) (k : ℝ) (d : ℕ) := exp (log n / r - 2*tau n k*((d:ℝ)/n))
variable {n r a b : ℕ} {k : ℝ}
end
end Coupon.ScaleLimits
namespace Coupon.BoundaryLimit
open Real Filter RolleZeros GridLimits WindowGrid ScaleLimits DrawGrid
open scoped Topology Classical
noncomputable section
variable {r : ℕ} {I : Domains} {ε : Frame} {A u : ℕ → ℕ → ℝ} {N : ℕ → ℕ} {k : ℕ → ℝ} {B : ℝ}
end
end Coupon.BoundaryLimit
namespace Coupon.Diagonal
open Real Filter RootOrder
open scoped Topology Classical
noncomputable section
variable {r : ℕ}
def Approaches (R : ℕ → (Fin r → ℝ) → Prop) (x : Fin r → ℝ) := ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, Even n → ∃ y, R n y ∧ ∀ i, |y i-x i| < δ
end
end Coupon.Diagonal
namespace Coupon.RoundCounts
open Filter Real Finset
open scoped Topology Classical
noncomputable section
def scale (n r i : ℕ) := exp ((i:ℝ)/r * log n)
def entries (p : ℕ → ℝ) (n r i : ℕ) := round (p i * scale n r i)
def normalized (p : ℕ → ℝ) (n r i : ℕ) := (entries p n r i : ℝ) / scale n r i
variable {r i : ℕ} {p : ℕ → ℝ}
def total (p : ℕ → ℝ) (n r : ℕ) := ∑ i : Fin (r+1), (entries p n r i.val).natAbs * (4+2*i.val)
end
end Coupon.RoundCounts
namespace Coupon.FactorProduct
open Polynomial Finset Filter Real
open scoped Topology Classical
noncomputable section
variable {r : ℕ}
def factor (x : ℝ) : ℝ[X] := 1-C (exp x)*X
def product (x : Fin r → ℝ) := ∏ i, factor (x i)
end
end Coupon.FactorProduct
namespace Coupon.StrictSigns
open Set Real Filter FactorProduct
open scoped Topology Classical
noncomputable section
variable {r : ℕ}
def value (x : Fin r → ℝ) (t : ℝ) := RolleZeros.poly r (product x).coeff (exp (-t))
def other (x : Fin r → ℝ) (i : Fin r) (t : ℝ) := ∏ j ∈ Finset.univ.erase i, (1-exp (x j)*exp (-t))
end
end Coupon.StrictSigns
namespace Coupon.Endpoint
open Filter Real WindowGrid ScaleLimits DrawGrid
open scoped Topology Classical
noncomputable section
variable {r : ℕ}
end
end Coupon.Endpoint
namespace Coupon.Attainment
open Filter Real WindowGrid ScaleLimits DrawGrid StrictSigns Endpoint
open scoped Topology Classical
noncomputable section
variable {r : ℕ}
end
end Coupon.Attainment
namespace Coupon.TwoRoots
open Filter Real FactorProduct RoundCounts
open scoped Topology Classical
noncomputable section
def x (i : Fin 2) := if i = 0 then -log 8 else -log 2
def p := (product x).coeff
def size (m : ℕ) := (8*m)^2
end
end Coupon.TwoRoots
namespace Coupon.Families
open Filter Real WindowGrid ScaleLimits LastDraw DrawGrid
open scoped Topology Classical
noncomputable section
abbrev Law := List ℕ → ℕ → ℝ
def diff (P : Law) (g h : List ℕ) (d : ℕ) := P g d - P h d
def fits (r n : ℕ) (x : Fin r → ℝ) (g h : List ℕ) := Late.valid n g ∧ Late.valid n h ∧ Late.delta g h 4 = 1 ∧ (∀ j < 4, g.count j = h.count j) ∧ ∀ i ≤ r, Late.delta g h (4+2*i) = RoundCounts.entries (FactorProduct.product x).coeff n r i
def attainable (P : Law) (r n : ℕ) (x : Fin r → ℝ) := ∃ g h, Late.valid n g ∧ Late.valid n h ∧ ∃ d : Fin r → ℕ, Last (diff P g h) d ∧ ∀ i, x i = center r n (d i)
def count (P : Law) (r : ℕ) := ∀ t : ℝ, ∀ᶠ n : ℕ in atTop, ∀ g h, Late.valid n g → Late.valid n h → ∃ S : Finset ℕ, S.card ≤ r ∧ ∀ d, d ∈ S ↔ t ≤ center r n d ∧ Reversal (diff P g h) d
def basis (P : Law) (r : ℕ) := ∀ (x : Fin r → ℝ) (g h : ℕ → List ℕ), (∀ᶠ n : ℕ in atTop, Even n → fits r n x (g n) (h n)) → ∃ ε : RolleZeros.Frame, (∀ t : ℝ, ∀ i ≤ r, Tendsto (fun n => ε i n (coord r n 4 (start r n t))) atTop (𝓝 0)) ∧ (∀ t : ℝ, ∀ᶠ n in atTop, Even n → ∃ v : ℝ, 0 < v ∧ model r ε n (RoundCounts.normalized (FactorProduct.product x).coeff n r) (coord r n 4 (start r n t)) = v*diff P (g n) (h n) (start r n t))
variable {r : ℕ} {P : Law}
def coordinates (P : Law) (r n : ℕ) (g h : List ℕ) (y : Fin r → ℝ) := ∃ d : Fin r → ℕ, Last (diff P g h) d ∧ ∀ i, y i = center r n (d i)
end
end Coupon.Families
namespace Coupon.PairLimit
open Real Filter Families TwoRoots WindowGrid LastDraw
open scoped Topology Classical
noncomputable section
end
end Coupon.PairLimit
namespace Coupon.Latest
open Families Filter Real WindowGrid LastDraw
open scoped Topology Classical
noncomputable section
variable {r : ℕ} {P : Law}
def witness (P : Law) (n : ℕ) (D : Fin r → ℕ) := ∃ g h, Late.valid n g ∧ Late.valid n h ∧ Last (diff P g h) D
def locations (P : Law) (hr : 0 < r) (n : ℕ) := {d | ∃ D : Fin r → ℕ, witness P n D ∧ d = D ⟨0,hr⟩}
def latest (P : Law) (hr : 0 < r) (n : ℕ) := sSup (locations P hr n)
def endpoint (r : ℕ) := -log (4+2*(r:ℝ)) / r
def tight (P : Law) (hr : 0 < r) := ∀ (a : ℝ) (N : ℕ → ℕ) (D : ℕ → Fin r → ℕ), Tendsto N atTop atTop → (∀ m, witness P (N m) (D m)) → (∀ m, a ≤ center r (N m) (D m ⟨0,hr⟩)) → ∃ (φ : ℕ → ℕ) (x : Fin r → ℝ), StrictMono φ ∧ Monotone x ∧ (∑ i, x i) ≤ -log (4+2*(r:ℝ)) ∧ ∀ i, Tendsto (fun m => center r (N (φ m)) (D (φ m) i)) atTop (𝓝 (x i))
def evens := (atTop : Filter ℕ) ⊓ 𝓟 {n | Even n}
end
end Coupon.Latest
namespace Coupon.Sequential
open Filter Real WindowGrid ScaleLimits DrawGrid RolleZeros LastDraw Families
open scoped Topology Classical
noncomputable section
def First (n k : ℕ) (g h : List ℕ) := Late.valid n g ∧ Late.valid n h ∧ 4 ≤ k ∧ 2*k ≤ n ∧ (∀ j < k, g.count j = h.count j) ∧ h.count k < g.count k
def coeff (r n k : ℕ) (g h : List ℕ) (i : ℕ) : ℝ := (Late.delta g h (k+2*i) : ℝ) / RoundCounts.scale n r i
def Band (P : Law) (r : ℕ) := ∀ (a : ℝ) (N K : ℕ → ℕ) (g h : ℕ → List ℕ), Tendsto N atTop atTop → (∀ m, First (N m) (K m) (g m) (h m)) → ∃ (I : Domains) (ε : Frame) (U : ℕ → ℕ) (B : ℝ), (∀ m, (I m).OrdConnected) ∧ (∀ m, ∀ y ∈ I m, 0 < y) ∧ (∀ m, ∀ y ∈ I m, y ≤ B) ∧ (∀ i ≤ r, Small I r (ε i)) ∧ (∀ t : ℝ, ∀ᶠ m in atTop, start r (N m) t ≤ U m) ∧ ∀ᶠ m in atTop, (U m:ℝ)/N m ≤ log (N m) ∧ (∀ d, U m ≤ d → 0 < diff P (g m) (h m) d) ∧ ∀ d ∈ Set.Icc (start r (N m) a) (U m), coord r (N m) (K m) d ∈ I m ∧ ∃ t : ℝ, 0 < t ∧ model r ε m (coeff r (N m) (K m) (g m) (h m)) (coord r (N m) (K m) d) = t*diff P (g m) (h m) d
variable {r n k : ℕ} {P : Law} {g h : List ℕ}
def Oriented (P : Law) := ∀ (n : ℕ) (g h : List ℕ), Late.valid n g → Late.valid n h → (∀ i, diff P g h i = 0) ∨ ∃ G H k, First n k G H ∧ ∀ d, Reversal (diff P g h) d ↔ Reversal (diff P G H) d
end
end Coupon.Sequential
namespace Coupon.BandLimit
open Filter Real RolleZeros Sequential Families WindowGrid ScaleLimits RoundCounts
open scoped Topology Classical
noncomputable section
variable {P : Law} {r : ℕ} {x : Fin r → ℝ} {g h : ℕ → List ℕ}
def row (P : Law) (x : Fin r → ℝ) (g h : ℕ → List ℕ) (q n : ℕ) (E : ℕ → ℝ → ℝ) := ∀ t : ℝ, -(q:ℝ) ≤ t → t ≤ q → (∀ i ≤ r, |E i (coord r n 4 (start r n t))| ≤ 1 / ((q:ℝ)+1)) ∧ (Even n → ∃ v : ℝ, 0 < v ∧ model r (fun i _ => E i) n (normalized (FactorProduct.product x).coeff n r) (coord r n 4 (start r n t)) = v*diff P (g n) (h n) (start r n t))
end
end Coupon.BandLimit
namespace Coupon.GraphBand
open Real Filter Sequential Families RolleZeros ProbabilityBridge Unions WindowGrid ScaleLimits
open scoped Topology Classical
noncomputable section
def last (n : ℕ) := ⌊(n:ℝ)*log n⌋₊
def Interpolation (r : ℕ) := ∀ (a : ℝ) (N K : ℕ → ℕ) (g h : ℕ → List ℕ), Tendsto N atTop atTop → (∀ m, First (N m) (K m) (g m) (h m)) → ∃ (I : Domains) (ε : Frame) (B : ℝ), (∀ m, (I m).OrdConnected) ∧ (∀ m, ∀ y ∈ I m, 0 < y) ∧ (∀ m, ∀ y ∈ I m, y ≤ B) ∧ (∀ i ≤ r, Small I r (ε i)) ∧ ∀ᶠ m in atTop, ∀ d ∈ Set.Icc (start r (N m) a) (last (N m)), coord r (N m) (K m) d ∈ I m ∧ ∃ t : ℝ, 0 < t ∧ model r ε m (Sequential.coeff r (N m) (K m) (g m) (h m)) (coord r (N m) (K m) d) = t*diff probability (g m) (h m) d
end
end Coupon.GraphBand
namespace Coupon.AfterCrossing
open Filter Real Set WindowGrid DrawGrid RolleZeros LastDraw Families Sequential ProbabilityBridge
open scoped Topology Classical
noncomputable section
variable {s : ℕ → ℝ} {a b d L U : ℕ} {J : Set ℝ} {f : ℝ → ℝ} {w : ℕ → ℝ}
end
end Coupon.AfterCrossing
namespace Coupon.SpecialRanks
open Filter Real Families ProbabilityBridge Latest
open scoped Topology Classical
noncomputable section
end
end Coupon.SpecialRanks
namespace Coupon.SplitBand
open Filter Real DrawGrid WindowGrid ScaleLimits RolleZeros Families Sequential ProbabilityBridge
open scoped Topology Classical
noncomputable section
def swapRow {α : Type} (p : ℕ → Prop) (u v : ℕ → α) (i : ℕ) := if p i then u i else v i
def Fits (r : ℕ) (a : ℝ) (I : Domains) (ε : Frame) (m n k : ℕ) (g h : List ℕ) := ∀ d ∈ Set.Icc (start r n a) (GraphBand.last n), coord r n k d ∈ I m ∧ ∃ t : ℝ, 0 < t ∧ model r ε m (Sequential.coeff r n k g h) (coord r n k d) = t*diff probability g h d
def Piece (r : ℕ) (a : ℝ) (N K : ℕ → ℕ) (g h : ℕ → List ℕ) (p : ℕ → Prop) := ∃ (I : Domains) (ε : Frame) (B : ℝ), (∀ m, (I m).OrdConnected) ∧ (∀ m, ∀ y ∈ I m, 0 < y) ∧ (∀ m, ∀ y ∈ I m, y ≤ B) ∧ (∀ i ≤ r, Small I r (ε i)) ∧ ∀ᶠ m in atTop, p m → Fits r a I ε m (N m) (K m) (g m) (h m)
def Branch (r : ℕ) (P : ℕ → Prop) := ∀ (a : ℝ) (N K : ℕ → ℕ) (g h : ℕ → List ℕ), Tendsto N atTop atTop → (∀ m, First (N m) (K m) (g m) (h m)) → (∀ m, P (K m)) → Piece r a N K g h (fun _ => True)
variable {r : ℕ} {a : ℝ} {N K : ℕ → ℕ} {g h : ℕ → List ℕ} {p : ℕ → Prop}
end
end Coupon.SplitBand
namespace Coupon.EulerArc
open Filter Real Metric RolleZeros
open scoped Topology Classical
noncomputable section
def arg (c t x : ℝ) := (c - log x) / t
def restrict (C T : ℕ → ℝ) (F : ℕ → ℂ → ℂ) : Field := fun n x => (F n (arg (C n) (T n) x)).re
variable {C T : ℕ → ℝ} {F : ℕ → ℂ → ℂ} {n : ℕ} {x : ℝ}
def Control (I : Domains) (C T : ℕ → ℝ) (F : ℕ → ℂ → ℂ) := ∃ (δ : ℝ) (M : ℕ → ℝ), 0 < δ ∧ Tendsto M atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ x ∈ I n, DifferentiableOn ℂ (F n) (ball (arg (C n) (T n) x : ℂ) (2*δ)) ∧ ∀ z ∈ ball (arg (C n) (T n) x : ℂ) (2*δ), ‖F n z‖ ≤ M n
end
end Coupon.EulerArc
namespace Coupon.ArcBranch
open Filter Real Set EulerArc WindowGrid ScaleLimits RolleZeros Families ProbabilityBridge Sequential
open scoped Topology Classical
noncomputable section
def band (c u a : ℝ) := Icc ((a+c)/2) u
def domain (c t u a : ℝ) := Icc (exp (c-t*u)) (exp (c-t*((a+c)/2)))
variable {c t x a u : ℝ} {n k r d : ℕ} {g h : List ℕ}
abbrev Errors := ℕ → ℕ → ℂ → ℂ
def value (F : Errors) (m r n k : ℕ) (g h : List ℕ) (α : ℝ) := ∑ i ∈ Finset.range (r+1), (Late.delta g h (k+2*i):ℝ) * exp (-(i:ℝ)*(2*tau n k)*α) * (1+(F i m α).re)
def error (N K : ℕ → ℕ) (r : ℕ) (F : Errors) : Frame := fun i => EulerArc.restrict (fun m => log (N m)/r) (fun m => 2*tau (N m) (K m)) (F i)
def Tube (r : ℕ) (a : ℝ) (N : ℕ → ℕ) (f : ℕ → ℂ → ℂ) := ∃ (δ : ℝ) (M : ℕ → ℝ), 0 < δ ∧ Tendsto M atTop (𝓝 0) ∧ ∀ᶠ m in atTop, ∀ y ∈ band (log (N m)/r) (log (N m)) a, DifferentiableOn ℂ (f m) (Metric.ball (y:ℂ) (2*δ)) ∧ ∀ z ∈ Metric.ball (y:ℂ) (2*δ), ‖f m z‖ ≤ M m
def Data (r : ℕ) (P : ℕ → Prop) := ∀ (a : ℝ) (N K : ℕ → ℕ) (G H : ℕ → List ℕ), Tendsto N atTop atTop → (∀ m, First (N m) (K m) (G m) (H m)) → (∀ m, P (K m)) → ∃ F : Errors, (∀ i ≤ r, Tube r a N (F i)) ∧ ∀ᶠ m in atTop, ∀ d ∈ Icc (start r (N m) a) (GraphBand.last (N m)), ∃ t : ℝ, 0 < t ∧ value F m r (N m) (K m) (G m) (H m) ((d:ℝ)/N m) = t*diff probability (G m) (H m) d
end
end Coupon.ArcBranch
namespace Coupon.MovingAssemble
open Set Metric Real Filter MovingFit LateOmit TailTrace TailKernel Unions
open scoped Topology
noncomputable section
variable {g l q : List ℕ} {a η D y : ℝ} {n r k i : ℕ} {E : ℕ → ℕ → ℝ} {f : ℕ → ℂ → ℂ}
def adjust (n r k : ℕ) (l q : List ℕ) (f : ℕ → ℂ → ℂ) (i : ℕ) (z : ℂ) := LateOmit.shift l q k r i (weight n k z) (fun j => f j z)
end
end Coupon.MovingAssemble
namespace Coupon.MovingData
open Real Set Filter Metric Sequential MovingFit MovingAssemble LateOmit
open Unions ProbabilityBridge TailKernel
open scoped Topology
noncomputable section
variable {r n k : ℕ} {a : ℝ}
end
end Coupon.MovingData
namespace Coupon.SplitData
open Real Set Filter Metric Sequential MovingFit SplitAtom SplitKernel SplitChain SplitScale
open Unions ProbabilityBridge TailKernel
open scoped Topology
noncomputable section
variable {r n k : ℕ} {a : ℝ}
end
end Coupon.SplitData
namespace Coupon.LateTheorem
open Filter Real Set WindowGrid DrawGrid RolleZeros LastDraw Families Sequential ProbabilityBridge Latest
open scoped Topology Classical
noncomputable section
end
end Coupon.LateTheorem
