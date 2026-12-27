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
