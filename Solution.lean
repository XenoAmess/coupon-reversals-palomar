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
theorem mix_mono (hw : w ∈ Icc (0:ℝ) 1) {a b c d : ℝ} (ha : a ≤ c) (hb : b ≤ d) :
    (1-w)*a + w*b ≤ (1-w)*c + w*d :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left hb hw.1)
theorem mix_lower (hw : w ∈ Icc (0:ℝ) 1) {a b c : ℝ} (ha : c ≤ a) (hb : c ≤ b) :
    c ≤ (1-w)*a + w*b :=
  (show c = (1-w)*c + w*c by ring).trans_le (mix_mono hw ha hb)
theorem mix_upper (hw : w ∈ Icc (0:ℝ) 1) {a b c : ℝ} (ha : a ≤ c) (hb : b ≤ c) :
    (1-w)*a + w*b ≤ c :=
  (mix_mono hw ha hb).trans_eq (by ring)
theorem mix_norm (hw : w ∈ Icc (0:ℝ) 1) {a b : ℂ} {c d : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ d) :
    ‖((1-w:ℝ):ℂ)*a + (w:ℂ)*b‖ ≤ (1-w)*c + w*d := by
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hw.1, abs_of_nonneg (sub_nonneg.mpr hw.2)]
  exact mix_mono hw ha hb
theorem hol (w : ℝ) (ha : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) (hb : ∀ j ∈ B, -1 ≤ j ∧ j ≤ 3)
    (x : ℝ) : DifferentiableOn ℂ (blend w A B) (ball (x:ℂ) (1/16)) :=
  ((LogConjugate.hol A ha x).const_mul _).add ((LogConjugate.hol B hb x).const_mul _)
theorem mix_deriv (w : ℝ) (ha : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) (hb : ∀ j ∈ B, -1 ≤ j ∧ j ≤ 3)
    (hz : ‖z-x‖ < 1/16) (j : ℕ) :
    iteratedDeriv j (blend w A B) z =
      ((1-w:ℝ):ℂ) * iteratedDeriv j (F A) z + (w:ℂ) * iteratedDeriv j (F B) z := by
  have hm : z ∈ ball (x:ℂ) (1/16) := by rwa [mem_ball, dist_eq_norm]
  have da := (LogConjugate.hol A ha x).analyticOnNhd isOpen_ball z hm
  have db := (LogConjugate.hol B hb x).analyticOnNhd isOpen_ball z hm
  unfold blend
  rw [iteratedDeriv_fun_add (contDiffAt_const.mul da.contDiffAt)
    (contDiffAt_const.mul db.contDiffAt), iteratedDeriv_const_mul _ da.contDiffAt,
    iteratedDeriv_const_mul _ db.contDiffAt]
theorem first (w : ℝ) (ha : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) (hb : ∀ j ∈ B, -1 ≤ j ∧ j ≤ 3)
    (hz : ‖z-x‖ < 1/16) :
    deriv (blend w A B) z =
      ((1-w:ℝ):ℂ) * deriv (F A) z + (w:ℂ) * deriv (F B) z := by
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using mix_deriv w ha hb hz 1
theorem symmetry (w : ℝ) (ha : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3)
    (hb : ∀ j ∈ B, -1 ≤ j ∧ j ≤ 3) (hz : ‖z-x‖ < 1/16) :
    deriv (blend w A B) (conj z) = conj (deriv (blend w A B) z) := by
  have hc : ‖conj z - (x:ℂ)‖ < 1/16 := by
    rw [← Complex.conj_ofReal x, ← map_sub, Complex.norm_conj]
    exact hz
  rw [first w ha hb hc, first w ha hb hz, LogConjugate.deriv_conj A ha x z hz,
    LogConjugate.deriv_conj B hb x z hz, map_add, map_mul, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal]
theorem residual (hw : w ∈ Icc (0:ℝ) 1) {a b : ℂ} {K : ℝ}
    (ha : ‖a - (A.length:ℂ) * Complex.exp z‖ ≤ A.length * K)
    (hb : ‖b - (B.length:ℂ) * Complex.exp z‖ ≤ B.length * K) :
    ‖((1-w:ℝ):ℂ)*a + (w:ℂ)*b - (weightedN w A B:ℂ)*Complex.exp z‖ ≤ weightedN w A B * K := by
  have h := mix_norm hw ha hb
  unfold weightedN
  push_cast
  convert h using 1
  · congr 1
    push_cast
    ring
  · ring
theorem remainder (hw : w ∈ Icc (0:ℝ) 1) (hu : 0 < u) (hx : u ≤ Real.exp x)
    (ha : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) (hb : ∀ j ∈ B, -1 ≤ j ∧ j ≤ 3)
    (hz : ‖z-x‖ < 1/16) :
    ‖blend w A B z - (weightedN w A B:ℂ)*Complex.exp z‖ ≤
      weightedN w A B * (floorD u)⁻¹ * 3 * Real.exp (-(Complex.exp z).re) := by
  simp only [mul_assoc]
  exact residual hw (by simpa only [mul_assoc] using FamilyLog.remainder hu hx A ha hz)
    (by simpa only [mul_assoc] using FamilyLog.remainder hu hx B hb hz)
theorem asymptotic (hw : w ∈ Icc (0:ℝ) 1) (hu : 0 < u) (hx : u ≤ Real.exp x)
    (ha : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) (hb : ∀ j ∈ B, -1 ≤ j ∧ j ≤ 3)
    (hz : ‖z-x‖ < 1/32) (j : ℕ) :
    ‖iteratedDeriv j (blend w A B) z - (weightedN w A B:ℂ)*Complex.exp z‖ ≤
      errorCoef u j * weightedN w A B * Real.exp x ^ j * Real.exp (-(Complex.exp z).re) := by
  rw [mix_deriv w ha hb (x := x) (by linarith)]
  have e (L : List ℝ) (hL : ∀ i ∈ L, -1 ≤ i ∧ i ≤ 3) :
      ‖iteratedDeriv j (F L) z - (L.length:ℂ)*Complex.exp z‖ ≤
      L.length * (errorCoef u j * Real.exp x ^ j * Real.exp (-(Complex.exp z).re)) := by
    exact (FamilyLog.asymptotic hu hx L hL hz j).trans_eq (by unfold errorCoef; ring)
  exact (residual hw (e A ha) (e B hb)).trans_eq (by ring)
theorem majorant (hw : w ∈ Icc (0:ℝ) 1) (hu : 0 < u) (hx : u ≤ Real.exp x)
    (hx' : Real.exp x ≤ 2*H) (ha : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3)
    (hb : ∀ j ∈ B, -1 ≤ j ∧ j ≤ 3) (hla : A.length ≤ n) (hlb : B.length ≤ n)
    (hz : ‖z-x‖ < 1/32) (j : ℕ) :
    ‖iteratedDeriv j (blend w A B) z‖ ≤ coef u j * n * H := by
  rw [mix_deriv w ha hb (x := x) (by linarith)]
  exact (mix_norm hw (UniformSaddle.majorant hu hx hx' A ha hla hz j)
    (UniformSaddle.majorant hu hx hx' B hb hlb hz j)).trans_eq (by ring)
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
theorem params_length (P : Model n) : (params P).length = n-P.l := by
  have hl : (params P).length = P.l + P.g.sum :=
    (Classical.epsilon_spec (FamilyFactors.product P.l P.g P.even)).1
  have he := P.size_eq
  omega
theorem params_bounds (P : Model n) : ∀ j ∈ params P, -1 ≤ j ∧ j ≤ 3 :=
  (Classical.epsilon_spec (FamilyFactors.product P.l P.g P.even)).2.1
theorem params_product (P : Model n) (y : ℝ) :
    y^P.l * LogSwitch.coverProduct y P.g = ((params P).map (fun a => y+1+a)).prod :=
  (Classical.epsilon_spec (FamilyFactors.product P.l P.g P.even)).2.2 y
theorem weighted_size (P Q : Model n) (w : ℝ) :
    weightedN w (params P) (params Q) =
      (1-w) * ((n:ℝ)-P.l) + w * ((n:ℝ)-Q.l) := by
  have hp := P.size_eq
  have hq := Q.size_eq
  rw [weightedN, params_length, params_length, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
theorem weighted_bounds (P Q : Model n) (hw : w ∈ Icc (0:ℝ) 1) :
    (n:ℝ)/2 ≤ weightedN w (params P) (params Q) ∧ weightedN w (params P) (params Q) ≤ n := by
  have le (R : Model n) : (n:ℝ)/2 ≤ (n:ℝ)-R.l := by
    have h : 2 * (R.l:ℝ) + R.g.sum = n := by exact_mod_cast R.size_eq
    linarith [Nat.cast_nonneg (α := ℝ) R.g.sum]
  rw [weighted_size]
  exact ⟨mix_lower hw (le P) (le Q),
    mix_upper hw (sub_le_self _ (by positivity)) (sub_le_self _ (by positivity))⟩
theorem real_value (P : Model n) (t : ℝ) : F (params P) t = (logReal P t:ℂ) := by
  rw [LogConjugate.real_val _ (params_bounds P) t]
  simp only [logReal, SaddleFamily.field, params_product P, sub_add_cancel]
  rw [(FamilyFactors.log_factors (params P) (params_bounds P) t).2]
theorem blend_real (P Q : Model n) (w t : ℝ) :
    blend w (params P) (params Q) t = (realBlend w P Q t:ℂ) := by
  rw [blend, real_value, real_value, realBlend, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_mul]
theorem log_deriv (P : Model n) (t : ℝ) :
    deriv (F (params P)) (t:ℂ) = ((deriv (logReal P) t:ℝ):ℂ) :=
  restrict_deriv ((LogConjugate.hol _ (params_bounds P) t).differentiableAt
    (ball_mem_nhds _ (by norm_num))) (real_value P)
theorem log_second (P : Model n) (t : ℝ) :
    deriv (deriv (F (params P))) (t:ℂ) = ((deriv (deriv (logReal P)) t:ℝ):ℂ) :=
  restrict_second (LogConjugate.hol _ (params_bounds P)) (real_value P) t
theorem blend_deriv (P Q : Model n) (w t : ℝ) :
    deriv (blend w (params P) (params Q)) (t:ℂ) = (mean w P Q t:ℂ) := by
  rw [first w (params_bounds P) (params_bounds Q) (x := t) (by simp),
    log_deriv, log_deriv, mean, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
theorem blend_second (P Q : Model n) (w t : ℝ) :
    (deriv (deriv (blend w (params P) (params Q))) (t:ℂ)).re =
      (1-w) * deriv (deriv (logReal P)) t + w * deriv (deriv (logReal Q)) t := by
  have h := mix_deriv w (params_bounds P) (params_bounds Q) (x := t) (z := t)
    (by simp) 2
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, log_second] at h
  rw [h, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
theorem real_deriv (P Q : Model n) (w : ℝ) : deriv (realBlend w P Q) = mean w P Q := by
  funext t
  apply Complex.ofReal_injective
  rw [← blend_deriv, restrict_deriv
    ((hol w (params_bounds P) (params_bounds Q) t).differentiableAt
      (ball_mem_nhds _ (by norm_num))) (blend_real P Q w)]
theorem mean_cont (P Q : Model n) (w : ℝ) : Continuous (mean w P Q) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hd := ((hol w (params_bounds P) (params_bounds Q) t).deriv isOpen_ball).differentiableAt
    (ball_mem_nhds (t:ℂ) (by norm_num))
  have he := hd.hasDerivAt.real_of_complex (z := t)
  simpa only [blend_deriv, Complex.ofReal_re] using he.continuousAt
theorem model_strict (P : Model n) (hn : 0 < n) : StrictMono (deriv (logReal P)) :=
  (SaddleFamily.real_axis P.l P.g P.even hn P.size_eq).2.2.1
theorem mean_strict (P Q : Model n) (hn : 0 < n) (hw : w ∈ Icc (0:ℝ) 1) :
    StrictMono (mean w P Q) := by
  intro s t hst
  have hp := model_strict P hn hst
  have hq := model_strict Q hn hst
  have hl := mix_lower hw
    (min_le_left (deriv (logReal P) t - deriv (logReal P) s)
      (deriv (logReal Q) t - deriv (logReal Q) s)) (min_le_right _ _)
  have hpos := lt_min (sub_pos.mpr hp) (sub_pos.mpr hq)
  unfold mean
  linarith
theorem real_inj (P Q : Model n) (hn : 0 < n) (hw : w ∈ Icc (0:ℝ) 1) :
    InjOn (deriv (blend w (params P) (params Q))) {z | z.im = 0} := by
  intro z hz v hv e
  have ez : z = (z.re:ℂ) := Complex.ext rfl hz
  have ev : v = (v.re:ℂ) := Complex.ext rfl hv
  rw [ez, ev, blend_deriv, blend_deriv] at e
  have eq := (mean_strict P Q hn hw).injective (Complex.ofReal_injective e)
  exact ez.trans ((congrArg Complex.ofReal eq).trans ev.symm)
theorem bracket (P Q : Model n) (hn : 0 < n) (hw : w ∈ Icc (0:ℝ) 1)
    {s t β : ℝ} (hs : deriv (logReal P) s = β) (ht : deriv (logReal Q) t = β) :
    ∃ y ∈ Icc (min s t) (max s t), mean w P Q y = β := by
  have hp := (model_strict P hn).monotone
  have hq := (model_strict Q hn).monotone
  have lo : mean w P Q (min s t) ≤ β :=
    mix_upper hw ((hp (min_le_left s t)).trans_eq hs) ((hq (min_le_right s t)).trans_eq ht)
  have hi : β ≤ mean w P Q (max s t) :=
    mix_lower hw (hs.symm.trans_le (hp (le_max_left s t))) (ht.symm.trans_le (hq (le_max_right s t)))
  exact intermediate_value_Icc min_le_max (mean_cont P Q w).continuousOn ⟨lo, hi⟩
theorem model_curvature (P : Model n) (hn : 0 < n) (hu : 0 < u) (hx : u ≤ Real.exp x) :
    (n:ℝ)/2 * Real.exp x * VarianceLower.factor u ≤ deriv (deriv (logReal P)) x := by
  have hin := P.size_eq
  obtain ⟨D, hD, _, _, eq⟩ := SaddleFamily.data P.l P.g P.even (by omega)
  have he := (SaddleFamily.factors_shape P.g P.even).1
  have hm : (D.m:ℝ) = (n:ℝ)/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast (show D.m*2=n by omega)
  have hh := VarianceLower.psi_lower D x hu hx
  rw [hm, eq] at hh
  exact hh
theorem curvature (P Q : Model n) (hn : 0 < n) (hw : w ∈ Icc (0:ℝ) 1)
    (hu : 0 < u) (hx : u ≤ Real.exp x) :
    (n:ℝ)/2 * Real.exp x * VarianceLower.factor u ≤
      (deriv (deriv (blend w (params P) (params Q))) (x:ℂ)).re := by
  rw [blend_second]
  exact mix_lower hw (model_curvature P hn hu hx) (model_curvature Q hn hu hx)
theorem real_uniform {a : ℝ} (ha : 1/2 < a) :
    ∃ u c : ℝ, 0 < u ∧ 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ (P Q : Model n),
      ∀ w ∈ Icc (0:ℝ) 1, ∀ α : ℝ, a ≤ α →
      (∃! x, mean w P Q x = n * α) ∧
      ∀ x : ℝ, mean w P Q x = n * α →
        u * (1+α) ≤ Real.exp x ∧ Real.exp x ≤ 2*α ∧
        c*n*(1+α) ≤ (deriv (deriv (blend w (params P) (params Q))) (x:ℂ)).re := by
  obtain ⟨u, _, hu, _, h⟩ := SaddleFamily.real_uniform ha
  have hf := VarianceLower.factor_pos hu
  refine ⟨u, u * VarianceLower.factor u / 2, hu, by positivity, ?_⟩
  intro n hn P Q w hw α hα
  have start (R : Model n) := h R.l R.g R.even n hn R.size_eq α hα
  obtain ⟨s, hs⟩ := (start P).1.exists
  obtain ⟨t, ht⟩ := (start Q).1.exists
  obtain ⟨y, hy, eq⟩ := bracket P Q hn hw hs ht
  have inj := (mean_strict P Q hn hw).injective
  refine ⟨⟨y, eq, fun x hx => inj (hx.trans eq.symm)⟩, ?_⟩
  intro x hx
  obtain rfl := inj (eq.trans hx.symm)
  obtain ⟨sp, sq, _⟩ := (start P).2 s hs
  obtain ⟨tp, tq, _⟩ := (start Q).2 t ht
  have bounds : u * (1+α) ≤ Real.exp y ∧ Real.exp y ≤ 2*α := by
    rcases le_total s t with hst | hts
    · rw [min_eq_left hst, max_eq_right hst] at hy
      exact ⟨sp.trans (Real.exp_le_exp.mpr hy.1), (Real.exp_le_exp.mpr hy.2).trans tq⟩
    · rw [min_eq_right hts, max_eq_left hts] at hy
      exact ⟨tp.trans (Real.exp_le_exp.mpr hy.1), (Real.exp_le_exp.mpr hy.2).trans sq⟩
  have low : u ≤ Real.exp y :=
    (le_mul_of_one_le_right hu.le (by linarith : 1 ≤ 1+α)).trans bounds.1
  refine ⟨bounds.1, bounds.2, le_trans ?_ (curvature P Q hn hw hu low)⟩
  linarith [mul_le_mul_of_nonneg_right bounds.1
    (show 0 ≤ (n:ℝ)*VarianceLower.factor u by positivity)]
theorem saddle_shift (hw : w ∈ Icc (0:ℝ) 1) (hu : 0 < u) (hx : u ≤ Real.exp x)
    (ha : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) (hb : ∀ j ∈ B, -1 ≤ j ∧ j ≤ 3)
    (hN : 0 < weightedN w A B) (hz : ‖z-x‖ < 1/32) {α : ℂ}
    (eq : deriv (blend w A B) z = (n:ℂ)*α) :
    ‖Complex.exp z - (n:ℂ)*α/(weightedN w A B:ℂ)‖ ≤
      errorCoef u 1 * Real.exp x * Real.exp (-(Complex.exp z).re) := by
  have h := asymptotic hw hu hx ha hb hz 1
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, pow_one, eq] at h
  have hnz : (weightedN w A B:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  rw [norm_sub_rev]
  apply le_of_mul_le_mul_left _ hN
  rw [show weightedN w A B * ‖(n:ℂ)*α/(weightedN w A B:ℂ) - Complex.exp z‖ =
    ‖(weightedN w A B:ℂ) * ((n:ℂ)*α/(weightedN w A B:ℂ) - Complex.exp z)‖ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN],
    mul_sub, mul_div_cancel₀ _ hnz]
  exact h.trans_eq (by ring)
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
theorem estimates {a c δ : ℝ} (hu : 0 < u) (hc : 0 < c) (hd : 0 < δ)
    (hr : δ ≤ 1/64) (hs : 2*coef u 3*δ ≤ c)
    (P Q : Model n) (hn : 0 < n) (hw : w ∈ Icc (0:ℝ) 1)
    (X : Ici a → ℝ) (sz : ∀ i, 1 ≤ size a i)
    (ht : ∀ i, u*size a i ≤ Real.exp (X i) ∧ Real.exp (X i) ≤ 2*centers a i)
    (eq : ∀ i, mean w P Q (X i) = n * centers a i)
    (lo : ∀ i, c*n*size a i ≤
      (deriv (deriv (blend w (params P) (params Q))) (X i)).re) :
    ∃ Z, Estimates a u c δ w P Q X Z := by
  let L := blend w (params P) (params Q)
  have ha := params_bounds P
  have hb := params_bounds Q
  have hla : (params P).length ≤ n := by rw [params_length]; omega
  have hlb : (params Q).length ≤ n := by rw [params_length]; omega
  have small (i : Ici a) (z : ℂ) (hz : z ∈ ball (X i:ℂ) (δ/size a i)) :
      ‖z-(X i:ℂ)‖ < 1/16 := by linarith [inner (sz i) hd hr hz]
  have H (i : Ici a) : DifferentiableOn ℂ L (ball (X i:ℂ) (δ/size a i)) :=
    (hol w ha hb (X i)).mono fun z hz => by rw [mem_ball,dist_eq_norm]; exact small i z hz
  have lb (i : Ici a) : u ≤ Real.exp (X i) :=
    (le_mul_of_one_le_right hu.le (sz i)).trans (ht i).1
  have ub (i : Ici a) : Real.exp (X i) ≤ 2*size a i :=
    (ht i).2.trans (by unfold centers size; linarith)
  have up (i : Ici a) (z : ℂ) (hz : z ∈ ball (X i:ℂ) (δ/size a i)) :
      ‖deriv (deriv (deriv L)) z‖ ≤ coef u 3*n*size a i := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
      majorant hw hu (lb i) (ub i) ha hb hla hlb (inner (sz i) hd hr hz) 3
  have center (i : Ici a) : deriv L (X i) = (n:ℂ)*(centers a i:ℂ) := by
    rw [show L = blend w (params P) (params Q) by rfl, blend_deriv, eq]
    push_cast
    rfl
  obtain ⟨Z, han, q⟩ := saddle_tube L (centers a) X (size a) (n := (n:ℝ))
    (by positivity) sz hd hc (coef_pos hu 3).le hs (by simpa using center) H lo up
    (fun i z hz => symmetry w ha hb (small i z hz)) (real_inj P Q hn hw)
  have hN : 0 < weightedN w (params P) (params Q) :=
    lt_of_lt_of_le (by positivity) (weighted_bounds P Q hw).1
  refine ⟨Z, han, fun i => ⟨sz i, (ht i).1, (ht i).2, eq i, (q i).1, ?_⟩⟩
  intro α hα
  obtain ⟨m,e,d,h₁,h₂,f,h₃,_⟩ := (q i).2 α hα
  have hz := inner (sz i) hd hr m
  have e' : deriv L (Z α) = (n:ℂ)*α := by simpa using e
  refine ⟨m, e', by simpa using d, h₁, h₂, by simpa using f, h₃,
    saddle_shift hw hu (lb i) ha hb hN hz e', ?_⟩
  intro j
  exact ⟨majorant hw hu (lb i) (ub i) ha hb hla hlb hz j,
    asymptotic hw hu (lb i) ha hb hz j⟩
theorem uniform {a : ℝ} (ha : 1/2 < a) :
    ∃ u c δ : ℝ, 0 < u ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1/64 ∧ 2 * coef u 3 * δ ≤ c ∧
      ∀ n : ℕ, 0 < n → ∀ P Q : Model n, ∀ w ∈ Icc (0:ℝ) 1,
      ∃ (X : Ici a → ℝ) (Z : ℂ → ℂ), Estimates a u c δ w P Q X Z := by
  obtain ⟨u,c,hu,hc,main⟩ := real_uniform ha
  let δ := min (1/64 : ℝ) (c/(2*coef u 3))
  have hp := coef_pos hu 3
  have hd : 0 < δ := by unfold δ; positivity
  have hr : δ ≤ 1/64 := min_le_left _ _
  have hs : 2 * coef u 3 * δ ≤ c :=
    (le_div_iff₀' (by positivity : 0 < 2 * coef u 3)).mp (min_le_right _ _)
  refine ⟨u,c,δ,hu,hc,hd,hr,hs,?_⟩
  intro n hn P Q w hw
  have sz (i : Ici a) : 1 ≤ size a i := by
    unfold size
    linarith [show a ≤ (i:ℝ) from i.property]
  have h (i : Ici a) := main n hn P Q w hw (centers a i) i.property
  choose X eq using fun i : Ici a => (h i).1.exists
  have est (i : Ici a) := (h i).2 (X i) (eq i)
  exact ⟨X, estimates hu hc hd hr hs P Q hn hw X sz
    (fun i => ⟨(est i).1,(est i).2.1⟩) eq (fun i => (est i).2.2)⟩
theorem real_second (P Q : Model n) (w t : ℝ) :
    deriv (deriv (realBlend w P Q)) t =
      (deriv (deriv (blend w (params P) (params Q))) (t:ℂ)).re := by
  rw [restrict_second (hol w (params_bounds P) (params_bounds Q))
    (blend_real P Q w), Complex.ofReal_re]
theorem errorCoef_pos (hu : 0 < u) (j : ℕ) : 0 < errorCoef u j := by
  have h := floor_pos hu
  have hr := radius_pos hu
  have hf := Nat.factorial_pos j
  unfold errorCoef
  positivity
theorem decay (hz : ‖z-x‖ < 1/32) :
    Real.exp x * Real.exp (-(Complex.exp z).re) ≤ 2 * Real.exp (-(Real.exp x)/4) := by
  have h := (AtomStrip.exp_parts x z (by linarith)).1
  calc
    _ ≤ 2 * Real.exp (Real.exp x / 2) * Real.exp (-(Complex.exp z).re) :=
      mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (Real.exp x / 2)]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by linarith [Real.exp_pos x])) (by norm_num)
theorem uniform_shift {a c δ ε : ℝ} (hu : 0 < u) (hd : 0 < δ) (hr : δ ≤ 1/64)
    (he : 0 < ε) :
    ∃ R : ℝ, ∀ (n : ℕ) (P Q : Model n) (w : ℝ) (X : Ici a → ℝ) (Z : ℂ → ℂ),
      Estimates a u c δ w P Q X Z →
      ∀ α ∈ tube (centers a) (δ*c/2), R ≤ α.re →
        ‖Complex.exp (Z α) - (n:ℂ)*α/(weightedN w (params P) (params Q):ℂ)‖ < ε := by
  let K := errorCoef u 1
  have hp : 0 < K := errorCoef_pos hu _
  let b := Real.log (ε/(K*2))
  refine ⟨δ*c/2 - 4*b/u, ?_⟩
  intro n P Q w X Z est α hα hR
  obtain ⟨i, hi⟩ := mem_iUnion.mp hα
  obtain ⟨hi₁, hi₂, _, _, _, arc⟩ := est.2 i
  obtain ⟨hz, _, _, _, _, _, _, err, _⟩ := arc α hi
  have h := decay (inner hi₁ hd hr hz)
  have hc := (Complex.re_le_norm _).trans_lt (show ‖α - (centers a i:ℂ)‖ < δ*c/2 by
    rwa [← dist_eq_norm, ← mem_ball])
  rw [Complex.sub_re, Complex.ofReal_re] at hc
  have ht : -(Real.exp (X i))/4 < b := by
    have hi₃ : - (4*b)/u < size a i := by
      rw [neg_div]
      unfold centers at hc
      unfold size
      linarith
    linarith [(div_lt_iff₀' hu).mp hi₃]
  rw [mul_assoc] at err
  apply lt_of_le_of_lt (err.trans (mul_le_mul_of_nonneg_left h hp.le))
  rw [← mul_assoc]
  apply (lt_div_iff₀' (show 0 < K*2 by positivity)).mp
  exact (Real.exp_lt_exp.mpr ht).trans_eq (Real.exp_log (by positivity))
theorem asymptotic_t (hw : w ∈ Icc (0:ℝ) 1) (hu : 0 < u) (hx : u ≤ Real.exp x)
    (ha : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3) (hb : ∀ j ∈ B, -1 ≤ j ∧ j ≤ 3)
    (hz : ‖z-x‖ < 1/32) (j : ℕ) :
    ‖iteratedDeriv j (blend w A B) z - (weightedN w A B:ℂ)*Complex.exp z‖ ≤
      (2^j * errorCoef u j) * weightedN w A B * ‖Complex.exp z‖^j *
        Real.exp (-(Complex.exp z).re) := by
  have hN : 0 ≤ weightedN w A B :=
    mix_lower hw (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ht : Real.exp x ≤ 2 * ‖Complex.exp z‖ := by
    linarith [(AtomStrip.exp_parts x z (by linarith)).1, Complex.re_le_norm (Complex.exp z),
      Real.exp_pos x]
  have hc := errorCoef_pos hu j
  refine (asymptotic hw hu hx ha hb hz j).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos x).le ht j)
    (show 0 ≤ errorCoef u j * weightedN w A B by positivity)
  rw [mul_pow] at h
  exact h.trans_eq (by ring)
theorem tube_bounds {a c δ : ℝ} (hu : 0 < u) (hc : 0 < c)
    {P Q : Model n} {X : Ici a → ℝ} {Z : ℂ → ℂ} (est : Estimates a u c δ w P Q X Z)
    {α : ℂ} (hα : α ∈ tube (centers a) (min (δ*c/2) (1/2))) :
    let L := blend w (params P) (params Q)
    1/2 ≤ 1+α.re ∧ c*n*(1+α.re)/4 ≤ (deriv (deriv L) (Z α)).re ∧
    (∀ j, ‖iteratedDeriv j L (Z α)‖ ≤ 2 * coef u j * n * (1+α.re)) ∧
    |(Z α).im| ≤ 4 * min (δ*c/2) (1/2) / (c * (1+α.re)) := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hα
  obtain ⟨hs, _, _, _, _, arc⟩ := est.2 i
  have hi' := mem_ball.mp hi
  rw [dist_eq_norm] at hi'
  obtain ⟨_, _, _, _, him, _, lo, _, up⟩ := arc α (ball_subset_ball (min_le_left _ _) hi)
  have hr := (Complex.abs_re_le_norm _).trans_lt (lt_of_lt_of_le hi' (min_le_right _ _))
  rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at hr
  have h : 1/2 ≤ 1 + α.re ∧ 1 + α.re ≤ 2 * size a i ∧ size a i ≤ 2 * (1+α.re) := by
    unfold centers at hr
    unfold size at hs ⊢
    constructor
    · linarith
    constructor <;> linarith
  refine ⟨h.1, le_trans ?_ lo, fun j => ((up j).1).trans ?_, him.trans ?_⟩
  · linarith [mul_le_mul_of_nonneg_left h.2.1 (show 0 ≤ c*n by positivity)]
  · have hp := coef_pos hu j
    linarith [mul_le_mul_of_nonneg_left h.2.2 (show 0 ≤ coef u j*n by positivity)]
  · have hm := lt_of_le_of_lt (norm_nonneg _) hi'
    have hp : 0 < 1 + α.re := by linarith [h.1]
    have hq : 0 < size a i := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hi'.le (show 0 ≤ c*(1+α.re) by positivity),
      mul_le_mul_of_nonneg_left h.2.1 (show 0 ≤ c * min (δ*c/2) (1/2) by positivity)]
end
end Coupon.ConvexFamily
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
namespace Coupon.RootParam
open Real Set Filter Coupon.LogSwitch
open scoped Topology ContDiff
noncomputable def param (t : ℝ) : ℝ := X (exp t - 1)
noncomputable def back (x : ℝ) : ℝ := (1 - √x)^2 / √x
theorem sqrt_bounds {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < √x ∧ √x < 1 := by
  exact ⟨Real.sqrt_pos.mpr hx.1, by simpa using Real.sqrt_lt_sqrt hx.1.le hx.2⟩
theorem back_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < back x := by
  obtain ⟨hp, hl⟩ := sqrt_bounds hx
  exact div_pos (pow_pos (sub_pos.mpr hl) 2) hp
theorem back_strict : StrictAntiOn back (Ioo (0 : ℝ) 1) := by
  intro x hx z hz h
  obtain ⟨hp, hl⟩ := sqrt_bounds hx
  have ha := Real.sqrt_lt_sqrt hx.1.le h
  have hb := (sqrt_bounds hz).2
  exact div_lt_div₀ ((sq_lt_sq₀ (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hl.le)).mpr
    (sub_lt_sub_left ha 1)) ha.le (sq_nonneg _) hp
theorem X_mem {y : ℝ} (hy : 0 < y) : X y ∈ Ioo (0 : ℝ) 1 :=
  (root_bounds hy).2.2
theorem back_X {y : ℝ} (hy : 0 < y) : back (X y) = y :=
  (root_relations hy).2.2.symm
theorem X_back {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : X (back x) = x :=
  back_strict.injOn (X_mem (back_pos hx)) hx (back_X (back_pos hx))
theorem X_strict : StrictAntiOn X (Ioi (0 : ℝ)) := by
  intro y hy z hz h
  apply (back_strict.lt_iff_gt (X_mem hy) (X_mem hz)).mp
  rwa [back_X hy, back_X hz]
theorem X_image : X '' Ioi (0 : ℝ) = Ioo 0 1 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact X_mem hy
  · intro x hx
    exact ⟨back x, back_pos hx, X_back hx⟩
theorem exp_sub_pos {t : ℝ} (ht : 0 < t) : 0 < exp t - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
theorem param_mem {t : ℝ} (ht : 0 < t) : param t ∈ Ioo (0 : ℝ) 1 :=
  X_mem (exp_sub_pos ht)
theorem param_strict : StrictAntiOn param (Ioi (0 : ℝ)) := by
  intro t ht s hs h
  exact X_strict (exp_sub_pos ht) (exp_sub_pos hs) (sub_lt_sub_right (Real.exp_lt_exp.mpr h) 1)
theorem param_preimage {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < log (back x + 1) ∧ param (log (back x + 1)) = x := by
  have hp := back_pos hx
  refine ⟨Real.log_pos (by linarith), ?_⟩
  rw [param, Real.exp_log (by linarith), add_sub_cancel_right, X_back hx]
theorem param_image : param '' Ioi (0 : ℝ) = Ioo 0 1 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact param_mem ht
  · intro x hx
    exact ⟨log (back x + 1), param_preimage hx⟩
theorem sqrt_smooth {z : ℝ} (hz : 0 < z) : ContDiffAt ℝ ∞ Real.sqrt z := by
  have h : ContDiffAt ℝ ∞ (fun a : ℝ => exp (log a / 2)) z :=
    Real.contDiff_exp.contDiffAt.comp z
      ((Real.contDiffAt_log.mpr hz.ne').div_const 2)
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hz] with a ha
  rw [Real.exp_half, Real.exp_log ha]
theorem X_smooth {y : ℝ} (hy : 0 < y) : ContDiffAt ℝ ∞ X y := by
  have hd : ContDiffAt ℝ ∞ (fun a : ℝ => a^2 + 4*a) y :=
    (contDiffAt_id.pow 2).add (contDiffAt_const.mul contDiffAt_id)
  have hs : ContDiffAt ℝ ∞ (fun a : ℝ => √(a^2 + 4*a)) y :=
    (sqrt_smooth (by positivity)).comp y hd
  have hu : ContDiffAt ℝ ∞ U y := (contDiffAt_id.add hs).div_const 2
  have hv : ContDiffAt ℝ ∞ V y := (contDiffAt_id.sub hs).div_const 2
  exact (hv.div hu (root_bounds hy).1.ne').pow 2
theorem back_smooth {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ ∞ back x := by
  have hs := sqrt_smooth hx
  exact ((contDiffAt_const.sub hs).pow 2).div hs (Real.sqrt_pos.mpr hx).ne'
theorem param_smooth {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ ∞ param t :=
  (X_smooth (exp_sub_pos ht)).comp t (Real.contDiff_exp.contDiffAt.sub contDiffAt_const)
theorem param_smoothOn : ContDiffOn ℝ ∞ param (Ioi (0 : ℝ)) :=
  fun _ ht => (param_smooth ht).contDiffWithinAt
theorem param_continuous : ContinuousOn param (Ioi (0 : ℝ)) :=
  param_smoothOn.continuousOn
theorem X_continuous : ContinuousOn X (Ioi (0 : ℝ)) :=
  fun _ hy => (X_smooth hy).continuousAt.continuousWithinAt
theorem inverse_derivative {y : ℝ} (hy : 0 < y) :
    deriv back (X y) * deriv X y = 1 := by
  have hb := (back_smooth (X_mem hy).1).differentiableAt (by simp)
  have hx := (X_smooth hy).differentiableAt (by simp)
  have h : (back ∘ X) =ᶠ[𝓝 y] id := by
    filter_upwards [eventually_gt_nhds hy] with z hz
    exact back_X hz
  rw [← deriv_comp y hb hx, h.deriv_eq, deriv_id]
theorem X_deriv_neg {y : ℝ} (hy : 0 < y) : deriv X y < 0 := by
  have hd := X_strict.antitoneOn.derivWithin_nonpos (x := y)
  rw [derivWithin_of_mem_nhds (Ioi_mem_nhds hy)] at hd
  apply lt_of_le_of_ne hd
  intro he
  have hh := inverse_derivative hy
  rw [he, mul_zero] at hh
  exact zero_ne_one hh
theorem param_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt param (deriv X (exp t - 1) * exp t) t := by
  have hx := (X_smooth (exp_sub_pos ht)).differentiableAt (by simp)
  exact hx.hasDerivAt.comp t ((Real.hasDerivAt_exp t).sub_const 1)
theorem param_deriv_neg {t : ℝ} (ht : 0 < t) : deriv param t < 0 := by
  rw [(param_deriv ht).deriv]
  exact mul_neg_of_neg_of_pos (X_deriv_neg (exp_sub_pos ht)) (Real.exp_pos t)
theorem param_deriv_ne {t : ℝ} (ht : 0 < t) : deriv param t ≠ 0 :=
  (param_deriv_neg ht).ne
theorem param_at_zero : Tendsto param (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨u, hu, hu'⟩ := exists_between (max_lt (show (0 : ℝ) < 1 by norm_num) hb)
    obtain ⟨t, ht, htu⟩ := (show Ioo (0 : ℝ) 1 ⊆ param '' Ioi 0 from param_image.ge)
      (show u ∈ Ioo (0 : ℝ) 1 from ⟨(max_lt_iff.mp hu).1, hu'⟩)
    have ht' : 0 < t := ht
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds ht').filter_mono nhdsWithin_le_nhds] with z hz hzt
    exact lt_trans (max_lt_iff.mp hu).2 (htu ▸ param_strict hz ht hzt)
  · intro b hb
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    exact lt_trans (param_mem hz).2 hb
theorem param_at_top : Tendsto param atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    exact lt_trans hb (param_mem hz).1
  · intro b hb
    obtain ⟨u, hu, hu'⟩ := exists_between (lt_min hb (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨t, ht, htu⟩ := (show Ioo (0 : ℝ) 1 ⊆ param '' Ioi 0 from param_image.ge)
      (show u ∈ Ioo (0 : ℝ) 1 from ⟨hu, (lt_min_iff.mp hu').2⟩)
    filter_upwards [eventually_gt_atTop t] with z hz
    have hp : 0 < z := lt_trans ht hz
    exact lt_trans (htu ▸ param_strict ht hp hz) (lt_min_iff.mp hu').1
end Coupon.RootParam
namespace Coupon.RootSmall
open Real Set Filter LogSwitch
open scoped Topology Asymptotics
noncomputable section
def u (t : ℝ) := U (exp t - 1)
def rho (t : ℝ) := -V (exp t - 1) / u t
def gap (y : ℝ) := √(y^2 + 4*y)
variable {t y : ℝ}
theorem u_pos (ht : 0 < t) : 0 < u t := (root_bounds (SaddleReal.pos_y ht)).1
theorem rho_eq (ht : 0 < t) : rho t = √(RootParam.param t) := by
  obtain ⟨hu,hv,_⟩ := root_bounds (SaddleReal.pos_y ht)
  rw [rho, u, RootParam.param, X, sqrt_sq_eq_abs, abs_of_neg
    (div_neg_of_neg_of_pos hv hu), neg_div]
theorem rho_bounds (ht : 0 < t) : 0 < rho t ∧ rho t < 1 := by
  rw [rho_eq ht]
  exact RootParam.sqrt_bounds (RootParam.param_mem ht)
theorem rho_strict : StrictAntiOn rho (Ioi (0 : ℝ)) := by
  intro t ht s hs h
  rw [rho_eq ht, rho_eq hs]
  exact sqrt_lt_sqrt (RootParam.param_mem hs).1.le (RootParam.param_strict ht hs h)
theorem gap_pos (hy : 0 < y) : 0 < gap y := by unfold gap; positivity
theorem gap_sq (hy : 0 < y) : gap y ^ 2 = y^2 + 4*y :=
  sq_sqrt (by positivity)
theorem U_deriv (hy : 0 < y) :
    HasDerivAt U (U y / y * ((1 + y / gap y) / 2)) y := by
  have d : HasDerivAt (fun x : ℝ => x^2 + 4*x) (2*y+4) y := by
    simpa using! ((hasDerivAt_id' y).pow 2).add ((hasDerivAt_id' y).const_mul 4)
  have e : U y / y * ((1 + y / gap y) / 2) = (1 + (2*y+4) / (2 * gap y)) / 2 := by
    have hg := gap_pos hy
    rw [show U y = (y + gap y) / 2 from rfl]
    field_simp
    nlinarith [gap_sq hy]
  rw [e]
  exact ((hasDerivAt_id' y).add (d.sqrt (show y^2 + 4*y ≠ 0 by positivity))).div_const 2
theorem u_deriv (ht : 0 < t) :
    HasDerivAt u (u t / (exp t - 1) * ((1 + (exp t - 1) / gap (exp t - 1)) / 2) * exp t) t :=
  (U_deriv (SaddleReal.pos_y ht)).comp t ((hasDerivAt_exp t).sub_const 1)
theorem root_identity (ht : 0 < t) :
    t * deriv u t / u t = SaddleReal.packet t * ((1 + (exp t - 1) / gap (exp t - 1)) / 2) := by
  have hu := u_pos ht
  rw [(u_deriv ht).deriv, SaddleReal.packet]
  field_simp
theorem packet_one (ht : 0 < t) : 1 ≤ SaddleReal.packet t := by
  rw [SaddleReal.packet, le_div_iff₀ (SaddleReal.pos_y ht)]
  have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (exp_pos t).le
  rw [← exp_add,neg_add_cancel,exp_zero] at e
  linarith
theorem gap_fraction (ht : 0 < t) :
    (exp t - 1) / gap (exp t - 1) ≤ √t := by
  have hy := SaddleReal.pos_y ht
  have hg := gap_pos hy
  have h := packet_one ht
  rw [SaddleReal.packet, le_div_iff₀ hy, one_mul] at h
  rw [Real.le_sqrt (by positivity) ht.le, div_pow, div_le_iff₀ (by positivity), gap_sq hy]
  nlinarith [mul_le_mul_of_nonneg_right h hy.le, mul_pos ht hy]
theorem root_estimate (ht : 0 < t) (h1 : t ≤ 1) :
    1/2 ≤ t * deriv u t / u t ∧ t * deriv u t / u t ≤ 1/2 + 3/2 * √t := by
  rw [root_identity ht]
  have hq := div_nonneg (SaddleReal.pos_y ht).le (gap_pos (SaddleReal.pos_y ht)).le
  have hp := packet_one ht
  have he := gap_fraction ht
  have hst : t ≤ √t := (Real.le_sqrt ht.le ht.le).mpr (by nlinarith)
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ SaddleReal.packet t by linarith) hq]
  · have h := mul_le_mul (SaddleFamily.packet_linear ht) he hq
      (show 0 ≤ 1+t by positivity)
    nlinarith [SaddleFamily.packet_linear ht,
      mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg t)]
theorem root_bigO :
    (fun t : ℝ => t * deriv u t / u t - 1/2) =O[𝓝[>] 0] Real.sqrt := by
  refine Asymptotics.isBigO_iff.mpr ⟨3/2, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
  obtain ⟨a,b⟩ := root_estimate ht (le_of_lt ht')
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr a),
    abs_of_nonneg (Real.sqrt_nonneg t)]
  linarith
theorem y_factor (ht : 0 < t) : exp t - 1 = u t ^ 2 * rho t := by
  have hp : u t * V (exp t - 1) = -(exp t - 1) :=
    (root_relations (SaddleReal.pos_y ht)).2.1
  have hu := u_pos ht
  rw [rho, pow_two, mul_assoc, mul_div_cancel₀ _ hu.ne', mul_neg, hp, neg_neg]
theorem cycle_factor (ht : 0 < t) {j : ℕ} (hj : j % 2 = 0) :
    cycle (exp t - 1) j = u t ^ j * (1 + rho t ^ j) := by
  have hy := SaddleReal.pos_y ht
  have h : rho t ^ 2 = (V (exp t - 1) / u t)^2 := by rw [rho,neg_div,neg_sq]
  rw [cycle_trace, trace_roots hy, show j = 2 * (j/2) by omega]
  change u t ^ (2*(j/2)) + V (exp t-1) ^ (2*(j/2)) = _
  rw [even_factor (u_pos ht) h, pow_mul (rho t)]
def correction (l : ℕ) (g : List ℕ) (q : ℝ) :=
  q^l * (g.map fun j => 1 + q^j).prod
theorem correction_cons (l j : ℕ) (g : List ℕ) (q : ℝ) :
    correction l (j::g) q = (1 + q^j) * correction l g q := by
  simp only [correction, List.map_cons, List.prod_cons]
  ring
theorem correction_pos (l : ℕ) (g : List ℕ) {q : ℝ} (hq : 0 < q) :
    0 < correction l g q := by
  induction g with
  | nil => simpa [correction] using pow_pos hq l
  | cons j g ih =>
    rw [correction_cons]
    exact mul_pos (by positivity) ih
theorem correction_mono (l : ℕ) (g : List ℕ) :
    MonotoneOn (correction l g) (Ioi (0 : ℝ)) := by
  intro q hq r hr h
  induction g with
  | nil => simpa [correction] using pow_le_pow_left₀ (le_of_lt hq) h l
  | cons j g ih =>
    rw [correction_cons, correction_cons]
    exact mul_le_mul (add_le_add_right (pow_le_pow_left₀ (le_of_lt hq) h j) 1) ih
      (correction_pos l g hq).le (add_nonneg zero_le_one (pow_nonneg (le_of_lt hr) j))
theorem family_factor (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g) (ht : 0 < t) :
    (exp t - 1)^l * coverProduct (exp t - 1) g =
      u t ^ (2*l + g.sum) * correction l g (rho t) := by
  induction g with
  | nil =>
    simp only [correction, List.map_nil, List.prod_nil, List.sum_nil, Nat.add_zero,
      coverProduct, mul_one]
    rw [y_factor ht, mul_pow, pow_mul]
  | cons j g ih =>
    have e := ih (fun k hk => hg k (List.mem_cons_of_mem j hk))
    change (exp t - 1)^l * (cycle (exp t-1) j * coverProduct (exp t-1) g) = _
    rw [cycle_factor ht (hg j List.mem_cons_self).1, mul_left_comm, e, correction_cons,
      List.sum_cons, show 2*l + (j + g.sum) = j + (2*l + g.sum) by omega, pow_add]
    ring
theorem field_difference (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    {n : ℕ} (hn : 2*l + g.sum = n) (z : ℝ) :
    SaddleFamily.field l g z - n * log (u (exp z)) =
      log (correction l g (rho (exp z))) := by
  have ht := exp_pos z
  unfold SaddleFamily.field
  dsimp only
  rw [family_factor l g hg ht, hn,
    Real.log_mul (pow_pos (u_pos ht) n).ne' (correction_pos l g (rho_bounds ht).1).ne',
    log_pow, add_sub_cancel_left]
theorem difference_anti (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    {n : ℕ} (hn : 2*l + g.sum = n) :
    Antitone (SaddleFamily.field l g - fun z => (n:ℝ) * log (u (exp z))) := by
  intro a b hab
  rw [Pi.sub_apply, Pi.sub_apply, field_difference l g hg hn, field_difference l g hg hn]
  have ha := (rho_bounds (exp_pos a)).1
  have hb := (rho_bounds (exp_pos b)).1
  exact log_le_log (correction_pos l g hb)
    (correction_mono l g hb ha (rho_strict.antitoneOn (exp_pos a) (exp_pos b)
      (exp_le_exp.mpr hab)))
theorem leading_deriv (n : ℕ) (z : ℝ) :
    HasDerivAt (fun x => (n:ℝ) * log (u (exp x)))
      (n * (exp z * deriv u (exp z) / u (exp z))) z := by
  have hu := (u_deriv (exp_pos z)).differentiableAt.hasDerivAt
  have h := (hu.comp z (hasDerivAt_exp z)).log (u_pos (exp_pos z)).ne'
  rw [mul_comm (exp z)]
  exact h.const_mul (n:ℝ)
theorem field_root_bound (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    {n : ℕ} (hn : 0 < n) (hn' : 2*l + g.sum = n) (ht : 0 < t) :
    deriv (SaddleFamily.field l g) (log t) / n ≤ t * deriv u t / u t := by
  have h := (difference_anti l g hg hn').deriv_nonpos (x := log t)
  have hf : DifferentiableAt ℝ (SaddleFamily.field l g) (log t) := by
    obtain ⟨P,_,_,_,e⟩ := SaddleFamily.data l g hg (by omega)
    rw [← e]
    exact (SaddleReal.psi_deriv P _).differentiableAt
  have d := leading_deriv n (log t)
  rw [deriv_sub hf d.differentiableAt, d.deriv, exp_log ht] at h
  rw [div_le_iff₀ (by positivity), mul_comm _ (n:ℝ)]
  exact sub_nonpos.mp h
theorem field_estimate (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    {n : ℕ} (hn : 0 < n) (hn' : 2*l + g.sum = n) (ht : 0 < t) (h1 : t ≤ 1) :
    1/2 ≤ deriv (SaddleFamily.field l g) (log t) / n ∧
    deriv (SaddleFamily.field l g) (log t) / n ≤ 1/2 + 3/2 * √t := by
  refine ⟨?_,(field_root_bound l g hg hn hn' ht).trans (root_estimate ht h1).2⟩
  have h := ((SaddleFamily.real_axis l g hg hn hn').2.2.2 (log t)).1
  rw [exp_log ht] at h
  rw [le_div_iff₀ (by positivity)]
  have e := mul_le_mul_of_nonneg_left (packet_one ht) (show 0 ≤ (n:ℝ) by positivity)
  linarith
theorem field_uniform :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (l : ℕ) (g : List ℕ), SaddleFamily.even g →
      ∀ n : ℕ, 0 < n → 2*l + g.sum = n →
      |deriv (SaddleFamily.field l g) (log t) / n - 1/2| ≤ 3/2 * √t := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
  intro l g hg n hn hn'
  obtain ⟨a,b⟩ := field_estimate l g hg hn hn' ht (le_of_lt ht')
  rw [abs_of_nonneg (sub_nonneg.mpr a)]
  linarith
theorem field_bigO (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    {n : ℕ} (hn : 0 < n) (hn' : 2*l + g.sum = n) :
    (fun t : ℝ => deriv (SaddleFamily.field l g) (log t) / n - 1/2)
      =O[𝓝[>] 0] Real.sqrt := by
  refine Asymptotics.isBigO_iff.mpr ⟨3/2, ?_⟩
  filter_upwards [field_uniform] with t h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t)]
  exact h l g hg n hn hn'
theorem saddle_floor (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    {n : ℕ} (hn : 0 < n) (hn' : 2*l + g.sum = n) {a z : ℝ}
    (ha : 1/2 < a) (hz : n * a ≤ deriv (SaddleFamily.field l g) z) :
    0 < min 1 (((2*a-1)/3)^2) ∧ min 1 (((2*a-1)/3)^2) ≤ exp z := by
  have ha' : 0 < (2*a-1)/3 := by linarith
  refine ⟨lt_min zero_lt_one (sq_pos_of_pos ha'),?_⟩
  by_cases h : exp z ≤ 1
  · have e := (field_estimate l g hg hn hn' (exp_pos z) h).2
    rw [log_exp] at e
    have d : a ≤ deriv (SaddleFamily.field l g) z / n := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact hz
    exact min_le_of_right_le ((Real.le_sqrt ha'.le (exp_pos z).le).mp (by linarith))
  · exact min_le_of_left_le (le_of_not_ge h)
end
end Coupon.RootSmall
namespace Coupon.PathSlope
open Filter Set Metric ConvexFamily
open scoped Topology
noncomputable section
theorem implicit (S : Set ℝ) (w : ℝ) (Z : ℝ → ℂ) (f D : ℂ → ℂ)
    (cz : ContinuousWithinAt Z S w) (df : DifferentiableAt ℂ f (Z w))
    (nz : deriv f (Z w) ≠ 0) (cd : ContinuousAt D (Z w))
    (eq : ∀ᶠ v in 𝓝[S] w, f (Z v) - f (Z w) = ((w:ℂ)-v)*D (Z v)) :
    HasDerivWithinAt Z (-D (Z w)/deriv f (Z w)) S w := by
  have base : Tendsto Z (𝓝[S] w) (𝓝 (Z w)) := cz
  have den := (continuousAt_dslope_same.mpr df).tendsto.comp base
  rw [dslope_same] at den
  have num := (cd.tendsto.comp base).neg
  have smaller := nhdsWithin_mono w (sdiff_subset : S \ {w} ⊆ S)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply ((num.div den nz).mono_left smaller).congr'
  filter_upwards [eq.filter_mono smaller,(den.eventually (isOpen_ne.mem_nhds nz)).filter_mono smaller,
    self_mem_nhdsWithin] with v hv hn hd
  have neq : (v:ℂ)-w ≠ 0 := by
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hd.2)
  have u := sub_smul_dslope f (Z w) (Z v)
  rw [smul_eq_mul,hv] at u
  change dslope f (Z w) (Z v) ≠ 0 at hn
  change -D (Z v)/dslope f (Z w) (Z v) = _
  rw [slope_def_module,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_sub]
  field_simp
  linear_combination -u
theorem real_path {n : ℕ} (P Q : Model n) (hn : 0 < n) (X : ℝ → ℝ) (m : ℝ)
    (eq : ∀ w ∈ Icc (0:ℝ) 1, mean w P Q (X w) = m) :
    ContinuousOn X (Icc (0:ℝ) 1) := by
  intro w hw
  have c (y : ℝ) : Continuous (fun v => mean v P Q y) := by
    unfold mean
    fun_prop
  refine Metric.continuousWithinAt_iff.mpr ?_
  intro ε he
  have s := mean_strict P Q hn hw
  have l : mean w P Q (X w-ε) < m := by rw [← eq w hw];exact s (by linarith)
  have u : m < mean w P Q (X w+ε) := by rw [← eq w hw];exact s (by linarith)
  have a := (c _).continuousAt.eventually (gt_mem_nhds l)
  have b := (c _).continuousAt.eventually (lt_mem_nhds u)
  obtain ⟨δ,p,q⟩ := Metric.eventually_nhds_iff.mp (a.and b)
  refine ⟨δ,p,?_⟩
  intro v hv h
  have f := (q h).1
  have g := (q h).2
  change mean v P Q (X w-ε) < m at f
  change m < mean v P Q (X w+ε) at g
  rw [← eq v hv] at f g
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith [(mean_strict P Q hn hv).lt_iff_lt.mp f],
    by linarith [(mean_strict P Q hn hv).lt_iff_lt.mp g]⟩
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
theorem paths {a : ℝ} (ha : 1/2 < a) :
    ∃ u c δ : ℝ, ∀ (n : ℕ), 0 < n → ∀ P Q : Model n, ∀ i : Ici a, Nonempty (Path P Q i u c δ) := by
  obtain ⟨u,c,δ,hu,hc,hd,hr,hs,H⟩ := ConvexFamily.uniform ha
  refine ⟨u,c,δ,?_⟩
  intro n hn P Q i
  choose! X Z h using H n hn P Q
  exact ⟨⟨hn,hu,hc,hd,hr,hs,X,Z,h⟩⟩
theorem data_point (hw : w ∈ Icc (0:ℝ) 1)
    (h : α ∈ ball (centers a i:ℂ) (δ*c/8)) :
    let z := p.Z w α
    z ∈ ball (p.X w i:ℂ) (δ/(4*size a i)) ∧
    deriv (L P Q w) z = (n:ℂ)*α ∧
    c*n*size a i/2 ≤ ‖deriv (deriv (L P Q w)) z‖ := by
  have hc := p.hc
  have hd := p.hd
  obtain ⟨s,_,_,_,_,g⟩ := (p.data w hw).2 i
  have H : 0 < size a i := by linarith
  obtain ⟨_,eq,_,bound,_,_,low,_⟩ := g α (ball_subset_ball
    (by linarith [show 0 < δ*c by positivity] : δ*c/8 ≤ δ*c/2) h)
  refine ⟨?_,eq,low.trans (Complex.re_le_norm _)⟩
  rw [mem_ball,dist_eq_norm] at h ⊢
  apply lt_of_le_of_lt bound
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_right h H]
theorem control (hw : w ∈ Icc (0:ℝ) 1) :
    Controlled (deriv (L P Q w)) (p.X w i)
      (deriv (deriv (L P Q w)) (p.X w i)) (δ/(2*size a i)) := by
  have hd := p.hd
  have hc := p.hc
  have hu := p.hu
  have hn := p.hn
  obtain ⟨s,l,b,_,x,_⟩ := (p.data w hw).2 i
  have h : 0 < size a i := by linarith
  have lo := (data_point p hw (mem_ball_self (show 0 < δ*c/8 by positivity))).2.2
  rw [x] at lo
  have hk := coef_pos hu 3
  have hz (z : ℂ) (v : z ∈ ball (p.X w i:ℂ) (δ/(2*size a i))) :
      ‖z-p.X w i‖ < 1/32 :=
    inner s hd p.hr (ball_subset_ball (by
      apply div_le_div_of_nonneg_left hd.le h
      linarith) v)
  have holom : DifferentiableOn ℂ (L P Q w) (ball (p.X w i:ℂ) (δ/(2*size a i))) := by
    apply (ConvexFamily.hol w (params_bounds P) (params_bounds Q) (p.X w i)).mono
    intro z v
    rw [mem_ball,dist_eq_norm]
    linarith [hz z v]
  have h1 := holom.deriv isOpen_ball
  apply controlled_of_second (L := coef u 3*n*size a i) (by positivity)
    h1 (h1.deriv isOpen_ball) _ (by positivity)
  · have h₁ : coef u 3*n*size a i * (δ/(2*size a i)) =
        coef u 3*δ*n/2 := by field_simp
    rw [h₁]
    linarith [mul_le_mul_of_nonneg_right p.hs (Nat.cast_nonneg (α:=ℝ) n),
      le_mul_of_one_le_right (show 0 ≤ c*n by positivity) s]
  · intro z v
    have l' := (le_mul_of_one_le_right hu.le s).trans l
    have b' : Real.exp (p.X w i) ≤ 2*size a i := b.trans (by unfold centers size;linarith)
    simpa only [L,iteratedDeriv_succ,iteratedDeriv_zero] using
      ConvexFamily.majorant hw hu l' b' (params_bounds P) (params_bounds Q)
        (by rw [params_length];omega : (params P).length ≤ n)
        (by rw [params_length];omega : (params Q).length ≤ n) (hz z v) 3
theorem shift {v : ℝ} {z : ℂ} {x : ℝ} (P Q : Model n) (hz : ‖z-x‖ < 1/16) :
    deriv (L P Q v) z - deriv (L P Q w) z = ((v:ℂ)-w)*D P Q z := by
  rw [L,L,first _ (params_bounds P) (params_bounds Q) hz,
    first _ (params_bounds P) (params_bounds Q) hz,D]
  push_cast
  ring
theorem local_small (hw : w ∈ Icc (0:ℝ) 1) (h : α ∈ ball (centers a i:ℂ) (δ*c/8)) :
    ‖p.Z w α - p.X w i‖ < 1/32 := by
  have s := ((p.data w hw).2 i).1
  exact inner s p.hd p.hr (ball_subset_ball (div_le_div_of_nonneg_left p.hd.le
    (by linarith) (by linarith)) (data_point p hw h).1)
theorem parameter (hw : w ∈ Icc (0:ℝ) 1) (h : α ∈ ball (centers a i:ℂ) (δ*c/8)) :
    ContinuousWithinAt (fun v => p.Z v α) (Icc (0:ℝ) 1) w := by
  have hn := p.hn
  have hc := p.hc
  have hd := p.hd
  have s := ((p.data w hw).2 i).1
  have pos : 0 < size a i := by linarith
  have cp := real_path P Q hn (fun v => p.X v i) (n * centers a i)
    (fun v hv => ((p.data v hv).2 i).2.2.2.1) w hw
  have cX : ContinuousWithinAt (fun v => (p.X v i:ℂ)) (Icc (0:ℝ) 1) w :=
    Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt cp
  obtain ⟨wz,we,_⟩ := data_point p hw h
  have near : ∀ᶠ v in 𝓝[Icc (0:ℝ) 1] w, p.Z w α ∈ ball (p.X v i:ℂ) (δ/(2*size a i)) := by
    have m : p.Z w α ∈ ball (p.X w i:ℂ) (δ/(2*size a i)) :=
      ball_subset_ball (div_le_div_of_nonneg_left hd.le (by positivity) (by linarith)) wz
    have u := cX.eventually (isOpen_ball.mem_nhds (mem_ball'.mpr (mem_ball.mp m)))
    filter_upwards [u] with v v'
    exact mem_ball'.mpr v'
  let K := c*n*size a i/4
  have k : 0 < K := by unfold K; positivity
  have vanish : Tendsto (fun v : ℝ => ‖((v:ℂ)-w)*D P Q (p.Z w α)‖/K)
      (𝓝[Icc (0:ℝ) 1] w) (𝓝 0) := by
    have cont : Continuous (fun v : ℝ => ‖((v:ℂ)-w)*D P Q (p.Z w α)‖/K) := by fun_prop
    simpa using (cont.continuousWithinAt (s := Icc (0:ℝ) 1) (x := w)).tendsto
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds vanish
    (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [near,self_mem_nhdsWithin] with v hv vI
  obtain ⟨vz,ve,_⟩ := data_point p vI h
  have l := (data_point p vI (mem_ball_self (show 0 < δ*c/8 by positivity))).2.2
  rw [((p.data v vI).2 i).2.2.2.2.1] at l
  have e := separation (control p vI) hv (ball_subset_ball
    (div_le_div_of_nonneg_left hd.le (by positivity) (by linarith)) vz)
  rw [ve,← we,shift (x:=p.X w i) P Q (by linarith [local_small p hw h])] at e
  rw [dist_eq_norm,norm_sub_rev,le_div_iff₀' k]
  exact (mul_le_mul_of_nonneg_right (show K ≤ _ by unfold K; linarith) (norm_nonneg _)).trans e
def speed {n : ℕ} (P Q : Model n) (w : ℝ) (z : ℂ) :=
  -D P Q z / deriv (deriv (L P Q w)) z
theorem velocity (hw : w ∈ Icc (0:ℝ) 1) (h : α ∈ ball (centers a i:ℂ) (δ*c/8)) :
    HasDerivWithinAt (fun v => p.Z v α) (speed P Q w (p.Z w α)) (Icc (0:ℝ) 1) w ∧
    ‖speed P Q w (p.Z w α)‖ ≤ 4*coef u 1 / c := by
  have hn := p.hn
  have hc := p.hc
  have hu := p.hu
  have hd := p.hd
  obtain ⟨s,l,b,_⟩ := (p.data w hw).2 i
  have pos : 0 < size a i := by linarith
  obtain ⟨m,y,q⟩ := data_point p hw h
  have hm := (control p hw) _ (ball_subset_ball (div_le_div_of_nonneg_left hd.le
    (by positivity) (by linarith)) m)
  have nz : 0 < ‖deriv (deriv (L P Q w)) (p.Z w α)‖ := lt_of_lt_of_le (by positivity) q
  have r := local_small p hw h
  have cD (R : Model n) : ContinuousAt (deriv (F (params R))) (p.Z w α) := by
    have t := (LogConjugate.hol _ (params_bounds R) (p.X w i)).deriv isOpen_ball
    exact (t.differentiableAt (isOpen_ball.mem_nhds
      (show p.Z w α ∈ ball (p.X w i:ℂ) (1/16) by rw [mem_ball,dist_eq_norm];linarith))).continuousAt
  constructor
  · apply implicit _ _ _ (deriv (L P Q w)) (D P Q) (parameter p hw h) hm.1
      (norm_pos_iff.mp nz) ((cD Q).sub (cD P))
    filter_upwards [self_mem_nhdsWithin] with v hv
    rw [y,← (data_point p hv h).2.1,shift (x:=p.X v i) P Q (by linarith [local_small p hv h])]
  · have bound (R : Model n) : ‖deriv (F (params R)) (p.Z w α)‖ ≤ coef u 1*n*size a i := by
      have lb := (le_mul_of_one_le_right hu.le s).trans l
      have ub : Real.exp (p.X w i) ≤ 2*size a i := b.trans (by unfold centers size;linarith)
      simpa only [iteratedDeriv_one] using UniformSaddle.majorant hu lb ub _ (params_bounds R)
        (by rw [params_length];omega : (params R).length ≤ n) r 1
    rw [speed,norm_div,norm_neg,div_le_div_iff₀ nz hc,D]
    have top := (norm_sub_le _ _).trans (add_le_add (bound Q) (bound P))
    linarith [mul_le_mul_of_nonneg_right top hc.le,
      mul_le_mul_of_nonneg_left q (coef_pos hu 1).le]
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
    Local (L P Q w) (p.Z w α) b (c/2) (coef u 3) (coef u 2) (n*size a i) := by
  have hn := p.hn
  have hu := p.hu
  have hc := p.hc
  have hd := p.hd
  have hk := coef_pos hu 3
  obtain ⟨s,l,r,_,_,g⟩ := (p.data w hw).2 i
  have pos : 0 < size a i := by linarith
  have e := (data_point p hw h).1
  obtain ⟨_,_,_,_,_,_,low,_,up⟩ := g α (ball_subset_ball
    (by linarith [show 0 < δ*c by positivity] : δ*c/8 ≤ δ*c/2) h)
  have small (z : ℂ) (hz : z ∈ ball (p.Z w α) (δ/(2*size a i))) :
      ‖z-p.X w i‖ < 1/32 := by
    apply inner s hd p.hr
    rw [mem_ball]
    apply lt_of_le_of_lt (dist_triangle _ (p.Z w α) _)
    apply lt_of_lt_of_le (add_lt_add (mem_ball.mp hz) (mem_ball.mp e))
    field_simp
    linarith
  have cut : b < δ/(2*size a i) :=
    bd.trans_lt (div_lt_div_of_pos_left hd (by positivity) (by linarith))
  refine ⟨by positivity,hk.le,by positivity,bp,?_,?_,?_,⟨_,cut,?_⟩,?_⟩
  · have d : b ≤ δ/4 := bd.trans (div_le_div_of_nonneg_left hd.le (by norm_num) (by linarith))
    linarith [mul_le_mul_of_nonneg_left d hk.le,p.hs]
  · unfold L
    linarith
  · simpa only [L,iteratedDeriv_succ,iteratedDeriv_zero,mul_assoc] using (up 2).1
  · apply (ConvexFamily.hol w (params_bounds P) (params_bounds Q) (p.X w i)).mono
    intro z hz
    rw [mem_ball,dist_eq_norm]
    linarith [small z hz]
  · intro z hz
    have lb := (le_mul_of_one_le_right hu.le s).trans l
    have ub : Real.exp (p.X w i) ≤ 2*size a i := r.trans (by unfold centers size;linarith)
    simpa only [L,iteratedDeriv_succ,iteratedDeriv_zero,mul_assoc] using
      ConvexFamily.majorant hw hu lb ub (params_bounds P) (params_bounds Q)
        (by rw [params_length];omega : (params P).length ≤ n)
        (by rw [params_length];omega : (params Q).length ≤ n)
        (small z (closedBall_subset_ball cut hz)) 3
variable {f : ℂ → ℂ} {z : ℂ} {b v M V R : ℝ}
theorem decay (p : Local f z b v M V R) (θ : ℝ) (h : |θ| ≤ b) :
    ‖Complex.exp (CubicTaylor.phase f z θ)‖ ≤ Real.exp (-(v*R)*θ^2/4) := by
  obtain ⟨r,hb,hf⟩ := p.domain
  apply LocalGaussian.perturbed_decay p.order.le p.lower _
    ((mul_le_mul_of_nonneg_left h p.third).trans p.small)
  apply CubicTaylor.arc_remainder hf (h.trans_lt hb)
  intro w hw
  apply p.bound
  rw [mem_closedBall,dist_eq_norm]
  have k := norm_sub_le_of_mem_segment hw
  rw [add_sub_cancel_left,CubicTaylor.norm_shift] at k
  exact k.trans h
theorem gaussian (p : Local f z b v M V R) :
    ‖localMass f z b - 1 / scale f z‖ ≤
      (16*M/(v^2*R))/(2*π) + 1/(π*b*v*R)*Real.exp (-(v*R)*b^2/2) := by
  obtain ⟨r,hb,hf⟩ := p.domain
  exact GaussianTail.central_arc hf p.positive p.third p.order p.length hb p.lower p.small p.bound
theorem square (p : Local f z b v M V R) : scale f z ≠ 0 ∧
    ‖(scale f z)^2‖ ≤ (2*π*V)*R := by
  have s : (scale f z)^2 = 2*(π:ℂ)*deriv (deriv f) z := ContourAnalytic.root_sq _
  have q := mul_pos p.positive p.order
  have d : deriv (deriv f) z ≠ 0 := by
    intro u
    have l := p.lower
    rw [u,Complex.zero_re] at l
    exact q.not_ge l
  refine ⟨fun h => ?_,?_⟩
  · rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at s
    exact (mul_ne_zero (by exact_mod_cast (show (2:ℝ)*π ≠ 0 by positivity)) d) s.symm
  · rw [s,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,Complex.norm_two]
    rw [mul_assoc (2*π)]
    exact mul_le_mul_of_nonneg_left p.upper (by positivity)
open RelativeError
def cost (C d v M V : ℝ) := total C v d v M * √(2*π*V)
theorem relative_mass {N H C d : ℝ}
    (p : Local f z b v M V (N*H)) (hn : 1 ≤ N) (hH : 0 < H)
    (hC : 0 ≤ C) (h : H ≤ 1+C*Real.log N) (hd : 0 < d) (hb : d/H ≤ b) (hp : 0 < V) :
    ‖localMass f z b * scale f z - 1‖ ≤ cost C d v M V / √(N*H) := by
  have hv := p.positive
  have hm := p.third
  have np := p.order
  have hδ := p.length
  apply RelativeError.relative (K:=total C v d v M) (V:=2*π*V) p.order
    (by unfold total budget; positivity) (by positivity) (square p).1 (square p).2
  have t := RelativeError.absolute hn hH hC h hv hd hv M
  refine (gaussian p).trans (le_trans ?_ t)
  refine le_add_of_nonneg_of_le (Real.exp_pos _).le (add_le_add le_rfl ?_)
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · apply one_div_le_one_div_of_le (by positivity)
    gcongr
  · apply Real.exp_le_exp.mpr
    have l := pow_le_pow_left₀ (by positivity : 0 ≤ d/H) hb 2
    linarith [mul_le_mul_of_nonneg_left l (mul_pos hv np).le]
theorem lower (p : Local f z b v M V R)
    (e : ‖localMass f z b * scale f z - 1‖ ≤ 1/2) :
    localMass f z b ≠ 0 ∧ ‖localMass f z b‖⁻¹ ≤ 2*√(2*π*V*R) := by
  have a := norm_sub_norm_le (1:ℂ) (localMass f z b * scale f z)
  rw [norm_one,norm_mul,norm_sub_rev] at a
  have h : 1 ≤ ‖localMass f z b‖ * (2*‖scale f z‖) := by linarith
  have ne : localMass f z b ≠ 0 := by
    intro hn
    rw [hn,norm_zero,zero_mul] at h
    norm_num at h
  have s := (square p).2
  rw [norm_pow,mul_assoc (2*π)] at s
  refine ⟨ne,(inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr ne)).mpr (h.trans ?_)⟩
  rw [mul_comm (2*_) ‖localMass f z b‖]
  gcongr
  rw [mul_assoc (2*π)]
  exact Real.le_sqrt_of_sq_le s
theorem nonzero {N H C d : ℝ}
    (p : Local f z b v M V (N*H)) (hn : 1 ≤ N) (hH : 1 ≤ H)
    (hC : 0 ≤ C) (h : H ≤ 1+C*Real.log N) (hd : 0 < d) (hb : d/H ≤ b) (hp : 0 < V)
    (hnn : 4*cost C d v M V ^ 2 < N) :
    ‖localMass f z b * scale f z - 1‖ < 1/2 := by
  apply (relative_mass p hn (by linarith) hC h hd hb hp).trans_lt
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr p.order)]
  nlinarith [Real.sq_sqrt p.order.le,Real.sqrt_nonneg (N*H),
    le_mul_of_one_le_right (show 0 ≤ N by linarith) hH]
def raw (f : ℂ → ℂ) (t z : ℂ) (θ : ℝ) :=
  Complex.exp (f (z+Complex.I*θ) - t*(z+Complex.I*θ))
def J (f : ℂ → ℂ) (t z : ℂ) (b : ℝ) :=
  (∫ θ : ℝ in -b..b, raw f t z θ) / (2*(π:ℂ))
theorem point (f : ℂ → ℂ) (z : ℂ) (θ : ℝ) :
    raw f (deriv f z) z θ =
      Complex.exp (f z - deriv f z*z) * Complex.exp (CubicTaylor.phase f z θ) := by
  rw [raw,CubicTaylor.phase,← Complex.exp_add]
  congr 1
  ring
theorem factor (f : ℂ → ℂ) (z : ℂ) (b : ℝ) :
    J f (deriv f z) z b = Complex.exp (f z - deriv f z*z) * localMass f z b := by
  simp_rw [J,point,localMass,intervalIntegral.integral_const_mul,mul_div_assoc]
theorem raw_nonzero (p : Local f z b v M V R)
    (e : ‖localMass f z b * scale f z - 1‖ ≤ 1/2) :
    J f (deriv f z) z b ≠ 0 := by
  rw [factor]
  exact mul_ne_zero (Complex.exp_ne_zero _) (lower p e).1
end
end Coupon.PathGaussian
namespace Coupon.PathBoundary
open Real Set Metric MeasureTheory PathGaussian
open scoped Interval Topology
noncomputable section
theorem width {N H δ K : ℝ} (h : 1 ≤ Real.log N) (hH : 1 ≤ H)
    (l : Real.log N ≤ K*H) (u : H ≤ 1+Real.log N) (hp : 0 < δ) (hk : 0 < K) :
    0 < δ/8/Real.log N ∧ δ/(8*K)/H ≤ δ/8/Real.log N ∧ δ/8/Real.log N ≤ δ/(4*H) := by
  have hl : 0 < Real.log N := by linarith
  have hh : 0 < H := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    linarith
def edge (f : ℂ → ℂ) (t z s : ℂ) (b : ℝ) :=
  s / Complex.I * ((raw f t z b - raw f t z (-b)) / (2*(π:ℂ))) / J f t z b
variable {f : ℂ → ℂ} {z : ℂ} {b v M V R : ℝ}
theorem cancel (f : ℂ → ℂ) (z s : ℂ) (b : ℝ) :
    edge f (deriv f z) z s b =
      s / Complex.I * ((Complex.exp (CubicTaylor.phase f z b) -
        Complex.exp (CubicTaylor.phase f z (-b))) / (2*(π:ℂ))) / localMass f z b := by
  rw [edge, point, point, factor, ← mul_sub, mul_div_assoc (Complex.exp _),
    mul_left_comm (s/Complex.I),mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
theorem bound (p : Local f z b v M V R) (s : ℂ)
    (e : ‖localMass f z b * scale f z - 1‖ ≤ 1/2) :
    ‖edge f (deriv f z) z s b‖ ≤
      ‖s‖ * (2*Real.exp (-(v*R)*b^2/4)/(2*π)) * (2*√(2*π*V*R)) := by
  have bp := p.length
  have hp := decay p b (by rw [abs_of_pos bp])
  have hm := decay p (-b) (by rw [abs_neg,abs_of_pos bp])
  rw [neg_sq] at hm
  rw [cancel,norm_div,norm_mul,norm_div, Complex.norm_I, div_one,norm_div,
    norm_mul, Complex.norm_real, Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_two,div_eq_mul_inv]
  refine mul_le_mul ?_ (lower p e).2 (by positivity) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (norm_sub_le _ _).trans (by linarith)
open RelativeError
def rate (N k : ℝ) := Real.exp (-(k*N/Real.log N))
theorem absorb {N H k : ℝ} (hn : 1 ≤ N) (hl : 1 ≤ Real.log N)
    (hh : 1 ≤ H) (h : H ≤ 1+Real.log N) (hk : 0 < k) :
    √(N*H)*Real.exp (-(k*N/H)) ≤ budget 1 (k/2) * rate N (k/4) := by
  have n : 0 < N := by linarith
  have l : 0 < Real.log N := by linarith
  have t : 0 < H := by linarith
  have y : 1 ≤ N*H := one_le_mul_of_one_le_of_one_le hn hh
  have a : √(N*H) ≤ N*H := by
    nlinarith [Real.sq_sqrt (show 0 ≤ N*H by positivity)]
  have q : Real.exp (-(k/2*N/H)) ≤ budget 1 (k/2)/(N*H) :=
    tail n t (by positivity) (log_bound hn zero_le_one (by simpa using h))
  have b : Real.exp (-(k/2*N/H)) ≤ rate N (k/4) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    field_simp
    linarith
  rw [show -(k*N/H) = -(k/2*N/H) + -(k/2*N/H) by ring,Real.exp_add,← mul_assoc]
  apply mul_le_mul _ b (by positivity) (by unfold budget; positivity)
  refine (mul_le_mul a q (by positivity) (by positivity)).trans_eq ?_
  field_simp
theorem shrink {N H d : ℝ} (hn : 1 ≤ N) (hl : 1 ≤ Real.log N)
    (hh : 1 ≤ H) (h : H ≤ 1+Real.log N) (hv : 0 < v) (hd : 0 < d) (hb : d/H ≤ b) :
    √(N*H)*Real.exp (-(v*(N*H))*b^2/4) ≤
      budget 1 (v*d^2/4/2) * rate N (v*d^2/4/4) := by
  have t : 0 < H := by linarith
  have n : 0 < N := by linarith
  apply le_trans _ (absorb hn hl hh h (show 0 < v*d^2/4 by positivity))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [show -(v*d^2/4*N/H) = -(v*(N*H))*(d/H)^2/4 by field_simp]
  linarith [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ d/H by positivity) hb 2) (show 0 ≤ v*(N*H) by positivity)]
def multiplier (v V d U : ℝ) :=
  U * (2/(2*π)) * (2*√(2*π*V)) * budget 1 (v*d^2/4/2)
theorem exponential_edge {N H d U : ℝ} (p : Local f z b v M V (N*H))
    (s : ℂ) (hs : ‖s‖ ≤ U) (hn : 1 ≤ N) (hl : 1 ≤ Real.log N)
    (hh : 1 ≤ H) (h : H ≤ 1+Real.log N) (hd : 0 < d) (hb : d/H ≤ b)
    (e : ‖localMass f z b * scale f z - 1‖ ≤ 1/2) (hV : 0 < V) :
    ‖edge f (deriv f z) z s b‖ ≤ multiplier v V d U * rate N (v*d^2/4/4) := by
  have hu := (norm_nonneg _).trans hs
  refine (bound p s e).trans ?_
  rw [Real.sqrt_mul (show 0 ≤ 2*π*V by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity))
    (by positivity)).trans ?_
  unfold multiplier
  have a := shrink hn hl hh h p.positive hd hb
  convert mul_le_mul_of_nonneg_left a
    (show 0 ≤ U * (2/(2*π)) * (2*√(2*π*V)) by positivity) using 1 <;> ring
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
      multiplier (c/2) (coef u 2) d (4*coef u 1/c) * rate n (c/2*d^2/4/4) := by
  have hd := p.hd
  have hn : (1:ℝ) ≤ n := by exact_mod_cast p.hn
  have hH := ((p.data w hw).2 i).1
  obtain ⟨bp,bl,bu⟩ := width hl hH l upper hd hk
  have m := PathGaussian.family p hw h bp bu
  have hv := coef_pos p.hu 2
  have e := nonzero m hn hH zero_le_one (by simpa using upper) (by positivity) bl hv hnn
  dsimp only
  rw [← (data_point p hw h).2.1]
  exact ⟨raw_nonzero m e.le, exponential_edge m _ (velocity p hw h).2 hn hl hH upper
    (by positivity) bl e.le hv⟩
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
    HasDerivAt (fun z => ∫ θ in a..b, F z θ) (∫ θ in a..b, D w θ) w := by
  obtain ⟨ρ,hρ,sub⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_Ioo.mem_nhds hw)
  have k : IsCompact (Icc (0:ℝ) 1 ×ˢ [[a,b]]) := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨C,hC⟩ := k.exists_bound_of_continuousOn hD
  have cF (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) : IntervalIntegrable (F z) volume a b :=
    (hF.uncurry_left z (Ioo_subset_Icc_self hz)).intervalIntegrable
  have cD : IntervalIntegrable (D w) volume a b := (hD.uncurry_left w (Ioo_subset_Icc_self hw)).intervalIntegrable
  apply intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => C) (F' := D) (closedBall_mem_nhds w hρ)
  · filter_upwards [isOpen_Ioo.mem_nhds hw] with z hz
    exact (intervalIntegrable_iff.mp (cF z hz)).aestronglyMeasurable
  · exact cF w hw
  · exact (intervalIntegrable_iff.mp cD).aestronglyMeasurable
  · exact Eventually.of_forall fun θ hθ z hz =>
      hC (z,θ) ⟨Ioo_subset_Icc_self (sub hz), uIoc_subset_uIcc hθ⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun θ hθ z hz => hd z (sub hz) θ (uIoc_subset_uIcc hθ)
def twist (f : ℂ → ℂ) (t z : ℂ) (θ : ℝ) :=
  raw f t z θ * ((deriv f (z+Complex.I*θ) - t)*Complex.I)
theorem angular (f : ℂ → ℂ) (t z : ℂ) (θ : ℝ)
    (h : DifferentiableAt ℂ f (z+Complex.I*θ)) :
    HasDerivAt (raw f t z) (twist f t z θ) θ := by
  have a : HasDerivAt (fun x : ℝ => z+Complex.I*x) Complex.I θ := by
    simpa using (((hasDerivAt_id' θ).ofReal_comp.const_mul Complex.I).const_add z)
  have d := ((h.hasDerivAt.comp θ a).sub (a.const_mul t)).cexp
  unfold twist raw
  convert d using 1
  · rfl
  simp only [Pi.sub_apply, Function.comp_apply, sub_mul]
open FamilyLog LogConjugate ConvexFamily UniformSaddle PathSlope
variable {n : ℕ} (P Q : Model n)
def gap (z : ℂ) := F (params Q) z - F (params P) z
def delta (t : ℂ) (Z S : ℝ → ℂ) (w θ : ℝ) :=
  raw (L P Q w) t (Z w) θ * gap P Q (Z w+Complex.I*θ) +
    S w / Complex.I * twist (L P Q w) t (Z w) θ
theorem parameter (t : ℂ) (Z S : ℝ → ℂ) (w θ x : ℝ)
    (p : HasDerivAt Z (S w) w) (small : ‖Z w+Complex.I*θ-x‖ < 1/16) :
    HasDerivAt (fun u => raw (L P Q u) t (Z u) θ) (delta P Q t Z S w θ) w := by
  have h := p.add_const (Complex.I*θ)
  have d (R : Model n) :=
    ((LogConjugate.hol _ (params_bounds R) x).differentiableAt (isOpen_ball.mem_nhds
      (show Z w+Complex.I*θ ∈ ball (x:ℂ) (1/16) by rwa [mem_ball,dist_eq_norm]))).hasDerivAt.comp w h
  have e := (((((hasDerivAt_id' w).const_sub 1).ofReal_comp).mul (d P)).add
    ((hasDerivAt_id' w).ofReal_comp.mul (d Q))).sub (h.const_mul t)
  unfold delta twist
  rw [show deriv (L P Q w) (Z w+Complex.I*θ) = _ from
    ConvexFamily.first w (params_bounds P) (params_bounds Q) small]
  unfold raw gap L blend
  convert e.cexp using 1
  · rfl
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply,Complex.ofReal_neg, Complex.ofReal_one]
  field_simp
  ring
theorem composed {E : Type} [TopologicalSpace E] {A : Set E} {z : E → ℂ}
    (R : Model n) (hz : ContinuousOn z A)
    (h : ∀ x ∈ A, ∃ r : ℝ, ‖z x - r‖ < 1/16) (j : ℕ) :
    ContinuousOn (fun x => iteratedDeriv j (F (params R)) (z x)) A := by
  intro x hx
  obtain ⟨r,l⟩ := h x hx
  have u (k : ℕ) : DifferentiableOn ℂ (iteratedDeriv k (F (params R))) (ball (r:ℂ) (1/16)) := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using LogConjugate.hol _ (params_bounds R) r
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv isOpen_ball
  exact ((u j).differentiableAt (isOpen_ball.mem_nhds
    (show z x ∈ ball (r:ℂ) (1/16) by rwa [mem_ball,dist_eq_norm]))).continuousAt.comp_continuousWithinAt
    (hz x hx)
theorem mixed {E : Type} [TopologicalSpace E] {A : Set E} {z : E → ℂ} {g : E → ℝ}
    (hz : ContinuousOn z A) (hg : ContinuousOn g A)
    (h : ∀ x ∈ A, ∃ r : ℝ, ‖z x - r‖ < 1/16) (j : ℕ) :
    ContinuousOn (fun x => iteratedDeriv j (L P Q (g x)) (z x)) A := by
  have a := (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub hg :
      ContinuousOn (fun x => (1:ℝ) - g x) A)).mul (composed P hz h j)
  have b := (Complex.continuous_ofReal.comp_continuousOn hg).mul (composed Q hz h j)
  refine (a.add b).congr ?_
  intro x hx
  obtain ⟨r,l⟩ := h x hx
  exact mix_deriv (g x) (params_bounds P) (params_bounds Q) l j
variable {P Q}
theorem velocity_cont {a u c δ : ℝ} {i : Ici a} (p : PathSlope.Path P Q i u c δ)
    {α : ℂ} (h : α ∈ ball (centers a i:ℂ) (δ*c/8)) :
    ContinuousOn (fun w => speed P Q w (p.Z w α)) (Icc (0:ℝ) 1) := by
  have z : ContinuousOn (fun w => p.Z w α) (Icc (0:ℝ) 1) :=
    fun _ hw => PathSlope.parameter p hw h
  have l : ∀ w ∈ Icc (0:ℝ) 1, ∃ x : ℝ, ‖p.Z w α - x‖ < 1/16 :=
    fun w hw => ⟨p.X w i,by linarith [local_small p hw h]⟩
  have t := mixed P Q z continuousOn_id l 2
  have d := (composed Q z l 1).sub (composed P z l 1)
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, id_eq] at d t
  apply d.neg.div t
  intro w hw
  have hn := p.hn
  have hc := p.hc
  have hs := ((p.data w hw).2 i).1
  have s : 0 < size a i := by linarith
  exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (data_point p hw h).2.2)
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
    ContinuousOn (Function.uncurry (delta P Q t Z S)) (box b) := by
  have proj : MapsTo Prod.fst (box b) (Icc (0:ℝ) 1) := fun _ hx => hx.1
  have j : ContinuousOn (path Z) (box b) :=
    (hz.comp continuous_fst.continuousOn proj).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp continuous_snd).continuousOn)
  have a := mixed P Q j continuous_fst.continuousOn h 0
  have g := (composed Q j h 0).sub (composed P j h 0)
  have m := mixed P Q j continuous_fst.continuousOn h 1
  simp only [iteratedDeriv_zero,iteratedDeriv_one] at a g m
  have r := (a.sub (continuousOn_const.mul j :
    ContinuousOn (fun x => t*path Z x) (box b))).cexp
  have y := r.mul ((m.sub (continuousOn_const (c:=t))).mul (continuousOn_const (c:=Complex.I)))
  have d := r.mul g
  exact ⟨r,d,y,d.add (((hs.comp continuous_fst.continuousOn proj).div_const Complex.I).mul y)⟩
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
      ((inserted f (gap P Q) t z b + edge f t z (S w) b) * J f t z b) w := by
  obtain ⟨r,d,y,m⟩ := joint P Q t hz hs h
  have hw' := Ioo_subset_Icc_self hw
  have da : ∀ u ∈ Ioo (0:ℝ) 1, ∀ θ ∈ [[-b,b]],
      HasDerivAt (fun v => values P Q t Z v θ) (delta P Q t Z S u θ) u := by
    intro u hu θ hθ
    obtain ⟨x,l⟩ := h (u,θ) ⟨Ioo_subset_Icc_self hu,hθ⟩
    exact parameter P Q t Z S u θ x (dz _ hu) l
  have di := (under r m da hw).2.div_const (2*(π:ℂ))
  have id : IntervalIntegrable (main P Q t Z w) volume (-b) b :=
    (d.uncurry_left w hw').intervalIntegrable
  have iy : IntervalIntegrable (twists P Q t Z w) volume (-b) b :=
    (y.uncurry_left w hw').intervalIntegrable
  have a : ∀ θ ∈ [[-b,b]], HasDerivAt (values P Q t Z w) (twists P Q t Z w θ) θ := by
    intro θ hθ
    obtain ⟨x,l⟩ := h (w,θ) ⟨hw',hθ⟩
    apply angular
    exact (ConvexFamily.hol w (params_bounds P) (params_bounds Q) x).differentiableAt
      (isOpen_ball.mem_nhds (show path Z (w,θ) ∈ ball (x:ℂ) (1/16) by rwa [mem_ball,dist_eq_norm]))
  have ae := intervalIntegral.integral_eq_sub_of_hasDerivAt a iy
  have de : delta P Q t Z S w = fun θ =>
      main P Q t Z w θ + S w / Complex.I * twists P Q t Z w θ := rfl
  rw [de,intervalIntegral.integral_add id (iy.const_mul _),
    intervalIntegral.integral_const_mul,ae] at di
  dsimp only
  unfold inserted edge
  rw [← add_div,div_mul_cancel₀ _ ne,← mul_div_assoc,← add_div]
  exact di
theorem arc {a u c δ : ℝ} {i : Ici a} (p : PathSlope.Path P Q i u c δ)
    {α : ℂ} (h : α ∈ ball (centers a i:ℂ) (δ*c/8)) (hb : 0 < b)
    (bd : b ≤ δ/(4*size a i)) :
    ∀ x ∈ box b, ∃ r : ℝ, ‖path (fun w => p.Z w α) x - r‖ < 1/16 := by
  rintro ⟨w,θ⟩ ⟨hw,hθ⟩
  have s := ((p.data w hw).2 i).1
  have q : δ/(4*size a i) ≤ 1/32 := by
    rw [div_le_iff₀ (show 0 < 4*size a i by linarith)]
    linarith [p.hr]
  change θ ∈ [[-b,b]] at hθ
  rw [uIcc_of_le (by linarith : -b ≤ b)] at hθ
  have o := (abs_le.mpr hθ).trans (bd.trans q)
  refine ⟨p.X w i,?_⟩
  change ‖p.Z w α + Complex.I*θ - p.X w i‖ < _
  rw [add_sub_right_comm]
  apply (norm_add_le _ _).trans_lt
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  linarith [local_small p hw h]
theorem actual {a u c δ : ℝ} {i : Ici a} (p : PathSlope.Path P Q i u c δ)
    {α : ℂ} (h : α ∈ ball (centers a i:ℂ) (δ*c/8)) (hb : 0 < b)
    (bd : b ≤ δ/(4*size a i)) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1)
    (ne : J (L P Q w) (n*α) (p.Z w α) b ≠ 0) :
    let z := p.Z w α
    let f := L P Q w
    let t := (n:ℂ)*α
    HasDerivAt (fun v => J (L P Q v) t (p.Z v α) b)
      ((inserted f (gap P Q) t z b + edge f t z (speed P Q w z) b) * J f t z b) w := by
  exact transport P Q _ (fun _ hv => PathSlope.parameter p hv h) (velocity_cont p h)
    (arc p h hb bd) (fun v hv => (velocity p (Ioo_subset_Icc_self hv) h).1.hasDerivAt
      (Icc_mem_nhds hv.1 hv.2)) hw ne
end
end Coupon.PathDerivative
namespace Coupon.PathLog
open Set Filter Metric MeasureTheory Real PathGaussian PathBoundary PathDerivative
open scoped Interval Topology
noncomputable section
theorem integral_cont {a b : ℝ} {F : ℝ → ℝ → ℂ}
    (hF : ContinuousOn (Function.uncurry F) (Icc (0:ℝ) 1 ×ˢ [[a,b]])) :
    ContinuousOn (fun w => ∫ θ in a..b, F w θ) (Icc (0:ℝ) 1) := by
  intro w hw
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn hF
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F:=F) (fun _ => C)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have q : IntervalIntegrable (F u) volume a b := (hF.uncurry_left u hu).intervalIntegrable
    exact (intervalIntegrable_iff.mp q).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact Eventually.of_forall fun θ hθ => hC (u,θ) ⟨hu,uIoc_subset_uIcc hθ⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun θ hθ => hF.uncurry_right θ (uIoc_subset_uIcc hθ) w hw
def logJ (f : ℂ → ℂ) (t z : ℂ) (b : ℝ) := f z - t*z + Complex.log (localMass f z b)
theorem branch {f : ℂ → ℂ} {z : ℂ} {b : ℝ}
    (h : ‖localMass f z b * scale f z - 1‖ < 1) :
    localMass f z b ∈ Complex.slitPlane :=
  ContourAnalytic.slit_of_relative (ContourAnalytic.root_nonneg _) h
theorem log_deriv {A B : ℝ → ℂ} {r a : ℂ} {w : ℝ}
    (ha : HasDerivAt A a w) (hb : HasDerivAt B (r*B w) w)
    (cut : B w / Complex.exp (A w) ∈ Complex.slitPlane) :
    HasDerivAt (fun v => A v + Complex.log (B v / Complex.exp (A v))) r w := by
  have h := ha.add ((Complex.hasDerivAt_log cut).comp w
    (hb.div ha.cexp (Complex.exp_ne_zero _)))
  have ne := (div_ne_zero_iff.mp (Complex.slitPlane_ne_zero cut)).1
  have ep := Complex.exp_ne_zero (A w)
  convert h using 1
  · rfl
  field_simp
  ring
theorem integrate (A B F G : ℝ → ℂ)
    (ca : ContinuousOn A (Icc (0:ℝ) 1)) (cb : ContinuousOn B (Icc (0:ℝ) 1))
    (cf : ContinuousOn F (Icc (0:ℝ) 1)) (cg : ContinuousOn G (Icc (0:ℝ) 1))
    (da : ∀ w ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ A w)
    (db : ∀ w ∈ Ioo (0:ℝ) 1, HasDerivAt B ((F w + G w)*B w) w)
    (cut : ∀ w ∈ Icc (0:ℝ) 1, B w / Complex.exp (A w) ∈ Complex.slitPlane) :
    A 1 + Complex.log (B 1 / Complex.exp (A 1)) -
      (A 0 + Complex.log (B 0 / Complex.exp (A 0))) =
        (∫ w in (0:ℝ)..1, F w) + ∫ w in (0:ℝ)..1, G w := by
  let L (w : ℝ) := A w + Complex.log (B w / Complex.exp (A w))
  have cc : ContinuousOn L (Icc (0:ℝ) 1) := by
    have cq : ContinuousOn (fun w => B w / Complex.exp (A w)) (Icc (0:ℝ) 1) :=
      cb.div ca.cexp (fun _ _ => Complex.exp_ne_zero _)
    have cl : ContinuousOn Complex.log Complex.slitPlane :=
      fun _ hv => (Complex.differentiableAt_log hv).continuousAt.continuousWithinAt
    exact ca.add (cl.comp cq cut)
  have df : ∀ w ∈ Ioo (0:ℝ) 1, HasDerivAt L (F w + G w) w :=
    fun w hw => log_deriv (da w hw).hasDerivAt (db w hw) (cut w (Ioo_subset_Icc_self hw))
  have hf : IntervalIntegrable F volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le zero_le_one]
  have hg : IntervalIntegrable G volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le zero_le_one]
  rw [← intervalIntegral.integral_add hf hg]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one cc df (hf.add hg)).symm
open UniformSaddle ConvexFamily PathSlope FamilyLog LogConjugate
variable {a u c δ b : ℝ} {n : ℕ} {P Q : Model n} {i : Ici a} {α : ℂ}
def phase (P Q : Model n) (t : ℂ) (Z : ℝ → ℂ) (w : ℝ) :=
  L P Q w (Z w) - t*Z w
theorem phase_diff (p : PathSlope.Path P Q i u c δ) (h : α ∈ ball (centers a i:ℂ) (δ*c/8))
    {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) (t : ℂ) :
    DifferentiableAt ℝ (phase P Q t (fun v => p.Z v α)) w := by
  have v := Ioo_subset_Icc_self hw
  have dz := ((velocity p v h).1.hasDerivAt (Icc_mem_nhds hw.1 hw.2)).differentiableAt
  have d (R : Model n) :=
    ((LogConjugate.hol _ (params_bounds R) (p.X w i)).differentiableAt (isOpen_ball.mem_nhds
      (show p.Z w α ∈ ball (p.X w i:ℂ) (1/16) by
        rw [mem_ball, dist_eq_norm]; linarith [local_small p v h]))).hasDerivAt.comp w dz.hasDerivAt
  exact (((((hasDerivAt_id' w).const_sub 1).ofReal_comp).mul (d P)).add
    ((hasDerivAt_id' w).ofReal_comp.mul (d Q))).differentiableAt.sub (dz.const_mul t)
def term (P Q : Model n) (t : ℂ) (Z : ℝ → ℂ) (b w : ℝ) :=
  inserted (L P Q w) (gap P Q) t (Z w) b
def moving (P Q : Model n) (t : ℂ) (Z : ℝ → ℂ) (b w : ℝ) :=
  edge (L P Q w) t (Z w) (speed P Q w (Z w)) b
theorem identity (p : PathSlope.Path P Q i u c δ) (h : α ∈ ball (centers a i:ℂ) (δ*c/8))
    (hb : 0 < b) (bd : b ≤ δ/(4*size a i))
    (err : ∀ w ∈ Icc (0:ℝ) 1,
      ‖localMass (L P Q w) (p.Z w α) b * scale (L P Q w) (p.Z w α) - 1‖ < 1) :
    let Z := fun w => p.Z w α
    let t := (n:ℂ)*α
    logJ (L P Q 1) t (Z 1) b - logJ (L P Q 0) t (Z 0) b =
      (∫ w in (0:ℝ)..1, term P Q t Z b w) + ∫ w in (0:ℝ)..1, moving P Q t Z b w := by
  let Z := fun w => p.Z w α
  let t := (n:ℂ)*α
  let A := phase P Q t Z
  let B := fun w => J (L P Q w) t (Z w) b
  have cz : ContinuousOn Z (Icc (0:ℝ) 1) := fun _ hv => PathSlope.parameter p hv h
  have cs := velocity_cont p h
  obtain ⟨r,d,_,_⟩ := joint P Q t cz cs (arc p h hb bd)
  have ca : ContinuousOn A (Icc (0:ℝ) 1) := by
    have sph : ∀ w ∈ Icc (0:ℝ) 1, ∃ x : ℝ, ‖Z w - x‖ < 1/16 :=
      fun w hw => ⟨p.X w i,by unfold Z; linarith [local_small p hw h]⟩
    have q := mixed P Q cz continuousOn_id sph 0
    simp only [iteratedDeriv_zero, id_eq] at q
    exact q.sub (continuousOn_const.mul cz)
  have cb : ContinuousOn B (Icc (0:ℝ) 1) := (integral_cont r).div_const _
  have eq (w : ℝ) (hw : w ∈ Icc (0:ℝ) 1) :
      B w / Complex.exp (A w) = localMass (L P Q w) (Z w) b := by
    have sad : deriv (L P Q w) (Z w) = t := (data_point p hw h).2.1
    dsimp only [B,A,phase]
    rw [← sad,factor,mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  have cut (w : ℝ) (hw : w ∈ Icc (0:ℝ) 1) :
      B w / Complex.exp (A w) ∈ Complex.slitPlane := by
    rw [eq w hw]
    exact branch (err w hw)
  have ne (w : ℝ) (hw : w ∈ Icc (0:ℝ) 1) : B w ≠ 0 :=
    (div_ne_zero_iff.mp (Complex.slitPlane_ne_zero (cut w hw))).1
  have cf : ContinuousOn (term P Q t Z b) (Icc (0:ℝ) 1) :=
    ((integral_cont d).div_const (2*(π:ℂ))).div cb ne
  have cg : ContinuousOn (moving P Q t Z b) (Icc (0:ℝ) 1) := by
    have l := r.uncurry_right (-b) left_mem_uIcc
    have m := r.uncurry_right b right_mem_uIcc
    exact ((cs.div_const Complex.I).mul ((m.sub l).div_const (2*(π:ℂ)))).div cb ne
  have ti := integrate A B _ _ ca cb cf cg (fun _ hw => phase_diff p h hw t)
    (fun _ hw => actual p h hb bd hw (ne _ (Ioo_subset_Icc_self hw))) cut
  rw [eq 1 (right_mem_Icc.mpr zero_le_one),eq 0 (left_mem_Icc.mpr zero_le_one)] at ti
  exact ti
theorem unit_bound (F : ℝ → ℂ) {C : ℝ} (h : ∀ w ∈ Icc (0:ℝ) 1, ‖F w‖ ≤ C) :
    ‖∫ w in (0:ℝ)..1, F w‖ ≤ C := by
  have a := intervalIntegral.norm_integral_le_of_norm_le_const (f:=F) (a:=0) (b:=1) (C:=C)
    (fun w hw => h w (by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc hw))
  simpa using a
theorem estimate {K : ℝ}
    (p : PathSlope.Path P Q i u c δ) (h : α ∈ ball (centers a i:ℂ) (δ*c/8))
    (hl : 1 ≤ Real.log n) (l : Real.log n ≤ K*size a i)
    (upper : size a i ≤ 1+Real.log n) (hk : 0 < K)
    (hnn : 4*cost 1 (δ/(8*K)) (c/2) (coef u 3) (coef u 2) ^ 2 < n) :
    let Z := fun w => p.Z w α
    let t := (n:ℂ)*α
    let B := δ/8/Real.log n
    let d := δ/(8*K)
    ‖logJ (L P Q 1) t (Z 1) B - logJ (L P Q 0) t (Z 0) B -
      (∫ w in (0:ℝ)..1, term P Q t Z B w)‖ ≤
        multiplier (c/2) (coef u 2) d (4*coef u 1/c) * rate n (c/2*d^2/4/4) := by
  have hd := p.hd
  have hn : (1:ℝ) ≤ n := by exact_mod_cast p.hn
  have hH := ((p.data 0 (left_mem_Icc.mpr zero_le_one)).2 i).1
  obtain ⟨bp,bl,bu⟩ := width hl hH l upper hd hk
  have id := identity p h bp bu (fun w hw =>
    (nonzero (PathGaussian.family p hw h bp bu) hn hH zero_le_one
      (by simpa using upper) (by positivity) bl (coef_pos p.hu 2) hnn).trans (by norm_num))
  dsimp only at id ⊢
  rw [id,add_sub_cancel_left]
  exact unit_bound _ fun w hw => (movement p hw h hl l upper hk hnn).2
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
    inserted f G (deriv f z) z b = avg f G z b := by
  simp_rw [inserted,point,factor,avg,weight,eval,mul_assoc,intervalIntegral.integral_const_mul]
  rw [mul_div_assoc (Complex.exp _),mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
variable {f G : ℂ → ℂ} {z : ℂ} {b v M V R : ℝ}
theorem integrable (p : Local f z b v M V R) :
    IntervalIntegrable (weight f z) volume (-b) b := by
  obtain ⟨r,br,hf⟩ := p.domain
  apply ContinuousOn.intervalIntegrable
  have hp := p.length
  rw [uIcc_of_le (by linarith : -b ≤ b)]
  have hj : Continuous (fun θ : ℝ => z+Complex.I*θ) := by fun_prop
  have h : MapsTo (fun θ : ℝ => z+Complex.I*θ) (Icc (-b) b) (ball z r) := by
    intro θ ht
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs]
    exact (abs_le.mpr ht).trans_lt br
  have t := hf.continuousOn.comp hj.continuousOn h
  unfold weight CubicTaylor.phase
  apply ContinuousOn.cexp
  exact (t.sub continuousOn_const).sub (by fun_prop)
theorem mass {F : ℝ → ℂ} {A r : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ A) (hr : 0 < r)
    (h : ∀ θ : ℝ, |θ| ≤ b → ‖F θ‖ ≤ A*exp (-r*θ^2)) :
    ‖(∫ θ in -b..b, F θ) / (2*(π:ℂ))‖ ≤ (A*√(π/r))/(2*π) := by
  rw [norm_div,norm_mul,Complex.norm_two,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hπ : -b ≤ b := by linarith
  apply (intervalIntegral.norm_integral_le_integral_norm hπ).trans
  rw [intervalIntegral.integral_of_le hπ]
  have hg := (integrable_exp_neg_mul_sq hr).const_mul A
  apply le_trans (b := ∫ θ in Ioc (-b) b, A * exp (-r*θ^2))
  · apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hg.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact h θ (abs_le.mpr ⟨hθ.1.le,hθ.2⟩)
  · apply (setIntegral_le_integral hg (Filter.Eventually.of_forall fun θ =>
      mul_nonneg ha (exp_pos _).le)).trans_eq
    rw [integral_const_mul,integral_gaussian]
def gain (v V : ℝ) := √(π/(v/8)*(2*π*V))/π
theorem gain_pos (hv : 0 < v) (hp : 0 < V) : 0 < gain v V := by unfold gain; positivity
theorem normalized (p : Local f z b v M V R)
    (e : ‖localMass f z b * scale f z - 1‖ ≤ 1/2)
    {F : ℝ → ℂ} {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ θ : ℝ, |θ| ≤ b → ‖F θ‖ ≤ A*exp (-(v/8*R)*θ^2)) :
    ‖((∫ θ in -b..b, F θ) / (2*(π:ℂ))) / localMass f z b‖ ≤ A*gain v V := by
  have hv := p.positive
  have hr := p.order
  rw [norm_div,div_eq_mul_inv]
  apply (mul_le_mul (mass p.length.le ha (by positivity) h) (lower p e).2
    (by positivity) (by positivity)).trans_eq
  have k : √(π/(v/8*R))*√(2*π*V*R) = √(π/(v/8)*(2*π*V)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  unfold gain
  rw [← k]
  ring
theorem bounded (p : Local f z b v M V R)
    (e : ‖localMass f z b * scale f z - 1‖ ≤ 1/2)
    {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ θ : ℝ, |θ| ≤ b → ‖eval G z θ‖ ≤ A) :
    ‖avg f G z b‖ ≤ A*gain v V := by
  apply normalized p e ha
  intro θ hθ
  rw [norm_mul,mul_comm]
  refine mul_le_mul (h θ hθ) ((decay p θ hθ).trans ?_) (norm_nonneg _) ha
  rw [Real.exp_le_exp]
  linarith [mul_nonneg (mul_pos p.positive p.order).le (sq_nonneg θ)]
theorem subtract (p : Local f z b v M V R)
    (e : ‖localMass f z b * scale f z - 1‖ ≤ 1/2) (s : ℂ)
    (h : ContinuousOn (eval G z) [[-b,b]]) :
    s*avg f G z b - 1 =
      ((∫ θ in -b..b, weight f z θ * (s*eval G z θ-1)) / (2*(π:ℂ))) / localMass f z b := by
  have it := integrable p
  have l : ∀ θ, weight f z θ * (s*eval G z θ-1) =
      s*(weight f z θ * eval G z θ)-weight f z θ := fun _ => by ring
  simp_rw [l]
  rw [intervalIntegral.integral_sub ((it.mul_continuousOn h).const_mul s) it,
    intervalIntegral.integral_const_mul,sub_div,sub_div,mul_div_assoc,
    mul_div_assoc]
  have q : (∫ θ in -b..b, weight f z θ) / (2*(π:ℂ)) = localMass f z b := rfl
  rw [q, div_self (lower p e).1]
  rfl
theorem split {s : ℂ} {A r η : ℝ} (p : Local f z b v M V R)
    (ha : 0 ≤ A) (he : 0 ≤ η) (hr : 0 ≤ r)
    (h : ∀ θ : ℝ, |θ| ≤ b → ‖s*eval G z θ-1‖ ≤ A)
    (m : ∀ θ : ℝ, |θ| ≤ b → |θ| ≤ r → ‖s*eval G z θ-1‖ ≤ η)
    {θ : ℝ} (ht : |θ| ≤ b) :
    ‖weight f z θ*(s*eval G z θ-1)‖ ≤
      (η + A*exp (-(v/8*R)*r^2))*exp (-(v/8*R)*θ^2) := by
  rw [norm_mul,mul_comm]
  have hp := p.positive
  have hR := p.order
  have d := decay p θ ht
  rw [show -(v*R)*θ^2/4 = -(v/8*R)*θ^2 + -(v/8*R)*θ^2 by ring,Real.exp_add] at d
  by_cases q : |θ| ≤ r
  · refine mul_le_mul ((m θ ht q).trans (le_add_of_nonneg_right (by positivity)))
      (d.trans ?_) (norm_nonneg _) (by positivity)
    exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by apply neg_nonpos.mpr; positivity) (sq_nonneg θ)))
  · have t := pow_le_pow_left₀ hr (le_of_not_ge q) 2
    rw [sq_abs] at t
    have x := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left t
      (show -(v/8*R) ≤ 0 by apply neg_nonpos.mpr; positivity))
    apply (mul_le_mul (h θ ht) d (norm_nonneg _) ha).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left x ha).trans (le_add_of_nonneg_left he)) (by positivity)
theorem uniform {s : ℂ} {A r η : ℝ} (p : Local f z b v M V R)
    (e : ‖localMass f z b * scale f z - 1‖ ≤ 1/2)
    (hg : ContinuousOn (eval G z) [[-b,b]])
    (ha : 0 ≤ A) (he : 0 ≤ η) (hr : 0 ≤ r)
    (h : ∀ θ : ℝ, |θ| ≤ b → ‖s*eval G z θ-1‖ ≤ A)
    (m : ∀ θ : ℝ, |θ| ≤ b → |θ| ≤ r → ‖s*eval G z θ-1‖ ≤ η) :
    ‖s*avg f G z b - 1‖ ≤ (η + A*exp (-(v/8*R)*r^2))*gain v V := by
  rw [subtract p e s hg]
  apply normalized p e (by positivity)
  exact fun θ ht => split p ha he hr h m ht
end
end Coupon.PathAverage
namespace Coupon.PathGap
open Real Set Metric ConvexFamily RemoteRoots FamilyLog LogConjugate PathDerivative
noncomputable section
def atom (j : ℕ) (z : ℂ) :=
  Complex.log (1+ratio (Complex.exp z)^j)
def sum (g : List ℕ) (z : ℂ) := (g.map fun j => atom j z).sum
theorem real_sum (g : List ℕ) (x : ℝ) :
    sum g x = (log (RootSmall.correction 0 g (RootSmall.rho (exp x))):ℂ) := by
  have hp := (RootSmall.rho_bounds (Real.exp_pos x)).1
  induction g with
  | nil => simp [sum,RootSmall.correction]
  | cons j g ih =>
    rw [show sum (j::g) x = atom j x + sum g x by simp [sum],ih,RootSmall.correction_cons,
      Real.log_mul (by positivity) (RootSmall.correction_pos _ _ hp).ne', Complex.ofReal_add]
    congr 1
    unfold atom
    rw [← Complex.ofReal_exp,(RemoteRoots.real_axis (Real.exp_pos x)).2.2,
      Complex.ofReal_log (by positivity)]
    simp [RootSmall.rho,RootSmall.u]
variable {n : ℕ} (P Q : Model n)
theorem on_real (hP : P.l = 0) (hQ : Q.l = 0) (x : ℝ) :
    gap P Q x = sum Q.g x - sum P.g x := by
  have r (R : Model n) (hr : R.l = 0) :
      sum R.g x = F (params R) x - ((n:ℝ) * log (RootSmall.u (exp x)):ℝ) := by
    have t := RootSmall.field_difference R.l R.g R.even R.size_eq x
    rw [real_sum,← hr,← t,real_value,Complex.ofReal_sub]
    rfl
  rw [r Q hQ,r P hP,gap]
  ring
theorem ratio_small {t : ℂ} (ht : 12 ≤ t.re) :
    ‖ratio t‖ ≤ 2 * exp (-t.re) ∧ ‖ratio t‖ ≤ 1/2 := by
  have d : exp (-t.re) ≤ 1/24 := by
    have g := Real.add_one_le_exp (t.re/2)
    have a : 24 ≤ exp t.re := by
      rw [show t.re = t.re/2+t.re/2 by ring,Real.exp_add]
      nlinarith
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) a
  have r := (RemoteRoots.asymptotic (by linarith : 3 ≤ t.re)).2.2
  have c := norm_sub_norm_le (ratio t / Complex.exp (-t)) 1
  rw [norm_one,norm_div,Complex.norm_exp,Complex.neg_re] at c
  have b : ‖ratio t‖ ≤ 2 * exp (-t.re) :=
    (div_le_iff₀ (Real.exp_pos _)).mp (by linarith)
  exact ⟨b,by linarith⟩
theorem slit {q : ℂ} (h : ‖q‖ ≤ 1/2) (j : ℕ) :
    1+q^j ∈ Complex.slitPlane := by
  by_cases hj : j = 0
  · subst j
    left
    norm_num
  left
  have u := (pow_le_of_le_one (norm_nonneg q) (by linarith : ‖q‖ ≤ 1) hj).trans h
  rw [← norm_pow] at u
  rw [Complex.add_re,Complex.one_re]
  linarith [(abs_le.mp (Complex.abs_re_le_norm (q^j))).1]
theorem smooth {z : ℂ} (h : 12 ≤ (Complex.exp z).re) (j : ℕ) :
    AnalyticAt ℂ (atom j) z := by
  have d := (RemoteRoots.analytic (by linarith : 3 ≤ (Complex.exp z).re)).2.2
  have e : AnalyticAt ℂ (fun w => 1+ratio (Complex.exp w)^j) z :=
    analyticAt_const.add ((d.comp (show AnalyticAt ℂ Complex.exp z by fun_prop)).pow _)
  have l : DifferentiableOn ℂ Complex.log Complex.slitPlane := fun _ hv =>
    (Complex.differentiableAt_log hv).differentiableWithinAt
  exact ((l.analyticOnNhd Complex.isOpen_slitPlane) _ (slit (ratio_small h).2 j)).comp (f := fun w => 1+ratio (Complex.exp w)^j) e
theorem analytic {z : ℂ} (h : 12 ≤ (Complex.exp z).re) (g : List ℕ) :
    AnalyticAt ℂ (sum g) z := by
  induction g with
  | nil => unfold sum; simp only [List.map_nil,List.sum_nil]; exact analyticAt_const
  | cons j g ih =>
    rw [show sum (j::g) = fun w => atom j w + sum g w by ext w; simp [sum]]
    exact (smooth h j).add ih
theorem extension (hP : P.l = 0) (hQ : Q.l = 0) {x : ℝ} (h : 16 ≤ exp x) :
    EqOn (gap P Q) (fun z => sum Q.g z - sum P.g z) (ball (x:ℂ) (1/16)) := by
  have a (R : Model n) := (LogConjugate.hol _ (params_bounds R) x).analyticOnNhd isOpen_ball
  have b : AnalyticOnNhd ℂ (fun z => sum Q.g z - sum P.g z) (ball (x:ℂ) (1/16)) := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have l : 12 ≤ (Complex.exp z).re := by linarith [(AtomStrip.exp_parts x z hz).1]
    exact (analytic l _).sub (analytic l _)
  have c : AnalyticOnNhd ℂ (gap P Q) (ball (x:ℂ) (1/16)) :=
    fun z hz => (a Q z hz).sub (a P z hz)
  apply c.eqOn_of_preconnected_of_mem_closure b (convex_ball _ _).isPreconnected
    (mem_ball_self (by norm_num))
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨((x+ε/2 : ℝ):ℂ), ⟨on_real P Q hP hQ _, ?_⟩, ?_⟩
  · rw [mem_singleton_iff]
    exact_mod_cast (by linarith : x+ε/2 ≠ x)
  · rw [dist_eq_norm,← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,abs_lt]
    constructor <;> linarith
open PathSlope UniformSaddle
open scoped Interval
theorem actual {a u c δ : ℝ} {i : Ici a} (p : PathSlope.Path P Q i u c δ)
    (hP : P.l = 0) (hQ : Q.l = 0) {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1)
    {α : ℂ} (h : α ∈ ball (centers a i:ℂ) (δ*c/8)) (ht : 16 ≤ u*size a i)
    {b : ℝ} (hb : 0 < b) (bd : b ≤ δ/(4*size a i)) {θ : ℝ} (hθ : θ ∈ [[-b,b]]) :
    let z := p.Z w α + Complex.I*θ
    gap P Q z = sum Q.g z - sum P.g z ∧ 12 ≤ (Complex.exp z).re := by
  have hs := ((p.data w hw).2 i).1
  have hx := ht.trans ((p.data w hw).2 i).2.1
  have q : δ/(4*size a i) ≤ 1/32 := by
    rw [div_le_iff₀ (show 0 < 4*size a i by linarith)]
    linarith [p.hr]
  rw [uIcc_of_le (by linarith : -b ≤ b)] at hθ
  have l : ‖p.Z w α + Complex.I*θ - p.X w i‖ < 1/16 := by
    rw [add_sub_right_comm]
    apply (norm_add_le _ _).trans_lt
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    linarith [local_small p hw h,abs_le.mpr hθ]
  exact ⟨extension P Q hP hQ hx (show p.Z w α + Complex.I*θ ∈ ball (p.X w i:ℂ) (1/16) by
    rwa [mem_ball,dist_eq_norm]),by linarith [(AtomStrip.exp_parts _ _ l).1]⟩
def last (g : List ℕ) (k : ℕ) := g.filter fun j => k ≤ j
theorem split (g : List ℕ) (k : ℕ) (f : ℕ → ℂ) :
    ((last g k).map f).sum = (g.count k:ℂ)*f k + ((last g (k+1)).map f).sum := by
  induction g with
  | nil => simp [last]
  | cons j g ih =>
    by_cases e : j = k
    · subst j
      simp [last] at ih ⊢
      rw [ih]
      ring
    by_cases hj : k ≤ j
    · have hi : k < j := by omega
      simp [last,hj,hi,e] at ih ⊢
      rw [ih]
      ring
    · have hi : ¬ k < j := by omega
      simpa [last,hj,hi,e] using ih
theorem even_step (g : List ℕ) (k : ℕ) (f : ℕ → ℂ) (hk : k%2=0) (hg : SaddleFamily.even g) :
    ((last g k).map f).sum = (g.count k:ℂ)*f k + ((last g (k+2)).map f).sum := by
  have q : k+1 ∉ g := fun h => by have := hg _ h; omega
  rw [split g k,split g (k+1),List.count_eq_zero.mpr q]
  simp
def mult (A B : List ℕ) (j : ℕ) := (A.count j:ℂ) - B.count j
theorem before (A B : List ℕ) (k : ℕ) (f : ℕ → ℂ) (h : ∀ j < k, A.count j = B.count j) :
    (A.map f).sum - (B.map f).sum =
      ((last A k).map f).sum - ((last B k).map f).sum := by
  induction k with
  | zero => simp [last]
  | succ k ih =>
    rw [ih (fun j hj => h _ (by omega)), split A k, split B k, h k (by omega),add_sub_add_left_eq_sub]
theorem partition (A B : List ℕ) (k r : ℕ) (f : ℕ → ℂ)
    (hk : k%2 = 0) (ha : SaddleFamily.even A) (hb : SaddleFamily.even B)
    (h : ∀ j < k, A.count j = B.count j) :
    (A.map f).sum - (B.map f).sum =
      (∑ s ∈ Finset.range r, mult A B (k+2*s) * f (k+2*s)) +
      (((last A (k+2*r)).map f).sum - ((last B (k+2*r)).map f).sum) := by
  induction r with
  | zero => simpa using before A B k f h
  | succ r ih =>
    rw [ih,even_step A _ f (by omega) ha, even_step B _ f (by omega) hb,Finset.sum_range_succ,
      show k+2*(r+1) = k+2*r+2 by omega,mult]
    ring
theorem expansion (hP : P.l = 0) (hQ : Q.l = 0) {x : ℝ} (h : 16 ≤ exp x)
    {z : ℂ} (hz : z ∈ ball (x:ℂ) (1/16)) (k r : ℕ) (hk : k%2=0)
    (head : ∀ j < k, Q.g.count j = P.g.count j) :
    gap P Q z = (∑ s ∈ Finset.range (r+1), mult Q.g P.g (k+2*s) * atom (k+2*s) z) +
      (sum (last Q.g (k+2*(r+1))) z - sum (last P.g (k+2*(r+1))) z) := by
  rw [extension P Q hP hQ h hz]
  exact partition Q.g P.g k (r+1) (fun j => atom j z) hk Q.even P.even head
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
    ‖ratio t * Complex.exp α - 1‖ ≤ 6*D*size α.re + 2*‖t-α‖ := by
  have r := (Complex.abs_re_le_norm _).trans ht
  rw [Complex.sub_re] at r
  have s : 12 ≤ t.re := by linarith [(abs_le.mp r).1]
  have k : exp (-t.re) ≤ exp 1 * exp (-α.re) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    linarith [(abs_le.mp r).1]
  have small := (ratio_small s).1.trans (mul_le_mul_of_nonneg_left k (by norm_num))
  rw [← mul_assoc] at small
  have l : ‖ratio t‖ ≤ size α.re := small
  refine ⟨l, ?_, ?_, ?_⟩
  · unfold size D
    rw [mul_assoc,← exp_add, show 1 + -α.re = -(α.re-1) by ring,Real.exp_neg,
      ← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith [Real.add_one_le_exp (α.re-1)]
  · rw [norm_mul,Complex.norm_exp]
    apply (mul_le_mul_of_nonneg_right l (exp_pos _).le).trans_eq
    rw [size,mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]
  · have b : ratio t * Complex.exp α - 1 =
        (ratio t / Complex.exp (-t) - 1)*Complex.exp (α-t) +
          (Complex.exp (α-t) - 1) := by
      rw [Complex.exp_sub,Complex.exp_neg]
      have := Complex.exp_ne_zero t
      field_simp
      ring
    rw [b]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [norm_mul,Complex.norm_exp,Complex.sub_re]
      have a := (asymptotic (show 3 ≤ t.re by linarith)).2.2
      have e := exp_le_exp.mpr (by linarith [(abs_le.mp r).1] : α.re-t.re ≤ 1)
      apply (mul_le_mul a e (by positivity) (by positivity)).trans
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k
        (by norm_num : (0:ℝ) ≤ 24)) (exp_pos _).le).trans_eq
      unfold size D
      ring
    · rw [norm_sub_rev t α]
      exact Complex.norm_exp_sub_one_le (by rwa [norm_sub_rev])
theorem power (j : ℕ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ u : ℂ, ‖u‖ ≤ D → ‖u^j-1‖ ≤ L * ‖u-1‖ := by
  induction j with
  | zero => exact ⟨1,le_rfl,by simp⟩
  | succ j ih =>
    obtain ⟨L,h,m⟩ := ih
    have d : 0 < D := by unfold D; positivity
    refine ⟨L*D+1,by nlinarith,?_⟩
    intro u hu
    rw [pow_succ,show u^j*u-1=(u^j-1)*u+(u-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    linarith [mul_le_mul (m u hu) hu (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))]
theorem linear {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖Complex.log (1+z) - z‖ ≤ 2 * ‖z‖^2 ∧ ‖Complex.log (1+z)‖ ≤ 2*‖z‖ := by
  let f (w : ℂ) := Complex.log (1+w) - w
  have d (w : ℂ) (h : w ∈ closedBall (0:ℂ) ‖z‖) :
      HasDerivWithinAt f ((1+w)⁻¹-1) (closedBall (0:ℂ) ‖z‖) w := by
    have hw : ‖w‖ ≤ ‖z‖ := by simpa using mem_closedBall.mp h
    have l : 1+w ∈ Complex.slitPlane := by simpa using slit (hw.trans hz) 1
    have a := (Complex.hasDerivAt_log l).comp w ((hasDerivAt_id' w).const_add 1)
    rw [mul_one] at a
    exact (a.sub (hasDerivAt_id' w)).hasDerivWithinAt
  have b (w : ℂ) (h : w ∈ closedBall (0:ℂ) ‖z‖) : ‖(1+w)⁻¹-1‖ ≤ 2*‖z‖ := by
    have hw : ‖w‖ ≤ ‖z‖ := by simpa using mem_closedBall.mp h
    have a := norm_sub_norm_le (1:ℂ) (-w)
    rw [norm_one,norm_neg,sub_neg_eq_add] at a
    have p : 0 < ‖1+w‖ := by linarith
    rw [show (1+w)⁻¹-1 = -w/(1+w) by field_simp [norm_pos_iff.mp p];ring,
      norm_div,norm_neg,div_le_iff₀ p]
    nlinarith [norm_nonneg z]
  have l := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le d b
    (convex_closedBall 0 ‖z‖) (mem_closedBall_self (norm_nonneg z))
    (show z ∈ closedBall (0:ℂ) ‖z‖ by simp)
  simp only [f,add_zero,Complex.log_one,sub_zero] at l
  constructor
  · linarith
  · nlinarith [norm_sub_norm_le (Complex.log (1+z)) z,norm_nonneg z]
def logMode (j : ℕ) (t : ℂ) := Complex.log (1+ratio t^j)
theorem approximation {j : ℕ} (hj : 0 < j) :
    ∃ C : ℝ, 0 < C ∧ ∀ α t : ℂ, 13 ≤ α.re → ‖t-α‖ ≤ 1 →
      ‖Complex.exp (j*α) * logMode j t‖ ≤ 2*D^j ∧
      ‖Complex.exp (j*α) * logMode j t - 1‖ ≤ C * (size α.re + ‖t-α‖) := by
  obtain ⟨L,hl,p⟩ := power j
  have d : 0 < D := by unfold D; positivity
  have hL : 0 < L := by linarith
  let C := 2*D^j + L*(6*D+2)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro α t h ht
  obtain ⟨a,b,c,e⟩ := one h ht
  have q : ‖ratio t^j‖ ≤ size α.re := by
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) (by linarith) hj.ne').trans a
  have z := linear (q.trans b)
  have g : Complex.exp (j*α)*ratio t^j = (ratio t*Complex.exp α)^j := by
    rw [mul_pow,Complex.exp_natCast_mul,mul_comm]
  have f : ‖Complex.exp (j*α)‖*‖ratio t^j‖ ≤ D^j := by
    rw [← norm_mul,g,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) c j
  constructor
  · rw [norm_mul]
    unfold logMode
    linarith [mul_le_mul_of_nonneg_left z.2 (norm_nonneg (Complex.exp (j*α)))]
  · apply (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (j*α)*ratio t^j) _).trans
    rw [← mul_sub,norm_mul,g]
    have m : ‖Complex.exp (j*α)‖ * ‖logMode j t - ratio t^j‖ ≤ 2*D^j*size α.re := by
      apply (mul_le_mul_of_nonneg_left z.1 (norm_nonneg (Complex.exp (j*α)))).trans
      linarith [mul_le_mul f q (norm_nonneg _) (by positivity)]
    have v := (p _ c).trans (mul_le_mul_of_nonneg_left e hL.le)
    have hp := (norm_nonneg _).trans a
    unfold C
    linarith [mul_nonneg hL.le hp,mul_nonneg (show 0 ≤ D^j by positivity) (norm_nonneg (t-α)),
      mul_nonneg (mul_pos hL d).le (norm_nonneg (t-α))]
theorem tail {α z : ℂ} (h : 13 ≤ α.re) (ht : ‖Complex.exp z-α‖ ≤ 1)
    (k : ℕ) (hk : 0 < k) (g : List ℕ) :
    ‖sum (last g k) z‖ ≤ g.length * (2 * size α.re ^ k) := by
  obtain ⟨a,b,_⟩ := one h ht
  have p := (norm_nonneg _).trans a
  have j (i : ℕ) (hi : k ≤ i) : ‖atom i z‖ ≤ 2 * size α.re ^ k := by
    have l : ‖ratio (Complex.exp z)^i‖ ≤ size α.re ^ k := by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) a i).trans
        (pow_le_pow_of_le_one p (by linarith) hi)
    have u := l.trans ((pow_le_of_le_one p (by linarith) hk.ne').trans b)
    exact (linear u).2.trans (mul_le_mul_of_nonneg_left l (by norm_num))
  induction g with
  | nil => simp [sum,last]
  | cons i g ih =>
    by_cases hi : k ≤ i
    · simp only [last,List.filter_cons,decide_eq_true hi,↓reduceIte,sum,List.map_cons,
        List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at ih ⊢
      refine (norm_add_le _ _).trans ?_
      linarith [j i hi]
    · simpa [sum,last,hi,add_mul] using
        (le_trans ih (show (g.length:ℝ) * (2 * size α.re ^ k) ≤
          (g.length + 1:ℝ) * (2 * size α.re ^ k) by gcongr; linarith))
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
        R ≤ α.re → ‖Complex.exp (p.Z w α) - α‖ < η := by
  obtain ⟨R,hR⟩ := ConvexFamily.uniform_shift (a:=a) (c:=c) hu hd hr he
  refine ⟨R,?_⟩
  intro n P Q i p hP hQ w hw α h hr'
  have hc := p.hc
  have t := hR n P Q w _ _ (p.data w hw) α (mem_iUnion.mpr ⟨i,ball_subset_ball
    (by linarith [show 0 < δ*c by positivity] : δ*c/8 ≤ δ*c/2) h⟩) hr'
  have e : weightedN w (params P) (params Q) = n := by
    rw [weightedN, params_length, params_length, hP,hQ,Nat.sub_zero]
    ring
  have hn := p.hn
  rw [e,Complex.ofReal_natCast,mul_div_cancel_left₀ _ (by positivity)] at t
  exact t
theorem shift (p : PathSlope.Path P Q i u c δ) (hw : w ∈ Icc (0:ℝ) 1)
    (h : α ∈ ball (centers a i:ℂ) (δ*c/8))
    {θ : ℝ} (ht : |θ| ≤ δ/(4*size a i)) :
    ‖Complex.exp (p.Z w α + Complex.I*θ) - α‖ ≤
      ‖Complex.exp (p.Z w α) - α‖ + 6*size a i * |θ| ∧
    6*size a i * |θ| ≤ 1/4 := by
  obtain ⟨s,_,hi,_⟩ := (p.data w hw).2 i
  have k := p.hr
  have t := (le_div_iff₀ (show 0 < 4*size a i by linarith)).mp ht
  have tiny : |θ| ≤ 1 := by nlinarith [abs_nonneg θ]
  have hb := AtomStrip.exp_close (p.X w i) (p.Z w α) (by linarith [local_small p hw h])
  have r := norm_sub_norm_le (Complex.exp (p.Z w α)) (exp (p.X w i):ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)] at r
  have up : ‖Complex.exp (p.Z w α)‖ ≤ 3*size a i := by unfold centers at hi; unfold size at s ⊢; linarith
  have e : ‖Complex.I * (θ:ℂ)‖ = |θ| := by simp
  have v := Complex.norm_exp_sub_one_le (x:=Complex.I*θ) (e.trans_le tiny)
  rw [e] at v
  refine ⟨?_,by linarith⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (p.Z w α)) _).trans
  rw [add_comm _ ‖Complex.exp (p.Z w α) - α‖,Complex.exp_add,← mul_sub_one,norm_mul]
  linarith [mul_le_mul up v (norm_nonneg _) (by linarith)]
open Filter
theorem thin {q : ℝ} (hq : 0 < q) :
    Tendsto (fun N : ℝ => (1+Real.log N) * N^(-q)) atTop (𝓝 0) := by
  have a := tendsto_rpow_neg_atTop hq
  have b := (isLittleO_log_rpow_atTop hq).tendsto_div_nhds_zero
  have t := a.add b
  rw [add_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [Real.rpow_neg hN.le,div_eq_mul_inv,add_mul,one_mul]
theorem disk (p : PathSlope.Path P Q i u c δ) (hw : w ∈ Icc (0:ℝ) 1)
    (h : α ∈ ball (centers a i:ℂ) (δ*c/8))
    (hc : ‖Complex.exp (p.Z w α) - α‖ ≤ 1/2)
    {θ : ℝ} (ht : |θ| ≤ δ/(4*size a i)) :
    ‖Complex.exp (p.Z w α + Complex.I*θ) - α‖ ≤ 1 := by
  obtain ⟨l,r⟩ := shift p hw h ht
  linarith
theorem inner {K : ℝ} (a : ℝ) (hu : 0 < u) (hd : 0 < δ) (hr : δ ≤ 1/64)
    (hk : 0 < K) {η : ℝ} (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (P Q : Model n) (i : Ici a) (p : PathSlope.Path P Q i u c δ),
    P.l = 0 → Q.l = 0 → Real.log n ≤ K*size a i → size a i ≤ 1+Real.log n →
    ∀ w ∈ Icc (0:ℝ) 1, ∀ α ∈ ball (centers a i:ℂ) (min 1 (δ*c/8)),
      13 ≤ α.re ∧ PathPoint.size α.re < η ∧ ‖Complex.exp (p.Z w α)-α‖ < η ∧
      ∀ θ : ℝ, |θ| ≤ (n:ℝ)^(-(2/5:ℝ)) →
        |θ| ≤ δ/(4*size a i) ∧ ‖Complex.exp (p.Z w α + Complex.I*θ)-α‖ < η := by
  obtain ⟨R,H⟩ := center (c:=c) a hu hd hr (half_pos he)
  have size_lim : Tendsto PathPoint.size atTop (𝓝 0) := by
    unfold PathPoint.size
    simpa using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul PathPoint.D
  obtain ⟨D,hD⟩ := eventually_atTop.1 (size_lim.eventually (gt_mem_nhds he))
  have t := (thin (by norm_num : (0:ℝ)<2/5)).comp tendsto_natCast_atTop_atTop
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (K * (max 13 (max R D) + 2))),
    t.eventually (gt_mem_nhds (by positivity : 0 < min (η/12) (δ/4))),
    eventually_gt_atTop 0] with n hn htn hp
  intro P Q i p hP hQ l upper w hw α h
  have a₁ := ball_subset_ball (min_le_left _ _) h
  have a₂ := ball_subset_ball (min_le_right _ _) h
  rw [mem_ball,dist_eq_norm] at a₁
  have q := (Complex.abs_re_le_norm _).trans_lt a₁
  rw [Complex.sub_re,Complex.ofReal_re] at q
  have v := le_of_mul_le_mul_left (hn.trans l) hk
  unfold size at v
  unfold centers at q
  have s : max 13 (max R D) ≤ α.re := by linarith [(abs_lt.mp q).1]
  obtain ⟨j,y,z⟩ := (show 13 ≤ α.re ∧ R ≤ α.re ∧ D ≤ α.re by simpa [max_le_iff] using s)
  have e := H _ _ _ _ p hP hQ w hw α a₂ y
  refine ⟨j,hD _ z,by linarith,?_⟩
  intro θ hθ
  have hh := ((p.data w hw).2 i).1
  have a₃ := (mul_le_mul upper hθ (abs_nonneg _)
    (by linarith : 0 ≤ 1+log n)).trans_lt htn
  obtain ⟨u₁,u₂⟩ := lt_min_iff.mp a₃
  have b : |θ| ≤ δ/(4*size a i) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  exact ⟨b,(shift p hw a₂ b).1.trans_lt (by linarith)⟩
theorem local_mode {K : ℝ} (a : ℝ) (hu : 0 < u) (hd : 0 < δ) (hr : δ ≤ 1/64)
    (hk : 0 < K) {j : ℕ} (hj : 0 < j) {η : ℝ} (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (P Q : Model n) (i : Ici a) (p : PathSlope.Path P Q i u c δ),
    P.l = 0 → Q.l = 0 → Real.log n ≤ K*size a i → size a i ≤ 1+Real.log n →
    ∀ w ∈ Icc (0:ℝ) 1, ∀ α ∈ ball (centers a i:ℂ) (min 1 (δ*c/8)),
      ∀ θ : ℝ, |θ| ≤ δ/(4*size a i) →
      let z := p.Z w α + Complex.I*θ
      ‖Complex.exp (j*α) * PathGap.atom j z‖ ≤ 2*PathPoint.D^j ∧
      (|θ| ≤ (n:ℝ)^(-(2/5:ℝ)) → ‖Complex.exp (j*α) * PathGap.atom j z - 1‖ < η) := by
  obtain ⟨C,hC,A⟩ := PathPoint.approximation hj
  filter_upwards [inner (c:=c) a hu hd hr hk
    (by positivity : 0 < min (1/2) (η/(2*C)))] with n hn
  intro P Q i p hP hQ l upper w hw α h θ ht
  obtain ⟨s,d,e,t⟩ := hn P Q i p hP hQ l upper w hw α h
  have z := disk p hw (ball_subset_ball (min_le_right _ _) h)
    ((lt_min_iff.mp e).1.le) ht
  have m := A _ _ s z
  refine ⟨m.1,fun v => m.2.trans_lt ?_⟩
  linarith [(lt_div_iff₀ (by positivity : 0 < 2*C)).mp (lt_min_iff.mp d).2,
    (lt_div_iff₀ (by positivity : 0 < 2*C)).mp (lt_min_iff.mp (t _ v).2).2]
end
end Coupon.PathShift
namespace Coupon.PathMode
open Set Filter Metric Real PathAverage UniformSaddle PathGaussian PathDerivative PathSlope ConvexFamily
open scoped Topology Interval
noncomputable section
def width (N : ℝ) := N^(-(2/5:ℝ))
def err (v N : ℝ) := exp (-(v/8*N^(1/5:ℝ)))
theorem tail {v H N : ℝ} (hv : 0 < v) (hh : 1 ≤ H) (hn : 0 < N) :
    exp (-(v/8*(N*H))*width N^2) ≤ err v N := by
  have h : N * width N^2 = N^(1/5:ℝ) := by
    unfold width
    rw [sq,← Real.rpow_add hn]
    conv_lhs => lhs; rw [← Real.rpow_one N]
    rw [← Real.rpow_add hn]
    norm_num
  apply Real.exp_le_exp.mpr
  rw [← h]
  linarith [mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hn.le hh)
    (show 0 ≤ v*width N^2 by positivity)]
theorem err_zero {v : ℝ} (hv : 0 < v) :
    Tendsto (err v) atTop (𝓝 0) := by
  have t := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).const_mul_atTop
    (show 0 < v/8 by positivity)
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp t)
variable {a u c δ K b : ℝ} {n : ℕ} {P Q : Model n} {i : Ici a} {α : ℂ} {w : ℝ}
theorem regular {G : ℂ → ℂ} (p : PathSlope.Path P Q i u c δ)
    (hP : P.l = 0) (hQ : Q.l = 0) (hw : w ∈ Icc (0:ℝ) 1)
    (h : α ∈ ball (centers a i:ℂ) (δ*c/8)) (ht : 16 ≤ u*size a i)
    (hb : 0 < b) (bd : b ≤ δ/(4*size a i))
    (hg : ∀ z : ℂ, 12 ≤ (Complex.exp z).re → AnalyticAt ℂ G z) :
    ContinuousOn (eval G (p.Z w α)) [[-b,b]] := by
  intro θ hθ
  have l := (PathGap.actual P Q p hP hQ hw h ht hb bd hθ).2
  have d : Continuous (fun y : ℝ => p.Z w α + Complex.I*y) := by fun_prop
  exact ((hg _ l).continuousAt.comp (f:=fun y : ℝ => p.Z w α + Complex.I*y) d.continuousAt).continuousWithinAt
def angle (δ : ℝ) (n : ℕ) := δ/8/Real.log n
theorem usable (a : ℝ) (hu : 0 < u) (hd : 0 < δ) (hk : 0 < K) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (i : Ici a), 1 ≤ size a i →
    Real.log n ≤ K*size a i → size a i ≤ 1+Real.log n →
    16 ≤ u*size a i ∧ 0 < angle δ n ∧ angle δ n ≤ δ/(4*size a i) ∧
    ∀ (P Q : Model n) (p : PathSlope.Path P Q i u c δ) (w : ℝ), w ∈ Icc (0:ℝ) 1 →
    ∀ α ∈ ball (centers a i:ℂ) (δ*c/8),
    ‖localMass (L P Q w) (p.Z w α) (angle δ n) *
      scale (L P Q w) (p.Z w α) - 1‖ ≤ 1/2 := by
  have loglim := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [loglim.eventually (eventually_ge_atTop 1),
    loglim.eventually (eventually_ge_atTop (K*(16/u))),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop
      (4*PathGaussian.cost 1 (δ/(8*K)) (c/2) (coef u 3) (coef u 2)^2))]
    with n hl hn hnn
  intro i hH l upper
  obtain ⟨bp,bl,bu⟩ := PathBoundary.width hl hH l upper hd hk
  refine ⟨(div_le_iff₀' hu).mp (le_of_mul_le_mul_left (hn.trans l) hk),bp,bu,?_⟩
  intro P Q p w hw α h
  have nt : (1:ℝ) ≤ n := by exact_mod_cast p.hn
  exact (nonzero (PathGaussian.family p hw h bp bu) nt hH zero_le_one
    (by simpa using upper) (by positivity) bl (coef_pos hu 2) hnn).le
def mode (P Q : Model n) (j : ℕ) (α : ℂ) (Z : ℝ → ℂ) (b w : ℝ) :=
  inserted (L P Q w) (PathGap.atom j) (n*α) (Z w) b
theorem mode_uniform (a : ℝ) (hu : 0 < u) (hc : 0 < c) (hd : 0 < δ) (hr : δ ≤ 1/64)
    (hk : 0 < K) {j : ℕ} (hj : 0 < j) {η : ℝ} (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (P Q : Model n) (i : Ici a) (p : PathSlope.Path P Q i u c δ),
    P.l = 0 → Q.l = 0 → Real.log n ≤ K*size a i → size a i ≤ 1+Real.log n →
    ∀ w ∈ Icc (0:ℝ) 1, ∀ α ∈ ball (centers a i:ℂ) (min 1 (δ*c/8)),
      ‖Complex.exp (j*α) * mode P Q j α (fun v => p.Z v α) (angle δ n) w - 1‖ < η := by
  let A := 2*PathPoint.D^j+1
  let C := gain (c/2) (coef u 2)
  have hp : 0 < C := gain_pos (by positivity) (coef_pos hu 2)
  have ha : 0 < A := by unfold A PathPoint.D; positivity
  let r := η/(2*C)
  have hR : 0 < r := by unfold r; positivity
  have t : Tendsto (fun n : ℕ => A*err (c/2) n) atTop (𝓝 0) := by
    simpa using ((err_zero (by positivity : 0 < c/2)).comp tendsto_natCast_atTop_atTop).const_mul A
  filter_upwards [t.eventually (gt_mem_nhds hR),usable a hu hd hk c,
    PathShift.local_mode (c:=c) a hu hd hr hk hj hR] with n ht useN loc
  intro P Q i p hP hQ l upper w hw α h
  have hh := ((p.data w hw).2 i).1
  have v := ball_subset_ball (min_le_right _ _) h
  obtain ⟨h₀,hb,bu,sm⟩ := useN i hh l upper
  have e := sm P Q p w hw α v
  have f := PathGaussian.family p hw v hb bu
  have g := regular (G:=PathGap.atom j) p hP hQ hw v h₀ hb bu (fun _ q => PathGap.smooth q j)
  have s (θ : ℝ) (hθ : |θ| ≤ angle δ n) := loc P Q i p hP hQ l upper w hw α h θ (hθ.trans bu)
  have a₁ (θ : ℝ) (hθ : |θ| ≤ angle δ n) :
      ‖Complex.exp (j*α)*eval (PathGap.atom j) (p.Z w α) θ - 1‖ ≤ A := by
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    exact add_le_add (s θ hθ).1 le_rfl
  have hn := p.hn
  have q := PathAverage.uniform f e g ha.le hR.le (show 0 ≤ width n by unfold width; positivity)
    a₁ (fun θ hθ a => ((s θ hθ).2 a).le)
  have e₁ := mul_le_mul_of_nonneg_left (tail (by positivity : 0 < c/2) hh
    (show 0 < (n:ℝ) by positivity)) ha.le
  have e₂ := mul_lt_mul_of_pos_right (add_lt_add_right (e₁.trans_lt ht) r) hp
  have r₀ : (r+r)*C = η := by unfold r; field_simp;ring
  rw [r₀] at e₂
  unfold mode
  rw [← (data_point p hw v).2.1, centered]
  exact q.trans_lt e₂
end
end Coupon.PathMode
namespace Coupon.PathAssembly
open Real Set Filter Metric MeasureTheory PathAverage PathGaussian PathDerivative PathSlope
open ConvexFamily UniformSaddle PathMode PathGap
open scoped Interval Topology
noncomputable section
theorem integrated {a b : ℝ} (M G T : ℝ → ℂ) (r : ℕ) (d : ℕ → ℂ)
    (A : ℕ → ℝ → ℂ) (hM : IntervalIntegrable M volume a b)
    (ha : ∀ j, ContinuousOn (A j) [[a,b]]) (ht : ContinuousOn T [[a,b]])
    (e : ∀ θ ∈ [[a,b]], G θ = (∑ j ∈ Finset.range r, d j*A j θ) + T θ) (q : ℂ) :
    (∫ θ in a..b, M θ*G θ)/q =
    (∑ j ∈ Finset.range r, d j*((∫ θ in a..b, M θ*A j θ)/q)) + (∫ θ in a..b, M θ*T θ)/q := by
  let F (j : ℕ) (θ : ℝ) := d j * (M θ*A j θ)
  have dF (j : ℕ) (_ : j ∈ Finset.range r) : IntervalIntegrable (F j) volume a b :=
    (hM.mul_continuousOn (ha j)).const_mul _
  have u : (∫ θ in a..b, M θ*G θ) =
      ∫ θ in a..b, (∑ j ∈ Finset.range r, F j θ) + M θ*T θ := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    dsimp only
    rw [e θ hθ,mul_add,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  have ti : IntervalIntegrable (fun θ => ∑ j ∈ Finset.range r, F j θ) volume a b := by
    convert IntervalIntegrable.sum _ dF using 1
    ext1 θ
    rw [Finset.sum_apply]
  rw [u,intervalIntegral.integral_add ti (hM.mul_continuousOn ht),
    intervalIntegral.integral_finsetSum dF,add_div,Finset.sum_div]
  simp_rw [F,intervalIntegral.integral_const_mul,mul_div_assoc]
variable {a u c δ b : ℝ} {n : ℕ} {P Q : Model n} {i : Ici a} {α : ℂ} {w : ℝ}
def residue (P Q : Model n) (j : ℕ) (z : ℂ) :=
  sum (last Q.g j) z - sum (last P.g j) z
def rem (P Q : Model n) (j : ℕ) (α : ℂ) (Z : ℝ → ℂ) (b w : ℝ) :=
  inserted (L P Q w) (residue P Q j) (n*α) (Z w) b
theorem partitioned (p : PathSlope.Path P Q i u c δ)
    (hP : P.l = 0) (hQ : Q.l = 0) (hw : w ∈ Icc (0:ℝ) 1)
    (h : α ∈ ball (centers a i:ℂ) (δ*c/8)) (ht : 16 ≤ u*size a i)
    (hb : 0 < b) (bd : b ≤ δ/(4*size a i))
    (k r : ℕ) (hk : k%2=0) (head : ∀ j < k, Q.g.count j = P.g.count j) :
    let Z := fun v => p.Z v α
    PathLog.term P Q (n*α) Z b w =
      (∑ s ∈ Finset.range (r+1), mult Q.g P.g (k+2*s)*mode P Q (k+2*s) α Z b w) +
        rem P Q (k+2*(r+1)) α Z b w := by
  let z := p.Z w α
  let f := L P Q w
  let j := k+2*(r+1)
  let d (s : ℕ) := mult Q.g P.g (k+2*s)
  have eq (θ : ℝ) (hθ : θ ∈ [[-b,b]]) :
      eval (gap P Q) z θ = (∑ s ∈ Finset.range (r+1), d s*eval (atom (k+2*s)) z θ) +
        eval (residue P Q j) z θ := by
    rw [eval,(PathGap.actual P Q p hP hQ hw h ht hb bd hθ).1]
    exact partition Q.g P.g k (r+1) (fun i => atom i (z+Complex.I*θ)) hk Q.even P.even head
  have m := PathGaussian.family p hw h hb bd
  have t := integrated (weight f z) (eval (gap P Q) z) (eval (residue P Q j) z) (r+1) d
    (fun s => eval (atom (k+2*s)) z) (integrable m)
    (fun s => regular p hP hQ hw h ht hb bd (fun _ l => smooth l _))
    (regular p hP hQ hw h ht hb bd (fun _ l => (analytic l _).sub (analytic l _)))
    eq ((2*(π:ℂ))*localMass f z b)
  dsimp only [PathLog.term,mode,rem]
  simp_rw [← (data_point p hw h).2.1,centered,avg,div_div]
  exact t
theorem length (R : Model n) : (R.g.length:ℝ) ≤ n := by
  have t (g : List ℕ) (h : SaddleFamily.even g) : g.length ≤ g.sum := by
    induction g with
    | nil => simp
    | cons j g ih =>
      have l := (h j (by simp)).2
      have r := ih (fun i hi => h _ (List.mem_cons_of_mem _ hi))
      simp only [List.length_cons,List.sum_cons]
      omega
  have h := t R.g R.even
  have e := R.size_eq
  exact_mod_cast (by omega : R.g.length ≤ n)
theorem remainder (p : PathSlope.Path P Q i u c δ)
    (hw : w ∈ Icc (0:ℝ) 1) (h : α ∈ ball (centers a i:ℂ) (δ*c/8))
    (hb : 0 < b) (bd : b ≤ δ/(4*size a i))
    (e : ‖localMass (L P Q w) (p.Z w α) b * scale (L P Q w) (p.Z w α) - 1‖ ≤ 1/2)
    (hs : 13 ≤ α.re) (hc : ‖Complex.exp (p.Z w α) - α‖ ≤ 1/2)
    (j : ℕ) (hj : 0 < j) :
    ‖rem P Q j α (fun v => p.Z v α) b w‖ ≤
      (4*n*PathPoint.size α.re^j)*gain (c/2) (coef u 2) := by
  have hn := p.hn
  have pos : 0 < PathPoint.size α.re := by unfold PathPoint.size PathPoint.D; positivity
  unfold rem
  rw [← (data_point p hw h).2.1,centered]
  apply bounded (PathGaussian.family p hw h hb bd) e (by positivity)
  intro θ hθ
  have l := PathShift.disk p hw h hc (hθ.trans bd)
  have s (R : Model n) := (PathPoint.tail hs l j hj R.g).trans
    (mul_le_mul_of_nonneg_right (length R) (by positivity))
  apply (norm_sub_le _ _).trans
  exact (add_le_add (s Q) (s P)).trans_eq (by ring)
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
theorem continuous (p : PathSlope.Path P Q i u c δ)
    (hP : P.l = 0) (hQ : Q.l = 0)
    (h : α ∈ ball (centers a i:ℂ) (δ*c/8)) (ht : 16 ≤ u*size a i)
    (hb : 0 < b) (bd : b ≤ δ/(4*size a i))
    (e : ∀ w ∈ Icc (0:ℝ) 1, ‖localMass (L P Q w) (p.Z w α) b *
      scale (L P Q w) (p.Z w α) - 1‖ ≤ 1/2)
    (G : ℂ → ℂ) (hg : ∀ z : ℂ, 12 ≤ (Complex.exp z).re → AnalyticAt ℂ G z) :
    ContinuousOn (entry P Q G α (fun v => p.Z v α) b) (Icc (0:ℝ) 1) := by
  let Z := fun w => p.Z w α
  have cz : ContinuousOn Z (Icc (0:ℝ) 1) := fun _ hw => PathSlope.parameter p hw h
  have proj : MapsTo Prod.fst (box b) (Icc (0:ℝ) 1) := fun _ hx => hx.1
  have j : ContinuousOn (path Z) (box b) :=
    (cz.comp continuous_fst.continuousOn proj).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp continuous_snd).continuousOn)
  have r : ContinuousOn (fun x => G (path Z x)) (box b) := by
    rintro ⟨w,θ⟩ ⟨hw,hθ⟩
    have l := (PathGap.actual P Q p hP hQ hw h ht hb bd hθ).2
    exact (hg _ l).continuousAt.comp_continuousWithinAt (f:=path Z) (j (w,θ) ⟨hw,hθ⟩)
  have v := (joint P Q (n*α) cz (velocity_cont p h) (arc p h hb bd)).1
  have t := integral_cont (F := fun w θ => values P Q (n*α) Z w θ * G (path Z (w,θ))) (v.mul r)
  have nz (w : ℝ) (hw : w ∈ Icc (0:ℝ) 1) : J (L P Q w) (n*α) (p.Z w α) b ≠ 0 := by
    rw [← (data_point p hw h).2.1]
    exact raw_nonzero (PathGaussian.family p hw h hb bd) (e w hw)
  exact (t.div_const (2*(π:ℂ))).div ((integral_cont v).div_const (2*(π:ℂ))) nz
def average (P Q : Model n) (j : ℕ) (α : ℂ) (Z : ℝ → ℂ) (b : ℝ) :=
  ∫ w in (0:ℝ)..1, mode P Q j α Z b w
def rest (P Q : Model n) (j : ℕ) (α : ℂ) (Z : ℝ → ℂ) (b : ℝ) :=
  ∫ w in (0:ℝ)..1, rem P Q j α Z b w
theorem full (p : PathSlope.Path P Q i u c δ)
    (hP : P.l = 0) (hQ : Q.l = 0)
    (h : α ∈ ball (centers a i:ℂ) (δ*c/8)) (ht : 16 ≤ u*size a i)
    (hb : 0 < b) (bd : b ≤ δ/(4*size a i))
    (e : ∀ w ∈ Icc (0:ℝ) 1, ‖localMass (L P Q w) (p.Z w α) b *
      scale (L P Q w) (p.Z w α) - 1‖ ≤ 1/2)
    (k r : ℕ) (hk : k%2=0) (head : ∀ j < k, Q.g.count j = P.g.count j) :
    let Z := fun v => p.Z v α
    (∫ w in (0:ℝ)..1, PathLog.term P Q (n*α) Z b w) =
      (∑ s ∈ Finset.range (r+1), mult Q.g P.g (k+2*s)*average P Q (k+2*s) α Z b) +
      rest P Q (k+2*(r+1)) α Z b := by
  let Z := fun w => p.Z w α
  let T := PathLog.term P Q (n*α) Z b
  let A (s : ℕ) := mode P Q (k+2*s) α Z b
  let U := rem P Q (k+2*(r+1)) α Z b
  let d (s : ℕ) := mult Q.g P.g (k+2*s)
  have ac (s : ℕ) : ContinuousOn (A s) [[(0:ℝ),1]] := by
    rw [uIcc_of_le zero_le_one]
    exact continuous p hP hQ h ht hb bd e _ (fun _ l => smooth l _)
  have uc : ContinuousOn U [[(0:ℝ),1]] := by
    rw [uIcc_of_le zero_le_one]
    exact continuous p hP hQ h ht hb bd e _ (fun _ l => (analytic l _).sub (analytic l _))
  have eq (w : ℝ) (hw : w ∈ [[(0:ℝ),1]]) : T w =
      (∑ s ∈ Finset.range (r+1), d s*A s w) + U w :=
    partitioned p hP hQ (by rwa [uIcc_of_le zero_le_one] at hw) h ht hb bd k r hk head
  have q := integrated (fun _ => 1) T U _ d A intervalIntegrable_const ac uc eq 1
  simp only [one_mul,div_one] at q
  exact q
theorem average_diff {s : ℂ} {A : ℝ} {F : ℝ → ℂ}
    (hf : ContinuousOn F (Icc (0:ℝ) 1))
    (h : ∀ w ∈ Icc (0:ℝ) 1, ‖s*F w - 1‖ ≤ A) :
    ‖s*(∫ w in (0:ℝ)..1, F w)-1‖ ≤ A := by
  have k : IntervalIntegrable F volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le zero_le_one]
  have q := unit_bound (fun w => s*F w - 1) h
  rw [intervalIntegral.integral_sub (k.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at q
  simpa using q
theorem mode_limit {K : ℝ} (a : ℝ) (hu : 0 < u) (hc : 0 < c) (hd : 0 < δ) (hr : δ ≤ 1/64)
    (hk : 0 < K) {j : ℕ} (hj : 0 < j) {η : ℝ} (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (P Q : Model n) (i : Ici a) (p : PathSlope.Path P Q i u c δ),
    P.l = 0 → Q.l = 0 → Real.log n ≤ K*size a i → size a i ≤ 1+Real.log n →
    ∀ α ∈ ball (centers a i:ℂ) (min 1 (δ*c/8)),
      ‖Complex.exp (j*α) * average P Q j α (fun v => p.Z v α) (angle δ n) - 1‖ < η := by
  filter_upwards [usable a hu hd hk c, mode_uniform a hu hc hd hr hk hj (half_pos he)]
    with n us t
  intro P Q i p hP hQ l upper α h
  obtain ⟨ht,hb,bu,e⟩ := us i ((p.data 0 (left_mem_Icc.mpr zero_le_one)).2 i).1 l upper
  have z := ball_subset_ball (min_le_right _ _) h
  have co := continuous p hP hQ z ht hb bu (fun w hw => e P Q p w hw α z)
    (atom j) (fun _ q => smooth q j)
  exact (average_diff co (fun w hw => (t P Q i p hP hQ l upper w hw α h).le)).trans_lt
    (by linarith)
theorem rest_bound {K : ℝ} (a : ℝ) (hu : 0 < u) (hd : 0 < δ) (hr : δ ≤ 1/64)
    (hk : 0 < K) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (P Q : Model n) (i : Ici a) (p : PathSlope.Path P Q i u c δ),
    P.l = 0 → Q.l = 0 → Real.log n ≤ K*size a i → size a i ≤ 1+Real.log n →
    ∀ α ∈ ball (centers a i:ℂ) (min 1 (δ*c/8)), ∀ j : ℕ, 0 < j →
      ‖rest P Q j α (fun v => p.Z v α) (angle δ n)‖ ≤
        (4*n*PathPoint.size α.re^j)*PathAverage.gain (c/2) (coef u 2) := by
  filter_upwards [usable a hu hd hk c,PathShift.inner (c:=c) a hu hd hr hk
    (by norm_num : (0:ℝ) < 1/2)] with n us t
  intro P Q i p hP hQ l upper α h j hj
  obtain ⟨_,hb,bu,e⟩ := us i ((p.data 0 (left_mem_Icc.mpr zero_le_one)).2 i).1 l upper
  have z := ball_subset_ball (min_le_right _ _) h
  apply unit_bound
  intro w hw
  obtain ⟨s,_,q,_⟩ := t P Q i p hP hQ l upper w hw α h
  exact remainder p hw z hb bu (e P Q p w hw α z) s q.le j hj
end
end Coupon.PathWeight
namespace Coupon.PathEnds
open Set Metric Real PathGaussian PathBoundary PathLog
open ContourAnalytic SaddleArcs ConvexFamily PathSlope UniformSaddle FamilyLog LogConjugate
open scoped Interval
noncomputable section
theorem log_pair {x y q : ℂ} (hq : 0 ≤ q.re)
    (hy : ‖y*q-1‖ ≤ 1/2) (he : ‖x-y‖*‖q‖ ≤ 1/4) :
    ‖Complex.log x - Complex.log y‖ ≤ 4*‖q‖*‖x-y‖ := by
  let f (s : ℝ) := y + s*(x-y)
  have z (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖f s*q - 1‖ ≤ 3/4 := by
    rw [show f s*q - 1 = y*q - 1 + s*((x-y)*q) by unfold f; ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1,norm_mul]
    linarith [mul_le_of_le_one_left (mul_nonneg (norm_nonneg (x-y)) (norm_nonneg q)) hs.2]
  have ne (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : f s ∈ Complex.slitPlane :=
    slit_of_relative hq ((z s hs).trans_lt (by norm_num))
  have h (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun t => Complex.log (f t)) ((f s)⁻¹*(x-y)) (Icc (0:ℝ) 1) s := by
    have a : HasDerivAt f (x-y) s := by
      simpa only [Complex.ofReal_one, one_mul] using (((hasDerivAt_id' s).ofReal_comp.mul_const (x-y)).const_add y)
    exact ((Complex.hasDerivAt_log (ne s hs)).comp s a).hasDerivWithinAt
  have bound (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) :
      ‖(f s)⁻¹*(x-y)‖ ≤ 4*‖q‖*‖x-y‖ := by
    rw [norm_mul,norm_inv]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have b := Ico_subset_Icc_self hs
    rw [inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (Complex.slitPlane_ne_zero (ne s b)))]
    have l := norm_sub_norm_le (1:ℂ) (f s*q)
    rw [norm_one,norm_mul,norm_sub_rev] at l
    linarith [z s b]
  simpa [f] using norm_image_sub_le_of_norm_deriv_le_segment_01' h bound
def kappa (u : ℝ) := (u/2)/(8*π^2)
variable {a u c δ d ε b : ℝ} {i : Ici a} {m : ℕ} {P Q : Model (2*m)}
  {α : ℂ} {w : ℝ}
theorem cut_arc (p : PathSlope.Path P Q i u c δ) (h : α ∈ ball (centers a i:ℂ) (δ*c/8))
    (hw : w ∈ Icc (0:ℝ) 1) (R : Model (2*m)) (eq : L P Q w = F (params R))
    (hd : 0 < d) (bl : d/size a i ≤ b) (bu : b ≤ δ/(4*size a i))
    (h₀ : ε ≤ c*d/4) (h₁ : ε ≤ kappa u*d/4)
    (h₂ : SaddleDecay.cost u c * ε^2 ≤ kappa u*d^2/4)
    (heps : ‖α-(centers a i:ℂ)‖ ≤ ε) :
    ‖IB (B (params R)) (B (params R)) (2*m) (Complex.exp ∘ p.Z w) α -
       localMass (L P Q w) (p.Z w α) b‖ ≤
      Real.exp (-(2*(m:ℝ)*kappa u*size a i)*b^2/2) := by
  have hn := p.hn
  have hm : 0 < m := by omega
  have hu := p.hu
  have hc := p.hc
  have hr := p.hr
  have dd := p.hd
  have ha := params_bounds R
  have hl : (params R).length ≤ 2*m := by rw [params_length];omega
  obtain ⟨s,r,hp,hj,er⟩ := OuterIntegral.representation R.l R.g R.even hm R.size_eq (params_product R)
  obtain ⟨q,lb,ub,_,_,data⟩ := (p.data w hw).2 i
  obtain ⟨_,_,_,_,hi,_⟩ := data α (ball_subset_ball
    (by linarith [show 0 < δ*c by positivity] : δ*c/8 ≤ δ*c/2) h)
  have hs : 0 < size a i := by linarith
  have hu' : Real.exp (p.X w i) ≤ 2*size a i := ub.trans (by unfold centers size;linarith)
  have step : δ/(4*size a i) < 1/64 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have hz : ‖p.Z w α-(p.X w i:ℂ)‖ < 1/64 := by
    have a' := (data_point p hw h).1
    rw [mem_ball,dist_eq_norm] at a'
    exact a'.trans step
  have eq' : deriv (F (params R)) (p.Z w α) = ((2*m:ℕ):ℂ)*α :=
    eq ▸ (data_point p hw h).2.1
  have hi' := hi.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left heps
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
  have a' : |α.im| ≤ ε := by
    simpa using (Complex.abs_im_le_norm (α-(centers a i:ℂ))).trans heps
  let f := integrand (B (params R)) (B (params R)) (fun β => Complex.exp (p.Z w β)) (2*m) α
  have hf : Continuous f := by
    have hB := (entire (params R)).continuous
    unfold f integrand rotation ContourAnalytic.phase
    exact ((hB.comp (continuous_const.mul (by fun_prop))).div_const _).mul (by fun_prop)
  have bp : 0 < b := lt_of_lt_of_le (by positivity) bl
  have small := bu.trans_lt step
  have k : 0 < kappa u := by unfold kappa; positivity
  have out := OuterIntegral.decay hf bp.le (by linarith [Real.two_le_pi])
    (show 0 ≤ 2*(m:ℝ)*kappa u*size a i by positivity)
    (fun θ ht ht' => by
      have t := (div_le_iff₀' hs).mp (bl.trans ht)
      simpa only [neg_mul, f, kappa] using
        OuterIntegral.self_bound hu hc q lb hu' ha hl hz hi' a' hd h₀ h₁ h₂ t ht' s r hp hj er)
  have j : (∫ θ in -b..b, f θ) / (2*(π:ℂ)) = localMass (L P Q w) (p.Z w α) b := by
    rw [eq,localMass]
    congr 1
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le (by linarith : -b ≤ b)] at hθ
    exact exact_phase _ ha hz eq' θ ((abs_le.mpr hθ).trans_lt small)
  rw [j] at out
  rw [IB,one_div,mul_comm,← div_eq_mul_inv]
  exact out
def outerRate (N u d V : ℝ) :=
  √(2*π*V) * (RelativeError.budget 1 (2*kappa u*d^2/4/2) *
    rate N (2*kappa u*d^2/4/4))
theorem weighted {N H V : ℝ} {x y q : ℂ}
    (hn : 1 ≤ N) (hl : 1 ≤ Real.log N) (hh : 1 ≤ H) (h : H ≤ 1+Real.log N)
    (hu : 0 < u) (hd : 0 < d) (hb : d/H ≤ b) (hv : 0 < V)
    (he : ‖x-y‖ ≤ Real.exp (-(N*kappa u*H)*b^2/2)) (hq : ‖q^2‖ ≤ 2*π*V*(N*H)) :
    ‖x-y‖*‖q‖ ≤ outerRate N u d V := by
  have hp : 0 < kappa u := by unfold kappa; positivity
  have sh := shrink hn hl hh h (show 0 < 2*kappa u by positivity) hd hb
  have s : ‖q‖ ≤ √(2*π*V)*√(N*H) := by
    rw [← Real.sqrt_mul (show 0 ≤ 2*π*V by positivity)]
    apply Real.le_sqrt_of_sq_le
    rwa [norm_pow] at hq
  refine (mul_le_mul he s (by positivity) (by positivity)).trans ?_
  rw [show -(N*kappa u*H)*b^2/2 = -(2*kappa u*(N*H))*b^2/4 by ring]
  convert mul_le_mul_of_nonneg_left sh (Real.sqrt_nonneg (2*π*V)) using 1
  ring
  rfl
theorem comparing {K : ℝ} (p : PathSlope.Path P Q i u c δ)
    (h : α ∈ ball (centers a i:ℂ) (δ*c/8))
    (hw : w ∈ Icc (0:ℝ) 1) (R : Model (2*m)) (eq : L P Q w = F (params R))
    (hl : 1 ≤ Real.log ((2*m:ℕ):ℝ)) (l : Real.log ((2*m:ℕ):ℝ) ≤ K*size a i)
    (upper : size a i ≤ 1+Real.log ((2*m:ℕ):ℝ)) (hk : 0 < K)
    (hd : d = δ/(8*K)) (h₀ : ε ≤ c*d/4) (h₁ : ε ≤ kappa u*d/4)
    (h₂ : SaddleDecay.cost u c * ε^2 ≤ kappa u*d^2/4)
    (heps : ‖α-(centers a i:ℂ)‖ ≤ ε)
    (hnn : 4*PathGaussian.cost 1 d (c/2) (coef u 3) (coef u 2) ^ 2 < ((2*m:ℕ):ℝ))
    (hs : outerRate ((2*m:ℕ):ℝ) u d (coef u 2) ≤ 1/4) :
    let n := 2*m
    let B₁ := B (params R)
    ‖LB B₁ (F (params R)) (p.Z w) n α -
      logJ (L P Q w) (n*α) (p.Z w α) (δ/8/Real.log n)‖ ≤
        4*outerRate n u d (coef u 2) := by
  have dd := p.hd
  have hn : (1:ℝ) ≤ ((2*m:ℕ):ℝ) := by exact_mod_cast p.hn
  have hH := ((p.data w hw).2 i).1
  obtain ⟨bp,bl,bu⟩ := width hl hH l upper dd hk
  rw [← hd] at bl
  have t : 0 < d := by rw [hd]; positivity
  have q := PathGaussian.family p hw h bp bu
  have hv := coef_pos p.hu 2
  have e := nonzero q hn hH zero_le_one (by simpa using upper) t bl hv hnn
  have cut := cut_arc p h hw R eq t bl bu h₀ h₁ h₂ heps
  have f := weighted hn hl hH upper p.hu t bl hv
    (x:=IB (B (params R)) (B (params R)) (2*m) (Complex.exp ∘ p.Z w) α)
    (y:=localMass (L P Q w) (p.Z w α) (δ/8/Real.log ((2*m:ℕ):ℝ)))
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using cut)
    (square q).2
  have a := log_pair (root_nonneg _) e.le (f.trans hs)
  dsimp only [LB,logJ]
  rw [← eq, add_sub_add_left_eq_sub]
  unfold scale at f
  exact a.trans (by linarith only [f])
def loss (N u c d : ℝ) :=
  8*outerRate N u d (coef u 2) +
    multiplier (c/2) (coef u 2) d (4*coef u 1/c) * rate N (c/2*d^2/4/4)
theorem endpoints {K : ℝ} (p : PathSlope.Path P Q i u c δ)
    (h : α ∈ ball (centers a i:ℂ) (δ*c/8))
    (hl : 1 ≤ Real.log ((2*m:ℕ):ℝ)) (l : Real.log ((2*m:ℕ):ℝ) ≤ K*size a i)
    (upper : size a i ≤ 1+Real.log ((2*m:ℕ):ℝ)) (hk : 0 < K)
    (hd : d = δ/(8*K)) (h₀ : ε ≤ c*d/4) (h₁ : ε ≤ kappa u*d/4)
    (h₂ : SaddleDecay.cost u c * ε^2 ≤ kappa u*d^2/4)
    (heps : ‖α-(centers a i:ℂ)‖ ≤ ε)
    (hnn : 4*PathGaussian.cost 1 d (c/2) (coef u 3) (coef u 2) ^ 2 < ((2*m:ℕ):ℝ))
    (hs : outerRate ((2*m:ℕ):ℝ) u d (coef u 2) ≤ 1/4) :
    let n := 2*m
    let Z := fun v => p.Z v α
    let A := LB (B (params P)) (F (params P)) (p.Z 0) n α
    let D := LB (B (params Q)) (F (params Q)) (p.Z 1) n α
    ‖D - A - (∫ w in (0:ℝ)..1, term P Q (n*α) Z (δ/8/Real.log n) w)‖ ≤ loss n u c d := by
  subst d
  have x := comparing p h (left_mem_Icc.mpr zero_le_one) P
    (by ext z; simp [L,blend]) hl l upper hk rfl h₀ h₁ h₂ heps hnn hs
  have y := comparing p h (right_mem_Icc.mpr zero_le_one) Q
    (by ext z; simp [L,blend]) hl l upper hk rfl h₀ h₁ h₂ heps hnn hs
  have z := PathLog.estimate p h hl l upper hk hnn
  have t {X Y A D I : ℂ} {e r : ℝ}
      (i : ‖X-A‖ ≤ 4*e) (j : ‖Y-D‖ ≤ 4*e) (k : ‖D-A-I‖ ≤ r) :
      ‖Y-X-I‖ ≤ 8*e+r := by
    rw [show Y-X-I = (Y-D)-(X-A)+(D-A-I) by ring]
    linarith [norm_add_le ((Y-D)-(X-A)) (D-A-I),norm_sub_le (Y-D) (X-A)]
  exact t x y z
end
end Coupon.PathEnds
namespace Coupon.PathRate
open Set Filter Metric Real PathGaussian PathBoundary PathLog PathEnds
open ContourAnalytic SaddleArcs ConvexFamily PathSlope UniformSaddle FamilyLog LogConjugate
open scoped Interval Topology
noncomputable section
theorem scaled {k : ℝ} (hk : 0 < k) (A : ℝ) :
    Tendsto (fun N : ℝ => Real.exp (A*log N)*rate N k) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℝ => (A+1)*(log N^2/N)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).const_mul (A+1)
  apply squeeze_zero' (Eventually.of_forall fun N => by unfold rate; positivity) _
    (tendsto_inv_atTop_zero (𝕜:=ℝ))
  filter_upwards [eventually_gt_atTop (1:ℝ), h.eventually (gt_mem_nhds hk)] with N hn hq
  have hp : 0 < N := by linarith
  have hl := Real.log_pos hn
  rw [rate,← Real.exp_add,show N⁻¹ = Real.exp (-log N) by rw [Real.exp_neg,Real.exp_log hp],
    Real.exp_le_exp]
  have q : (A+1)*log N^2 < k*N := by
    rw [← div_lt_iff₀ hp, mul_div_assoc]
    exact hq
  rw [← sub_eq_add_neg,sub_le_iff_le_add, ← sub_le_iff_le_add',le_div_iff₀ hl]
  linarith
theorem outer {u d : ℝ} (hu : 0 < u) (hd : 0 < d) (V A : ℝ) :
    Tendsto (fun N : ℝ => Real.exp (A*log N)*outerRate N u d V) atTop (𝓝 0) := by
  have h : 0 < kappa u := by unfold kappa; positivity
  have t := (scaled (show 0 < 2*kappa u*d^2/4/4 by positivity) A).const_mul
    (√(2*π*V)*RelativeError.budget 1 (2*kappa u*d^2/4/2))
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards with N
  unfold outerRate
  ring
theorem total {u c d : ℝ} (hu : 0 < u) (hc : 0 < c) (hd : 0 < d) (A : ℝ) :
    Tendsto (fun N : ℝ => Real.exp (A*log N)*loss N u c d) atTop (𝓝 0) := by
  have t := ((outer hu hd (coef u 2) A).const_mul 8).add
    ((scaled (show 0 < c/2*d^2/4/4 by positivity) A).const_mul
       (multiplier (c/2) (coef u 2) d (4*coef u 1/c)))
  rw [mul_zero,mul_zero,add_zero] at t
  apply t.congr'
  filter_upwards with N
  unfold loss
  ring
theorem radius {u c δ d : ℝ} (hu : 0 < u) (hc : 0 < c) (hr : 0 < δ) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ*c/8 ∧ ε ≤ 1 ∧ ε ≤ c*d/4 ∧ ε ≤ kappa u*d/4 ∧
      SaddleDecay.cost u c * ε^2 ≤ kappa u*d^2/4 := by
  have k : 0 < kappa u := by unfold kappa; positivity
  have t : Tendsto (fun x : ℝ => SaddleDecay.cost u c * x^2) (𝓝[>] 0) (𝓝 0) := by
    have q : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (q.pow 2).const_mul (SaddleDecay.cost u c)
  have ok (v : ℝ) (hv : 0 < v) : ∀ᶠ x in 𝓝[>] (0:ℝ), x ≤ v :=
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hv)
  exact (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x ∧ x ≤ δ*c/8 ∧ x ≤ 1 ∧ x ≤ c*d/4 ∧
      x ≤ kappa u*d/4 ∧ SaddleDecay.cost u c * x^2 ≤ kappa u*d^2/4 from
    (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and ((ok _ (by positivity)).and ((ok _ one_pos).and
      ((ok _ (by positivity)).and ((ok _ (by positivity)).and
      (t.eventually (ge_mem_nhds (by positivity)))))))).exists
def discrepancy {m : ℕ} {P Q : Model (2*m)} {u c δ a : ℝ} {i : Ici a}
    (p : PathSlope.Path P Q i u c δ) (α : ℂ) :=
  let n := 2*m
  LB (B (params Q)) (F (params Q)) (p.Z 1) n α -
    LB (B (params P)) (F (params P)) (p.Z 0) n α -
    (∫ w in (0:ℝ)..1, term P Q (n*α) (fun v => p.Z v α) (δ/8/Real.log n) w)
theorem uniform {a K u c δ : ℝ} (hu : 0 < u) (hc : 0 < c) (hr : 0 < δ)
    (hk : 0 < K) (J : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η →
      ∀ᶠ N : ℝ in atTop, ∀ m : ℕ, ((2*m:ℕ):ℝ) = N →
      ∀ (P Q : Model (2*m)) (i : Ici a) (p : PathSlope.Path P Q i u c δ),
      Real.log N ≤ K*size a i → size a i ≤ 1+Real.log N →
      ∀ α ∈ ball (centers a i:ℂ) ε, ∀ j : ℕ, j ≤ J →
      ‖Complex.exp (j*α) * discrepancy p α‖ < η := by
  let d := δ/(8*K)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨ε,hε,s,w,x,y,z⟩ := radius hu hc hr hd
  refine ⟨ε,hε,?_⟩
  intro η hη
  have low : Tendsto (fun N => outerRate N u d (coef u 2)) atTop (𝓝 0) := by
    simpa using outer hu hd (coef u 2) 0
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
     (total hu hc hd (2*J)).eventually (gt_mem_nhds hη),
     low.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
     eventually_gt_atTop (4*PathGaussian.cost 1 d (c/2) (coef u 3) (coef u 2)^2)]
    with N hl ht hs hn
  intro m hm P Q i p l upper α h j hj
  subst N
  have b := ball_subset_ball s h
  rw [mem_ball,dist_eq_norm] at h
  have q := endpoints p b hl l upper hk rfl x y z h.le hn hs
  rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  apply lt_of_le_of_lt _ ht
  apply mul_le_mul _ q (norm_nonneg _) (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  have t := (Complex.re_le_norm _).trans h.le
  rw [Complex.sub_re,Complex.ofReal_re] at t
  unfold size at upper
  unfold centers at t
  have r : (j:ℝ) ≤ J := by exact_mod_cast hj
  linarith [mul_le_mul_of_nonneg_left (show α.re ≤ 2*Real.log ((2*m:ℕ):ℝ) by linarith)
    (show (0:ℝ) ≤ j by positivity),mul_le_mul_of_nonneg_right r (show 0 ≤ Real.log ((2*m:ℕ):ℝ) by linarith)]
end
end Coupon.PathRate
namespace Coupon.PathScale
open Real Set Filter Metric MeasureTheory PathGaussian PathDerivative PathSlope PathMode
open UniformSaddle ConvexFamily PathAssembly PathGap PathLog PathWeight
open scoped Interval Topology
noncomputable section
def expansion (j : ℕ) (α : ℂ) := Complex.exp (j*α)
theorem exp_norm (j : ℕ) (α : ℂ) : ‖expansion j α‖ = exp (j*α.re) := by
  rw [expansion,Complex.norm_exp,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero]
def factor (v V : ℝ) (k r : ℕ) :=
  4*(PathPoint.D^(k+2*(r+1)))*PathAverage.gain v V
theorem absorb {n : ℕ} (hn : 0 < n) (k r : ℕ) {u c B : ℝ} (hu : 0 < u) (hc : 0 < c)
    {α Y : ℂ} (h : log n ≤ 2*r*α.re+B)
    (e : ‖Y‖ ≤ 4*n*PathPoint.size α.re^(k+2*(r+1))*PathAverage.gain (c/2) (coef u 2)) :
    ‖expansion k α * Y‖ ≤ factor (c/2) (coef u 2) k r * exp (B-2*α.re) := by
  have gl := PathAverage.gain_pos (by positivity : 0 < c/2) (coef_pos hu 2)
  have hd : 0 < PathPoint.D := by unfold PathPoint.D; positivity
  rw [norm_mul,exp_norm]
  apply (mul_le_mul_of_nonneg_left e (exp_pos _).le).trans
  rw [PathPoint.size,mul_pow,← Real.exp_natCast_mul]
  have a : exp (k*α.re) * (n:ℝ) * exp (((k+2*(r+1):ℕ):ℝ)* -α.re) ≤ exp (B-2*α.re) := by
    conv_lhs => lhs; rhs; rw [← Real.exp_log (show 0 < (n:ℝ) by positivity)]
    rw [← exp_add,← exp_add,exp_le_exp]
    push_cast
    linarith
  convert mul_le_mul_of_nonneg_left a (show 0 ≤ factor (c/2) (coef u 2) k r by
    unfold factor; positivity) using 1
  unfold factor
  ring
theorem small (B C : ℝ) {η : ℝ} (h : 0 < η) :
    ∃ R : ℝ, ∀ t : ℝ, R ≤ t → C * exp (B-2*t) < η := by
  have t : Tendsto (fun x : ℝ => B-2*x) atTop atBot :=
    tendsto_atBot.2 fun b => (eventually_ge_atTop ((B-b)/2)).mono fun x hx => by linarith
  have q := (Real.tendsto_exp_atBot.comp t).const_mul C
  rw [mul_zero] at q
  exact eventually_atTop.1 (q.eventually (gt_mem_nhds h))
def adjust (τ : ℝ) (s : ℕ) (α X : ℂ) :=
  Complex.exp (((τ-1:ℝ):ℂ)*α*(2*s)) * X - 1
theorem adjusting (τ : ℝ) (s : ℕ) (α X : ℂ) {d e : ℝ}
    (h : ‖((τ-1:ℝ):ℂ)*α‖ ≤ d) (l : d*(2*s) ≤ 1)
    (t : ‖X-1‖ ≤ e) :
    ‖adjust τ s α X‖ ≤ 3*e+2*d*(2*s) := by
  let z := ((τ-1:ℝ):ℂ)*α*(2*s)
  have k : ‖z‖ ≤ d*(2*s) := by
    unfold z
    rw [norm_mul,norm_mul (2:ℂ),Complex.norm_two,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have m := Complex.norm_exp_sub_one_le (k.trans l)
  have b := norm_sub_norm_le (Complex.exp z) 1
  rw [norm_one] at b
  rw [adjust,show Complex.exp z*X-1 = Complex.exp z*(X-1)+(Complex.exp z-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  linarith [mul_le_mul (show ‖Complex.exp z‖ ≤ 3 by linarith) t (norm_nonneg _) (by norm_num)]
def wave (τ : ℝ) (s : ℕ) (α : ℂ) := Complex.exp (-(2:ℂ)*s*τ*α)
theorem balance (τ : ℝ) (k s : ℕ) (α X : ℂ) :
    wave τ s α * (1+adjust τ s α (expansion (k+2*s) α * X)) = expansion k α * X := by
  unfold wave adjust expansion
  rw [← add_sub_assoc, add_comm 1, add_sub_cancel_right, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  push_cast
  congr 2
  ring
def eps (A F : ℕ → ℂ) (τ : ℝ) (k : ℕ) (α T : ℂ) (s : ℕ) :=
  adjust τ s α (expansion (k+2*s) α * F s) + if s=0 then T/A 0 else 0
theorem glue (A F : ℕ → ℂ) (τ : ℝ) (k r : ℕ) (α T X : ℂ)
    (hn : A 0 ≠ 0)
    (h : expansion k α * X = expansion k α * (∑ s ∈ Finset.range (r+1), A s * F s) + T) :
    (∑ s ∈ Finset.range (r+1), A s * wave τ s α * (1+eps A F τ k α T s)) =
      expansion k α * X := by
  have e (s : ℕ) : A s * wave τ s α * (1+eps A F τ k α T s) =
      expansion k α * (A s * F s) + if s=0 then T else 0 := by
    rw [eps,← add_assoc,mul_add,mul_assoc (A s) (wave _ _ _) (1+_),balance]
    by_cases hs : s = 0
    · subst s
      simp only [ite_true,wave,Nat.cast_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one,
        mul_div_cancel₀ _ hn]
      ring
    · simp only [ite_eq_right hs,mul_zero,add_zero]
      ring
  simp_rw [e]
  rw [Finset.sum_add_distrib,h,Finset.mul_sum]
  simp
theorem eps_small (A F : ℕ → ℂ) (τ : ℝ) (k s : ℕ) (α T : ℂ) {d e t : ℝ}
    (h : ‖((τ-1:ℝ):ℂ)*α‖ ≤ d) (l : d*(2*s) ≤ 1)
    (m : ‖expansion (k+2*s) α * F s - 1‖ ≤ e) (q : ‖T‖ ≤ t) (a : 1 ≤ ‖A 0‖) :
    ‖eps A F τ k α T s‖ ≤ 3*e + 2*d*(2*s) + t := by
  refine (norm_add_le _ _).trans (add_le_add (adjusting _ _ _ _ h l m) ?_)
  by_cases hs : s = 0
  · rw [ite_eq_left hs,norm_div]
    exact (div_le_self (norm_nonneg _) a).trans q
  · rw [ite_eq_right hs,norm_zero]
    exact (norm_nonneg _).trans q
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
theorem first (k : ℕ) (hk : P.g.count k < Q.g.count k) : 1 ≤ ‖delta P Q k 0‖ := by
  have h : (1:ℝ) + P.g.count k ≤ Q.g.count k := by exact_mod_cast (by omega : 1+P.g.count k ≤ Q.g.count k)
  apply le_trans _ (Complex.re_le_norm _)
  simp only [delta,mult,Nat.mul_zero,Nat.add_zero,Complex.sub_re,Complex.natCast_re]
  linarith
theorem actual (p : PathSlope.Path P Q i u c δ)
    (hP : P.l = 0) (hQ : Q.l = 0)
    (h : α ∈ ball (centers a i:ℂ) (δ*c/8)) (ht : 16 ≤ u*size a i)
    (hb : 0 < angle δ (2*m)) (bd : angle δ (2*m) ≤ δ/(4*size a i))
    (e : ∀ w ∈ Icc (0:ℝ) 1, ‖localMass (L P Q w) (p.Z w α) (angle δ (2*m)) *
      scale (L P Q w) (p.Z w α) - 1‖ ≤ 1/2)
    (τ : ℝ) (k r : ℕ) (hk : k%2=0) (head : ∀ j < k, Q.g.count j = P.g.count j)
    (lead : P.g.count k < Q.g.count k) :
    (∑ s ∈ Finset.range (r+1), delta P Q k s * wave τ s α * (1+error p τ k r s α)) =
    expansion k α * target p α := by
  have q := full p hP hQ h ht hb bd e k r hk head
  apply glue (delta P Q k) (term p k α) τ k r α (leftOver p k r α) (target p α)
    (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (first k lead)))
  have b : PathRate.discrepancy p α = target p α -
      ((∑ s ∈ Finset.range (r+1), delta P Q k s*term p k α s) +
        rest P Q (k+2*(r+1)) α (fun v => p.Z v α) (angle δ (2*m))) := by
    exact congrArg (target p α - ·) q
  rw [leftOver,b]
  ring
end
end Coupon.PathScale
namespace Coupon.PathUniform
open Real Filter Set Metric UniformSaddle ConvexFamily PathSlope PathMode PathWeight PathScale
open scoped Topology
noncomputable section
def τ (k n : ℕ) := (n:ℝ)/((n:ℝ)-k)
def drift (k : ℕ) (N : ℝ) := 2*k*((1+log N)/N)
theorem slow (k s : ℕ) :
    Tendsto (fun N : ℝ => drift k N * (2*s)) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℝ => log N / N) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have q := (((tendsto_inv_atTop_zero (𝕜:=ℝ)).add h).const_mul (2*(k:ℝ))).mul_const (2*(s:ℝ))
  simpa [drift,add_div,one_div] using q
theorem speed {n k : ℕ} (hn : 0 < n) (hk : 2*k ≤ n) {α : ℂ} (h : ‖α‖ ≤ 1+log n) :
    ‖((τ k n-1:ℝ):ℂ)*α‖ ≤ drift k n := by
  have t : 2*(k:ℝ) ≤ n := by exact_mod_cast hk
  have p : 0 < (n:ℝ) := by positivity
  have q : 0 < (n:ℝ)-k := by linarith
  have g : τ k n-1 = (k:ℝ)/((n:ℝ)-k) := by unfold τ;field_simp;ring
  have l : (k:ℝ)/((n:ℝ)-k) ≤ 2*k/n := by
    rw [div_le_div_iff₀ q p]
    linarith [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) k)]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,g,abs_of_nonneg (by positivity)]
  exact (mul_le_mul l h (norm_nonneg _) (by positivity)).trans_eq (by unfold drift; ring)
theorem even_lim : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
  tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
theorem limits {a K u c δ : ℝ} (hu : 0 < u) (hc : 0 < c) (hd : 0 < δ)
    (hr : δ ≤ 1/64) (hk : 0 < K) (k r s : ℕ) (kp : 0 < k) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η →
      ∀ᶠ m : ℕ in atTop, ∀ (P Q : Model (2*m)) (i : Ici a) (p : PathSlope.Path P Q i u c δ),
      P.l = 0 → Q.l = 0 → P.g.count k < Q.g.count k →
      Real.log ((2*m:ℕ):ℝ) ≤ K*size a i → size a i ≤ 1+Real.log ((2*m:ℕ):ℝ) →
      ∀ α ∈ ball (centers a i:ℂ) ε, Real.log ((2*m:ℕ):ℝ) ≤ 2*r*α.re+B →
      ‖error p (τ k (2*m)) k r s α‖ < η := by
  obtain ⟨ε,hε,t⟩ := PathRate.uniform (a:=a) hu hc hd hk k
  refine ⟨min ε (min 1 (δ*c/8)),by positivity,?_⟩
  intro η hη
  have e : 0 < η/10 := by positivity
  obtain ⟨R,g⟩ := small B (factor (c/2) (coef u 2) k r) e
  have hm : Tendsto (fun m : ℕ => ((2*m:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp even_lim
  have loglim := Real.tendsto_log_atTop.comp hm
  filter_upwards [hm.eventually (t (η/10) e), even_lim.eventually
      (mode_limit a hu hc hd hr hk (show 0 < k+2*s by omega) e),
    even_lim.eventually (rest_bound a hu hd hr hk c), even_lim.eventually (eventually_ge_atTop (2*k)),
    loglim.eventually (eventually_ge_atTop (K*(R+2))),
    ((slow k s).comp hm).eventually (gt_mem_nhds (by positivity : 0 < min 1 (η/10)))]
    with m A M T k₂ hh hh'
  intro P Q i p hP hQ lead l upper α h l₀
  have hn := p.hn
  have z := ball_subset_ball (min_le_right _ _) h
  have y := ball_subset_ball (min_le_left _ _) h
  have u₁ := ball_subset_ball (min_le_left _ _) z
  rw [mem_ball,dist_eq_norm] at u₁
  have v := le_of_mul_le_mul_left (hh.trans l) hk
  have q := (Complex.abs_re_le_norm _).trans_lt u₁
  rw [Complex.sub_re,Complex.ofReal_re] at q
  have s₀ := ((p.data 0 (left_mem_Icc.mpr zero_le_one)).2 i).1
  have bn : ‖α‖ ≤ 1+log ((2*m:ℕ):ℝ) := by
    have b := norm_le_norm_sub_add α (centers a i:ℂ)
    unfold size at upper s₀
    unfold centers at u₁ b
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ i.val)] at b
    linarith
  have lr : R ≤ α.re := by
    unfold size at v
    unfold centers at q
    linarith [(abs_lt.mp q).1]
  have d := A m rfl P Q i p l upper α y k le_rfl
  have m₀ := M P Q i p hP hQ l upper α z
  have a₀ := (absorb hn k r hu hc l₀ (T P Q i p hP hQ l upper α z _ (by omega))).trans_lt (g _ lr)
  have bt : ‖leftOver p k r α‖ ≤ η/10+η/10 := by
    rw [leftOver,mul_add]
    exact (norm_add_le _ _).trans (add_le_add d.le a₀.le)
  have bnd := lt_min_iff.mp hh'
  simp only [Function.comp_apply] at bnd
  exact (eps_small (delta P Q k) (term p k α) _ k s _ _ (speed hn k₂ bn) bnd.1.le m₀.le bt
    (first k lead)).trans_lt (by linarith [bnd.2])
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
    AEStronglyMeasurable (fun t => deriv (fun z => F z t) x) (volume.restrict (Ι a b)) := by
  classical
  let G (z : ℂ) (t : ℝ) := if z ∈ U then slope (fun v => F v t) x z else (0:ℂ)
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] x) (f:=G)
  · intro z
    have c : ContinuousOn (G z) [[a,b]] := by
      by_cases h : z ∈ U
      · simp only [G,ite_eq_left h,slope_def_field]
        exact ((cf z h).sub (cf x hx)).div_const _
      · simp only [G,ite_eq_right h]
        exact continuousOn_const
    have l : IntervalIntegrable (G z) volume a b := c.intervalIntegrable
    exact (intervalIntegrable_iff.mp l).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have d := ((df t (uIoc_subset_uIcc ht)).differentiableAt (hU.mem_nhds hx)).hasDerivAt
    apply (hasDerivAt_iff_tendsto_slope.mp d).congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx)] with z hz
    simp only [G,ite_eq_left hz]
theorem analytic (hU : IsOpen U)
    (cf : ∀ z ∈ U, ContinuousOn (F z) [[a,b]])
    (df : ∀ t ∈ [[a,b]], DifferentiableOn ℂ (fun z => F z t) U)
    (bound : ∀ x ∈ U, ∃ R C : ℝ, 0 < R ∧ closedBall x R ⊆ U ∧
      ∀ z ∈ closedBall x R, ∀ t ∈ [[a,b]], ‖F z t‖ ≤ C) :
    AnalyticOnNhd ℂ (fun z => ∫ t in a..b, F z t) U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro x hx
  obtain ⟨R,C,hR,sub,h⟩ := bound x hx
  let D (z : ℂ) (t : ℝ) := deriv (fun w => F w t) z
  have hi (z : ℂ) (hz : z ∈ U) : IntervalIntegrable (F z) volume a b := (cf z hz).intervalIntegrable
  have hρ := half_pos hR
  have q (z : ℂ) (hz : z ∈ closedBall x (R/2)) : closedBall z (R/2) ⊆ closedBall x R := by
    intro y hy
    rw [mem_closedBall] at hz hy ⊢
    linarith [dist_triangle y z x]
  have d (t : ℝ) (ht : t ∈ [[a,b]]) (z : ℂ) (hz : z ∈ closedBall x (R/2)) :
      ‖D z t‖ ≤ C/(R/2) := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
      ((df t ht).diffContOnCl_ball ((q z hz).trans sub))
    exact fun y hy => h y (q z hz (sphere_subset_closedBall hy)) t ht
  have k : IntervalIntegrable (D x) volume a b ∧
      HasDerivAt (fun z => ∫ t in a..b, F z t) (∫ t in a..b, D x t) x := by
    apply intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound:=fun _ => C/(R/2)) (F':=D) (closedBall_mem_nhds x hρ)
    · filter_upwards [hU.mem_nhds hx] with z hz
      exact (intervalIntegrable_iff.mp (hi z hz)).aestronglyMeasurable
    · exact hi _ hx
    · exact measurable_derivative hU cf df hx
    · exact Eventually.of_forall fun t ht => d t (uIoc_subset_uIcc ht)
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun t ht z hz => ((df t (uIoc_subset_uIcc ht)).differentiableAt
        (hU.mem_nhds (sub (q z hz (mem_closedBall_self hρ.le))))).hasDerivAt
  exact k.2.differentiableAt.differentiableWithinAt
theorem rectangle (hU : IsOpen U)
    (cf : ContinuousOn (Function.uncurry F) (U ×ˢ [[a,b]]))
    (df : ∀ t ∈ [[a,b]], DifferentiableOn ℂ (fun z => F z t) U) :
    AnalyticOnNhd ℂ (fun z => ∫ t in a..b, F z t) U := by
  apply analytic hU (fun z hz => cf.uncurry_left z hz) df
  intro x hx
  obtain ⟨R,hR,sub⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have h : closedBall x R ×ˢ [[a,b]] ⊆ U ×ˢ [[a,b]] := fun _ p => ⟨sub p.1,p.2⟩
  obtain ⟨C,t⟩ := ((isCompact_closedBall x R).prod isCompact_uIcc).exists_bound_of_continuousOn
    (cf.mono h)
  exact ⟨R,C,hR,sub,fun z hz v hv => t (z,v) ⟨hz,hv⟩⟩
open ConvexFamily UniformSaddle PathSlope PathGaussian PathDerivative PathWeight
variable {u c δ r : ℝ} {n : ℕ} {P Q : Model n} {i : Ici a}
  (p : PathSlope.Path P Q i u c δ) {w : ℝ}
theorem theta (hw : w ∈ Icc (0:ℝ) 1)
    {α : ℂ} (h : α ∈ ball (centers a i:ℂ) (δ*c/8))
    (hb : 0 < b) (bd : b ≤ δ/(4*size a i)) {θ : ℝ} (hθ : θ ∈ [[-b,b]]) :
    p.Z w α + Complex.I*θ ∈ ball (p.X w i:ℂ) (1/16) := by
  have hs := ((p.data w hw).2 i).1
  have q : δ/(4*size a i) ≤ 1/32 := by
    rw [div_le_iff₀ (show 0 < 4*size a i by linarith)]
    linarith [p.hr]
  rw [uIcc_of_le (by linarith : -b ≤ b)] at hθ
  rw [mem_ball,dist_eq_norm,add_sub_right_comm]
  apply (norm_add_le _ _).trans_lt
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  linarith [local_small p hw h,abs_le.mpr hθ]
theorem complex_branch (hw : w ∈ Icc (0:ℝ) 1) (hr : r ≤ δ*c/8) :
    AnalyticOnNhd ℂ (p.Z w) (ball (centers a i:ℂ) r) := by
  have hd := p.hd
  have hc := p.hc
  exact (p.data w hw).1.mono (fun _ h => mem_iUnion.mpr ⟨i,ball_subset_ball
    (by linarith [show 0 < δ*c by positivity] : r ≤ δ*c/2) h⟩)
def integrand (P Q : Model n) (w : ℝ) (Z G : ℂ → ℂ) (α : ℂ) (θ : ℝ) :=
  raw (L P Q w) (n*α) (Z α) θ * G (Z α + Complex.I*θ)
theorem local_int (hw : w ∈ Icc (0:ℝ) 1) (hr : r ≤ δ*c/8)
    (hb : 0 < b) (bd : b ≤ δ/(4*size a i))
    {G : ℂ → ℂ} (hg : DifferentiableOn ℂ G (ball (p.X w i:ℂ) (1/16))) :
    AnalyticOnNhd ℂ (fun α => ∫ θ in -b..b, integrand P Q w (p.Z w) G α θ)
      (ball (centers a i:ℂ) r) := by
  have f := ConvexFamily.hol w (params_bounds P) (params_bounds Q) (p.X w i)
  have z := complex_branch p hw hr
  let T (x : ℂ × ℝ) := p.Z w x.1 + Complex.I*x.2
  let E := ball (centers a i:ℂ) r ×ˢ [[-b,b]]
  have l : MapsTo T E (ball (p.X w i:ℂ) (1/16)) :=
    fun _ hx => theta p hw (ball_subset_ball hr hx.1) hb bd hx.2
  apply rectangle isOpen_ball
  · have proj : MapsTo Prod.fst E (ball (centers a i:ℂ) r) := fun _ hx => hx.1
    have j : ContinuousOn T E :=
      (z.continuousOn.comp continuous_fst.continuousOn proj).add
        (continuousOn_const.mul (Complex.continuous_ofReal.comp continuous_snd).continuousOn)
    exact ((f.continuousOn.comp j l).sub ((continuousOn_const.mul
      continuous_fst.continuousOn).mul j)).cexp.mul (hg.continuousOn.comp j l)
  · intro θ hθ α hα
    have h : p.Z w α + Complex.I*θ ∈ ball (p.X w i:ℂ) (1/16) := theta p hw (ball_subset_ball hr hα) hb bd hθ
    have dz := (z α hα).differentiableAt.add_const (Complex.I*θ)
    have df := (f.differentiableAt (isOpen_ball.mem_nhds h)).comp α dz
    have dg := (hg.differentiableAt (isOpen_ball.mem_nhds h)).comp α dz
    exact ((df.sub ((differentiableAt_id.const_mul (n:ℂ)).mul dz)).cexp.mul dg).differentiableWithinAt
theorem J_analytic (hw : w ∈ Icc (0:ℝ) 1) (hr : r ≤ δ*c/8)
    (hb : 0 < b) (bd : b ≤ δ/(4*size a i)) :
    AnalyticOnNhd ℂ (fun α => J (L P Q w) (n*α) (p.Z w α) b)
      (ball (centers a i:ℂ) r) := by
  have v := local_int p hw hr hb bd (G:=fun _ => 1) (differentiableOn_const _)
  simp only [integrand,mul_one] at v
  exact fun z hz => (v z hz).div analyticAt_const (by exact_mod_cast (show (2:ℝ)*π ≠ 0 by positivity))
theorem entry_analytic (hw : w ∈ Icc (0:ℝ) 1) (hr : r ≤ δ*c/8)
    (hb : 0 < b) (bd : b ≤ δ/(4*size a i))
    (ne : ∀ α ∈ ball (centers a i:ℂ) r, J (L P Q w) (n*α) (p.Z w α) b ≠ 0)
    {G : ℂ → ℂ} (hg : DifferentiableOn ℂ G (ball (p.X w i:ℂ) (1/16))) :
    AnalyticOnNhd ℂ (fun α => entry P Q G α (fun v => p.Z v α) b w)
      (ball (centers a i:ℂ) r) := by
  intro z hz
  have d := local_int p hw hr hb bd hg z hz
  have t := J_analytic p hw hr hb bd z hz
  have a : (2:ℂ)*π ≠ 0 := by exact_mod_cast (show (2:ℝ)*π ≠ 0 by positivity)
  exact (d.div analyticAt_const a).div t (ne z hz)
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
      (ball (centers a i:ℂ) r) := by
  have tp (w : ℝ) (hw : w ∈ [[(0:ℝ),1]]) : w ∈ Icc (0:ℝ) 1 := by
    rwa [uIcc_of_le zero_le_one] at hw
  apply analytic isOpen_ball
  · intro α h
    rw [uIcc_of_le zero_le_one]
    exact PathWeight.continuous p l.hP l.hQ (ball_subset_ball l.hr h) l.ht l.hb l.bd
      (fun w hw => l.e w hw α h) G (fun _ t => (hg _ t).1)
  · intro w hw
    have h := tp w hw
    apply AnalyticOnNhd.differentiableOn
    apply entry_analytic p h l.hr l.hb l.bd
    · intro α hα
      have hm := ball_subset_ball l.hr hα
      rw [← (data_point p h hm).2.1]
      exact raw_nonzero (PathGaussian.family p h hm l.hb l.bd) (l.e w h _ hα)
    · intro z hz
      rw [mem_ball,dist_eq_norm] at hz
      have ht := l.ht.trans ((p.data w h).2 i).2.1
      exact (hg z (by linarith [(AtomStrip.exp_parts _ _ hz).1])).1.differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨R,hR,sub⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
    refine ⟨R,C*PathAverage.gain (c/2) (coef u 2),hR,sub,?_⟩
    intro α h w hw
    have hm := ball_subset_ball l.hr (sub h)
    have v := tp w hw
    unfold entry
    rw [← (data_point p v hm).2.1, PathAverage.centered]
    apply PathAverage.bounded (PathGaussian.family p v hm l.hb l.bd) (l.e w v _ (sub h)) hc
    intro θ ht
    have ht' : θ ∈ [[-b,b]] := by
      rw [uIcc_of_le (by linarith [l.hb] : -b ≤ b)]
      exact abs_le.mp ht
    exact (hg _ (PathGap.actual P Q p l.hP l.hQ v hm l.ht l.hb l.bd ht').2).2
end
end Coupon.PathHol
namespace Coupon.PathConj
open Real Set Metric Filter MeasureTheory PathHol PathGaussian PathDerivative PathSlope
open UniformSaddle ConvexFamily FamilyLog LogConjugate PathWeight
open scoped Topology Interval ComplexConjugate
noncomputable section
variable {r x b : ℝ}
def Sym (G : ℂ → ℂ) (x r : ℝ) := ∀ z ∈ ball (x:ℂ) r, G (conj z) = conj (G z)
theorem member {z : ℂ} (h : z ∈ ball (x:ℂ) r) : conj z ∈ ball (x:ℂ) r := by
  rw [mem_ball,dist_eq_norm] at h ⊢
  rwa [← Complex.conj_ofReal x,← map_sub,Complex.norm_conj]
theorem reflect {G : ℂ → ℂ} (hr : 0 < r)
    (h : AnalyticOnNhd ℂ G (ball (x:ℂ) r))
    (re : ∀ t : ℝ, (t:ℂ) ∈ ball (x:ℂ) r → conj (G t) = G t) :
    Sym G x r := by
  have d : DifferentiableOn ℂ (conj ∘ G ∘ conj) (ball (x:ℂ) r) := by
    intro z hz
    have a := (h (conj z) (member hz)).differentiableAt.conj_conj
    simpa only [starRingEnd_self_apply] using a.differentiableWithinAt (s:=ball (x:ℂ) r)
  have e : EqOn G (conj ∘ G ∘ conj) (ball (x:ℂ) r) := by
    apply h.eqOn_of_preconnected_of_mem_closure (d.analyticOnNhd isOpen_ball)
      (convex_ball _ _).isPreconnected (mem_ball_self hr)
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t := min ε r/2
    have tp : 0 < t := by unfold t; positivity
    have a : t < r := by unfold t; linarith [min_le_right ε r]
    have l : t < ε := by unfold t; linarith [min_le_left ε r]
    have q : dist (x:ℂ) ((x+t:ℝ):ℂ) = t := by
      rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        show x-(x+t) = -t by ring,abs_neg, abs_of_pos tp]
    have m : ((x+t:ℝ):ℂ) ∈ ball (x:ℂ) r := by rwa [mem_ball,dist_comm,q]
    refine ⟨((x+t:ℝ):ℂ),⟨?_,?_⟩,q.trans_lt l⟩
    · simp only [mem_ofPred_eq,Function.comp_apply,Complex.conj_ofReal,re _ m]
    · rw [mem_singleton_iff]
      exact_mod_cast (by linarith : x+t ≠ x)
  intro z hz
  simpa only [Function.comp_apply,starRingEnd_self_apply] using e (member hz)
theorem mode_sym (h : 16 ≤ exp x) (j : ℕ) : Sym (PathGap.atom j) x (1/16) := by
  apply reflect (by norm_num)
  · intro z hz
    rw [mem_ball,dist_eq_norm] at hz
    exact PathGap.smooth (by linarith [(AtomStrip.exp_parts _ _ hz).1]) j
  · intro t _
    have e : RemoteRoots.ratio (Complex.exp (t:ℂ)) = (RootSmall.rho (exp t):ℂ) := by
      rw [← Complex.ofReal_exp]
      exact (RemoteRoots.real_axis (exp_pos t)).2.2
    have p := (RootSmall.rho_bounds (exp_pos t)).1
    have eq : PathGap.atom j t = (log (1+RootSmall.rho (exp t)^j):ℂ) := by
      rw [PathGap.atom,e,Complex.ofReal_log (by positivity)]
      simp
    rw [eq,Complex.conj_ofReal]
variable {a u c δ : ℝ} {n : ℕ} {P Q : Model n} {i : Ici a}
  (p : PathSlope.Path P Q i u c δ) {w : ℝ}
theorem saddle (hw : w ∈ Icc (0:ℝ) 1) (hr : r ≤ δ*c/8) :
    Sym (p.Z w) (centers a i) r := by
  intro z hz
  have hc := p.hc
  have hd := p.hd
  have sub : ball (centers a i:ℂ) r ⊆ ball (centers a i:ℂ) (δ*c/2) :=
    ball_subset_ball (by linarith [show 0 < δ*c by positivity])
  obtain ⟨_,_,_,_,_,f⟩ := (p.data w hw).2 i
  obtain ⟨mem,d,_⟩ := f z (sub hz)
  have t := local_small p hw (ball_subset_ball hr hz)
  have q := ConvexFamily.symmetry w (params_bounds P) (params_bounds Q) (x:=p.X w i)
    (z:=p.Z w z) (by linarith)
  symm
  apply (f _ (sub (member hz))).2.2.1 _ (member mem)
  rw [q,d,map_mul,map_natCast]
theorem flip {g : ℝ → ℂ} (h : ContinuousOn g [[-b,b]])
    (t : ∀ θ ∈ [[-b,b]], conj (g θ) = g (-θ)) :
    conj (∫ θ in -b..b, g θ) = ∫ θ in -b..b, g θ := by
  have d := (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm
    (h.intervalIntegrable (μ := volume))
  change (∫ θ in -b..b, conj (g θ)) = conj (∫ θ in -b..b, g θ) at d
  rw [← d,intervalIntegral.integral_congr t,intervalIntegral.integral_comp_neg,neg_neg]
theorem raw_real (hw : w ∈ Icc (0:ℝ) 1)
    (h : (x:ℂ) ∈ ball (centers a i:ℂ) (δ*c/8)) (hb : 0 < b) (bd : b ≤ δ/(4*size a i))
    (θ : ℝ) (hθ : θ ∈ [[-b,b]]) :
    conj (raw (L P Q w) (n*x) (p.Z w x) θ) = raw (L P Q w) (n*x) (p.Z w x) (-θ) := by
  have z := saddle p hw le_rfl _ h
  rw [Complex.conj_ofReal] at z
  have t := theta p hw h hb bd hθ
  rw [mem_ball,dist_eq_norm] at t
  have f (R : Model n) := conj_val _ (params_bounds R) _ _ t
  simp only [raw,L,blend,← Complex.exp_conj,map_sub,map_add,map_mul,
    Complex.conj_ofReal,← f P,← f Q,map_natCast,Complex.ofReal_neg]
  simp only [Complex.conj_I,← z,neg_mul,mul_neg]
variable {p}
theorem entry_real (l : Good p r b) (hw : w ∈ Icc (0:ℝ) 1)
    (h : (x:ℂ) ∈ ball (centers a i:ℂ) r) {C : ℝ} {G : ℂ → ℂ}
    (hg : Valid C G) (sg : Sym G (p.X w i) (1/16)) :
    conj (entry P Q G x (fun v => p.Z v x) b w) = entry P Q G x (fun v => p.Z v x) b w := by
  have m := ball_subset_ball l.hr h
  have z := saddle p hw l.hr _ h
  rw [Complex.conj_ofReal] at z
  have cz : ContinuousOn (fun v => p.Z v x) (Icc (0:ℝ) 1) :=
    fun _ hv => PathSlope.parameter p hv m
  have cf := (joint P Q (n*x) cz (velocity_cont p m) (arc p m l.hb l.bd)).1.uncurry_left w hw
  have f : ContinuousOn (raw (L P Q w) (n*x) (p.Z w x)) [[-b,b]] := cf
  have rg := PathMode.regular (G:=G) p l.hP l.hQ hw m l.ht l.hb l.bd (fun _ t => (hg _ t).1)
  have t : ∀ θ ∈ [[-b,b]], conj (PathAverage.eval G (p.Z w x) θ) =
      PathAverage.eval G (p.Z w x) (-θ) := by
    intro θ hθ
    rw [PathAverage.eval,PathAverage.eval,← sg _ (theta p hw m l.hb l.bd hθ)]
    simp only [map_add,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg,← z,
      mul_neg,neg_mul]
  have d := raw_real p hw m l.hb l.bd
  have j := flip f d
  have a := flip (g:=fun θ => raw (L P Q w) (n*x) (p.Z w x) θ * PathAverage.eval G (p.Z w x) θ) (f.mul rg) (fun θ hθ => by
    rw [map_mul,d θ hθ,t θ hθ])
  unfold PathAverage.eval at a
  simp only [entry,inserted,J,map_div₀,map_mul,map_ofNat,Complex.conj_ofReal,j,a]
structure Nice (x r : ℝ) (G : ℂ → ℂ) : Prop where
  hol : AnalyticOnNhd ℂ G (ball (x:ℂ) r)
  sym : Sym G x r
theorem average_nice (l : Good p r b) (hr : 0 < r) {C : ℝ} {G : ℂ → ℂ} (hc : 0 ≤ C)
    (hg : Valid C G) (sg : ∀ x : ℝ, 16 ≤ exp x → Sym G x (1/16)) :
    Nice (centers a i) r (fun α => ∫ w in (0:ℝ)..1, entry P Q G α (fun v => p.Z v α) b w) := by
  have h := whole l hc hg
  refine ⟨h,reflect hr h ?_⟩
  intro y hy
  have m := ball_subset_ball l.hr hy
  have c := PathWeight.continuous p l.hP l.hQ m l.ht l.hb l.bd
    (fun _ hw => l.e _ hw _ hy) G (fun _ t => (hg _ t).1)
  let f := entry P Q G y (fun v => p.Z v y) b
  have it : IntervalIntegrable f volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact c
  have d := (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm it
  change (∫ w in (0:ℝ)..1, conj (f w)) = conj (∫ w in (0:ℝ)..1, f w) at d
  change conj (∫ w in (0:ℝ)..1, f w) = _
  rw [← d]
  apply intervalIntegral.integral_congr
  intro w hw
  rw [uIcc_of_le zero_le_one] at hw
  exact entry_real l hw hy hg (sg _ (l.ht.trans ((p.data w hw).2 i).2.1))
theorem single (j : ℕ) : Valid 1 (PathGap.atom j) := by
  intro z h
  refine ⟨PathGap.smooth h _,?_⟩
  by_cases hj : j = 0
  · subst j
    simp only [PathGap.atom,pow_zero,one_add_one_eq_two]
    have f : Complex.log 2 = (log 2 : ℝ) := by
      rw [Complex.ofReal_log (by norm_num)]
      norm_num
    rw [f,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by norm_num))]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have t := (PathGap.ratio_small h).2
  have q : ‖RemoteRoots.ratio (Complex.exp z)^j‖ ≤ 1/2 := by
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) (by linarith) hj).trans t
  exact (PathPoint.linear q).2.trans (by linarith)
theorem list (g : List ℕ) : Valid g.length (PathGap.sum g) := by
  intro z h
  refine ⟨PathGap.analytic h _,?_⟩
  induction g with
  | nil => simp [PathGap.sum]
  | cons j g ih =>
    rw [show PathGap.sum (j::g) z = PathGap.atom j z+PathGap.sum g z by simp [PathGap.sum],
      List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (norm_add_le _ _).trans (by linarith [(single j z h).2])
theorem list_sym (h : 16 ≤ exp x) (g : List ℕ) : Sym (PathGap.sum g) x (1/16) := by
  intro z hz
  induction g with
  | nil => simp [PathGap.sum]
  | cons j g ih =>
    simp only [PathGap.sum,List.map_cons,List.sum_cons,map_add,mode_sym h j z hz] at ih ⊢
    rw [ih]
theorem mode (l : Good p r b) (hr : 0 < r) (j : ℕ) :
    Nice (centers a i) r (fun α => average P Q j α (fun v => p.Z v α) b) :=
  average_nice l hr zero_le_one (single j) (fun _ h => mode_sym h j)
theorem tail (l : Good p r b) (hr : 0 < r) (j : ℕ) :
    Nice (centers a i) r (fun α => rest P Q j α (fun v => p.Z v α) b) := by
  let A := PathGap.last Q.g j
  let B := PathGap.last P.g j
  apply average_nice l hr (G:=PathAssembly.residue P Q j)
    (show 0 ≤ (A.length:ℝ)+B.length by positivity)
  · intro z hz
    exact ⟨((list A z hz).1.sub (list B z hz).1),
      (norm_sub_le _ _).trans (add_le_add (list A z hz).2 (list B z hz).2)⟩
  · intro y h z hz
    rw [PathAssembly.residue,PathAssembly.residue,map_sub,list_sym h _ z hz,list_sym h _ z hz]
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
    Nice (centers a i) r (LB (B (params R)) (F (params R)) (p.Z w) (2*m)) := by
  have t (α : ℂ) (ha : α ∈ ball (centers a i:ℂ) r) :
      ‖p.Z w α - (p.X w i:ℂ)‖ < 1/16 := by
    linarith [local_small p hw (ball_subset_ball l.hr ha)]
  have d := (saddle_log isOpen_ball (entire (params R)) (entire (params R))
    (complex_branch p hw l.hr)
    (ψ:=F (params R))
    (fun α ha => (LogConjugate.hol _ (params_bounds R) (p.X w i)).analyticOnNhd isOpen_ball _
      (by rw [mem_ball,dist_eq_norm];exact t α ha))
    (fun α ha => (exponential _ (params_bounds R) _ (t α ha)).symm) _ h).2.1
  refine ⟨d,reflect hr d ?_⟩
  intro x hx
  have s := saddle p hw l.hr _ hx
  rw [Complex.conj_ofReal] at s
  have z := (Complex.conj_eq_iff_re.mp s.symm).symm
  have g (t : ℝ) : F (params R) t = (ExactInterpolation.psi (B (params R)) t:ℂ) := by
    rw [ExactInterpolation.psi,Complex.ofReal_exp,
      exponential _ (params_bounds R) t (by simp),real_value,← Complex.ofReal_exp,
      Complex.ofReal_re,Real.log_exp]
  rw [LB_real (entire (params R)) (TubeInterpolation.conjugate _) (2*m) z (g _) (h x hx),
    Complex.conj_ofReal]
theorem cutoff {K d : ℝ} (l : Good p r (angle δ (2*m))) (hw : w ∈ Icc (0:ℝ) 1)
    (R : Model (2*m)) (eq : L P Q w = F (params R))
    (hl : 1 ≤ Real.log ((2*m:ℕ):ℝ)) (k : Real.log ((2*m:ℕ):ℝ) ≤ K*size a i)
    (upper : size a i ≤ 1+Real.log ((2*m:ℕ):ℝ)) (hk : 0 < K)
    (hd : d = δ/(8*K)) (h₀ : r ≤ c*d/4) (h₁ : r ≤ kappa u*d/4)
    (h₂ : SaddleDecay.cost u c * r^2 ≤ kappa u*d^2/4)
    (hs : outerRate ((2*m:ℕ):ℝ) u d (coef u 2) ≤ 1/4) :
    Suitable p r w R := by
  intro α hα
  have dd := p.hd
  have hn : (1:ℝ) ≤ ((2*m:ℕ):ℝ) := by exact_mod_cast p.hn
  have hH := ((p.data w hw).2 i).1
  have h := ball_subset_ball l.hr hα
  obtain ⟨bp,bl,bu⟩ := PathBoundary.width hl hH k upper dd hk
  rw [← hd] at bl
  have t : 0 < d := by rw [hd]; positivity
  have q := PathGaussian.family p hw h bp bu
  have hv := coef_pos p.hu 2
  have cut := cut_arc p h hw R eq t bl bu h₀ h₁ h₂
    (by rw [← dist_eq_norm];exact (mem_ball.mp hα).le)
  have f := weighted hn hl hH upper p.hu t bl hv
    (x:=IB (B (params R)) (B (params R)) (2*m) (Complex.exp ∘ p.Z w) α)
    (y:=localMass (L P Q w) (p.Z w α) (angle δ (2*m)))
    (by simpa only [angle,Nat.cast_mul,Nat.cast_ofNat] using cut) (square q).2
  have e := l.e w hw α hα
  rw [ContourAnalytic.gaussian, ← eq]
  apply lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _
    (localMass (L P Q w) (p.Z w α) (angle δ (2*m))*scale (L P Q w) (p.Z w α)) _) _
  change ‖_ * scale (L P Q w) (p.Z w α) - _ * scale (L P Q w) (p.Z w α)‖ + _ < 1
  rw [← sub_mul,norm_mul]
  linarith only [f,e,hs]
theorem available {K : ℝ} (a : ℝ) (hu : 0 < u) (hc : 0 < c) (hd : 0 < δ) (hk : 0 < K) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (P Q : Model (2*m)) (i : Ici a) (p : PathSlope.Path P Q i u c δ),
    P.l = 0 → Q.l = 0 → Real.log ((2*m:ℕ):ℝ) ≤ K*size a i →
    size a i ≤ 1+Real.log ((2*m:ℕ):ℝ) →
    Good p r (angle δ (2*m)) ∧ Suitable p r 0 P ∧ Suitable p r 1 Q := by
  let d := δ/(8*K)
  have hp : 0 < d := by unfold d; positivity
  obtain ⟨r,hr,l,_,x,y,z⟩ := PathRate.radius hu hc hd hp
  refine ⟨r,hr,?_⟩
  have low : Tendsto (fun N => outerRate N u d (coef u 2)) atTop (𝓝 0) := by
    simpa using PathRate.outer hu hp (coef u 2) 0
  have h : Tendsto (fun m : ℕ => ((2*m:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp PathUniform.even_lim
  filter_upwards [PathUniform.even_lim.eventually (usable a hu hd hk c),
    (low.comp h).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    (Real.tendsto_log_atTop.comp h).eventually (eventually_ge_atTop 1)]
      with m u₁ h₁ h₂
  intro P Q i p hP hQ k upper
  have hl := left_mem_Icc.mpr (show (0:ℝ) ≤ 1 from zero_le_one)
  have hh := right_mem_Icc.mpr (show (0:ℝ) ≤ 1 from zero_le_one)
  obtain ⟨ht,hb,bu,e⟩ := u₁ i ((p.data 0 hl).2 i).1 k upper
  have v : Good p r (angle δ (2*m)) := ⟨hP,hQ,l,ht,hb,bu,
    fun w hw α t => e P Q p w hw _ (ball_subset_ball l t)⟩
  exact ⟨v,cutoff v hl P (by ext; simp [L,blend]) h₂ k upper hk rfl x y z h₁,
    cutoff v hh Q (by ext; simp [L,blend]) h₂ k upper hk rfl x y z h₁⟩
variable {x : ℝ} {g h : ℂ → ℂ}
theorem constant {v : ℂ} (hv : conj v = v) : Nice x r (fun _ => v) :=
  ⟨fun _ _ => analyticAt_const,fun _ _ => hv.symm⟩
theorem add (g₁ : Nice x r g) (h₁ : Nice x r h) : Nice x r (fun z => g z + h z) := by
  refine ⟨fun z hz => (g₁.hol z hz).add (h₁.hol z hz),?_⟩
  intro z hz
  dsimp only
  rw [map_add,g₁.sym z hz,h₁.sym z hz]
theorem sub (g₁ : Nice x r g) (h₁ : Nice x r h) : Nice x r (fun z => g z - h z) := by
  refine ⟨fun z hz => (g₁.hol z hz).sub (h₁.hol z hz),?_⟩
  intro z hz
  dsimp only
  rw [map_sub,g₁.sym z hz,h₁.sym z hz]
theorem mul (g₁ : Nice x r g) (h₁ : Nice x r h) : Nice x r (fun z => g z*h z) := by
  refine ⟨fun z hz => (g₁.hol z hz).mul (h₁.hol z hz),?_⟩
  intro z hz
  dsimp only
  rw [map_mul,g₁.sym z hz,h₁.sym z hz]
theorem cexp (g₁ : Nice x r g) : Nice x r (fun z => Complex.exp (g z)) := by
  refine ⟨fun z hz => (show AnalyticAt ℂ Complex.exp (g z) by fun_prop).comp
    (f:=g) (g₁.hol z hz),?_⟩
  intro z hz
  dsimp only
  rw [g₁.sym z hz,Complex.exp_conj]
theorem finite (G : ℕ → ℂ → ℂ) (q : ℕ) (hG : ∀ j, Nice x r (G j)) :
    Nice x r (fun z => ∑ j ∈ Finset.range q, G j z) := by
  induction q with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    exact constant (map_zero _)
  | succ q ih =>
    simp_rw [Finset.sum_range_succ]
    exact add ih (hG q)
theorem same (v : Nice x r g) (e : EqOn h g (ball (x:ℂ) r)) : Nice x r h := by
  constructor
  · intro z hz
    apply (v.hol z hz).congr
    filter_upwards [isOpen_ball.mem_nhds hz] with t ht
    exact (e ht).symm
  · intro z hz
    rw [e (member hz),e hz,v.sym _ hz]
theorem joined (l : Good p r (angle δ (2*m))) (hr : 0 < r)
    (h₀ : Suitable p r 0 P) (h₁ : Suitable p r 1 Q) (k j : ℕ)
    (hk : k%2=0) (head : ∀ t < k, Q.g.count t = P.g.count t) :
    Nice (centers a i) r (PathRate.discrepancy p) ∧
      Nice (centers a i) r (PathScale.leftOver p k j) := by
  have D : Nice (centers a i) r (PathScale.target p) :=
    sub (endpoint l hr (right_mem_Icc.mpr zero_le_one) Q h₁)
      (endpoint l hr (left_mem_Icc.mpr zero_le_one) P h₀)
  let S (s : ℕ) (z : ℂ) := PathScale.delta P Q k s * PathScale.term p k z s
  have T : Nice (centers a i) r (fun z => ∑ s ∈ Finset.range (j+1), S s z) := by
    apply finite
    intro s
    exact mul (constant (by simp [PathScale.delta,PathGap.mult])) (PathConj.mode l hr (k+2*s))
  have U := PathConj.tail l hr (k+2*(j+1))
  have C : Nice (centers a i) r (PathRate.discrepancy p) := by
    apply same (sub D (add T U))
    intro z hz
    have v := full p l.hP l.hQ (ball_subset_ball l.hr hz) l.ht l.hb l.bd
      (fun w hw => l.e w hw z hz) k j hk head
    exact congrArg (PathScale.target p z - ·) v
  refine ⟨C,mul ?_ (add C U)⟩
  exact cexp (mul (constant (by simp)) (show Nice (centers a i) r (fun z => z) from
    ⟨fun _ _ => analyticAt_id, fun _ _ => rfl⟩))
theorem error (l : Good p r (angle δ (2*m))) (hr : 0 < r)
    (h₀ : Suitable p r 0 P) (h₁ : Suitable p r 1 Q) (τ : ℝ) (k j s : ℕ)
    (hk : k%2=0) (head : ∀ t < k, Q.g.count t = P.g.count t) :
    Nice (centers a i) r (PathScale.error p τ k j s) := by
  have id : Nice (centers a i) r (fun z => z) := ⟨fun _ _ => analyticAt_id,fun _ _ => rfl⟩
  have X : Nice (centers a i) r (fun α => PathScale.expansion (k+2*s) α * PathScale.term p k α s) :=
    mul (cexp (mul (constant (by simp [map_ofNat])) id)) (PathConj.mode l hr _)
  have W : Nice (centers a i) r
      (fun α => Complex.exp (((τ-1:ℝ):ℂ)*α*(2*s))) :=
    cexp (mul (mul (constant (by simp)) id) (constant (by simp [map_ofNat])))
  have H : Nice (centers a i) r (fun α =>
      if s=0 then PathScale.leftOver p k j α / PathScale.delta P Q k 0 else 0) := by
    by_cases hs : s = 0
    · simp only [ite_eq_left hs,div_eq_mul_inv]
      exact mul (joined l hr h₀ h₁ k j hk head).2
        (constant (by simp [PathScale.delta,PathGap.mult]))
    · simp only [ite_eq_right hs]
      exact constant (map_zero _)
  exact add (sub (mul W X) (constant (map_one _))) H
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
    ∀ α ∈ ball (y:ℂ) 1, log ((2*m:ℕ):ℝ) ≤ 2*j*α.re+(2*j-j*A) := by
  have t : Tendsto (fun m : ℕ => log ((2*m:ℕ):ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp PathUniform.even_lim)
  filter_upwards [t.eventually (eventually_ge_atTop (2*j*(1-A/2))),
    t.eventually (eventually_ge_atTop (-(2:ℝ)*j*A))] with m hl hs
  intro y hy
  have p := (div_le_iff₀ (by positivity : 0 < 2*(j:ℝ))).mp
    (le_sub_iff_add_le.mpr hy.1)
  refine ⟨?_,?_,hy.2,?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < 2*(j:ℝ) by positivity)
    linarith
  · linarith [Nat.cast_nonneg (α:=ℝ) j]
  · intro α h
    rw [mem_ball,dist_eq_norm] at h
    have q := (Complex.abs_re_le_norm _).trans_lt h
    rw [Complex.sub_re,Complex.ofReal_re] at q
    linarith [mul_lt_mul_of_pos_left (abs_lt.mp q).1 (by positivity : 0 < (j:ℝ))]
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
      P.g.count k < Q.g.count k → ∀ y ∈ band A j (2*m), Conclusion p k j s y ε η := by
  have hK : 0 < 4*(j:ℝ) := by positivity
  obtain ⟨r,rp,T⟩ := available 1 hu hc hd hK
  obtain ⟨d,dp,H⟩ := PathUniform.limits (a:=1) hu hc hd hr hK k j s hp (2*j-j*A)
  let ε := min 1 (min r d)
  have e : ε ≤ 1 := min_le_left _ _
  have f : ε ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have g : ε ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,by unfold ε; positivity,?_⟩
  intro η hη
  filter_upwards [T,H η hη,geometry A j hj] with m t h l
  intro P Q p hP hQ hk head lead y hy
  obtain ⟨m₀,m₁,m₂,m₃⟩ := l y hy
  let i : Ici (1:ℝ) := ⟨y,m₀⟩
  let q := atCenter p i
  have u₂ : size 1 i ≤ 1+log ((2*m:ℕ):ℝ) := add_le_add le_rfl m₂
  obtain ⟨a,b,c₁⟩ := t P Q i q hP hQ m₁ u₂
  have v := error a rp b c₁ (PathUniform.τ k (2*m)) k j s hk head
  refine ⟨⟨v.hol.mono (ball_subset_ball f),fun z hz => v.sym z (ball_subset_ball f hz)⟩,?_⟩
  intro α hz
  have z := ball_subset_ball f hz
  exact ⟨h P Q i q hP hQ lead m₁ u₂ α (ball_subset_ball g hz) (m₃ α (ball_subset_ball e hz)),
    PathScale.actual q hP hQ (ball_subset_ball a.hr z) a.ht a.hb a.bd
      (fun w hw => a.e w hw _ z) _ k j hk head lead⟩
theorem together {ι : Type} (T : Finset ι) (h : ι → ℝ → ℝ → ℕ → Prop)
    (shrink : ∀ i r d η m, d ≤ r → h i r η m → h i d η m)
    (ok : ∀ i ∈ T, ∃ r : ℝ, 0 < r ∧ ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop, h i r η m) :
    ∃ r : ℝ, 0 < r ∧ ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop, ∀ i ∈ T, h i r η m := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨r,p,a⟩ := ok i (Finset.mem_insert_self _ _)
    obtain ⟨d,q,b⟩ := ih (fun j hj => ok _ (Finset.mem_insert_of_mem hj))
    refine ⟨min r d,by positivity,?_⟩
    intro η hη
    filter_upwards [a η hη,b η hη] with m x y
    intro j hj
    rcases Finset.mem_insert.mp hj with h₁|h₂
    · subst j
      exact shrink _ _ _ _ _ (min_le_left _ _) x
    · exact shrink _ _ _ _ _ (min_le_right _ _) (y _ h₂)
def success (u c δ A : ℝ) (j : ℕ) (t : ℕ × ℕ) (r η : ℝ) (m : ℕ) :=
  let k := t.1
  ∀ (P Q : Model (2*m)) (p : PathSlope.Path P Q origin u c δ),
    P.l = 0 → Q.l = 0 → k%2 = 0 → (∀ i < k, Q.g.count i = P.g.count i) →
    P.g.count k < Q.g.count k → ∀ y ∈ band A j (2*m), Conclusion p k j t.2 y r η
theorem verified (A : ℝ) (j : ℕ) (hj : 0 < j) :
    ∃ u c δ ε : ℝ, 0 < ε ∧
    (∀ n : ℕ, 0 < n → ∀ P Q : Model n, Nonempty (PathSlope.Path P Q origin u c δ)) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop,
    ∀ k : ℕ, 0 < k → k < 4*j+4 → ∀ s : ℕ, s ≤ j → success u c δ A j (k,s) ε η m := by
  obtain ⟨u,c,δ,hu,hc,hd,hr,hs,H⟩ := ConvexFamily.uniform (a:=1) (by norm_num)
  let T := Finset.Ico 1 (4*j+4) ×ˢ Finset.range (j+1)
  have l : ∀ i r d η m, d ≤ r → success u c δ A j i r η m → success u c δ A j i d η m := by
    intro t r d η m h ht P Q p hP hQ he head lead y hy
    obtain ⟨f,x⟩ := ht P Q p hP hQ he head lead y hy
    exact ⟨⟨f.hol.mono (ball_subset_ball h),fun z hz => f.sym z (ball_subset_ball h hz)⟩,
      fun z hz => x z (ball_subset_ball h hz)⟩
  have v : ∀ i ∈ T, ∃ r : ℝ, 0 < r ∧ ∀ η : ℝ, 0 < η →
      ∀ᶠ m in atTop, success u c δ A j i r η m := by
    rintro ⟨k,s⟩ ht
    have hp := (Finset.mem_Ico.mp (Finset.mem_product.mp ht).1).1
    exact common hu hc hd hr A k j s hp hj
  obtain ⟨ε,e,t⟩ := together T _ l v
  refine ⟨u,c,δ,ε,e,?_,?_⟩
  · intro n hn P Q
    choose! X Z g using H n hn P Q
    exact ⟨⟨hn,hu,hc,hd,hr,hs,X,Z,g⟩⟩
  · intro η hη
    filter_upwards [t η hη] with m hm
    intro k hp hk s hsj
    exact hm (k,s) (Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨hp,hk⟩,Finset.mem_range.mpr (by dsimp;omega)⟩)
end
end Coupon.PathBand
