module
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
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
