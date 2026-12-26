module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section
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
