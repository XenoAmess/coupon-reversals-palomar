module
public import ProofLibrary
@[expose] public section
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
theorem geometry_both :
    admissible G ∧ admissible H ∧ G.sum = 164 ∧ H.sum = 164 ∧
    G.length = 11 ∧ H.length = 11 := by
  obtain ⟨hg, hh, lg, lh, he⟩ := geometry
  have h : admissible (G ++ H) := by
    intro n hn
    have hn' := List.all_eq_true.mp he n hn
    simpa using hn'
  exact ⟨fun n hn => h n (List.mem_append_left _ hn),
    fun n hn => h n (List.mem_append_right _ hn), hg, hh, lg, lh⟩
def alphabet := List.range 164
noncomputable def diff (d : Nat) : Int := (successes G d : Int) - successes H d
theorem equal_space (d : Nat) :
    List.range G.sum = alphabet ∧ List.range H.sum = alphabet ∧
    (Words.words alphabet d).Nodup ∧ (Words.words alphabet d).length = 164^d ∧
    0 < 164^d := by
  obtain ⟨_, _, hg, hh, _, _⟩ := geometry_both
  unfold alphabet
  rw [hg, hh, Words.length_words, List.length_range]
  exact ⟨rfl, rfl, Words.nodup_words List.nodup_range _, rfl, Nat.pow_pos (by decide)⟩
theorem base_supports (g : List Nat) (hg : g.sum = 164) :
    base g = supports g := by rw [base, supports, hg]
theorem real_output (d : Nat) : diff d = output coeffDiff d := by
  obtain ⟨ag, ah, hg, hh, _, _⟩ := geometry_both
  rw [diff, successes_dot G ag, successes_dot H ah, fibres, ← Words.dot_sub]
  rw [← base_supports G hg, ← base_supports H hh]
  rfl
theorem real_witnesses :
    diff 83 < 0 ∧ 0 < diff 84 ∧ diff 87 < 0 ∧ 0 < diff 97 := by
  simp only [real_output]
  exact four_witnesses
theorem real_alternation :
    Alt diff 4 false 0 ∧ (∀ s, ¬ Alt diff 5 s 0) := by
  rw [show diff = output coeffDiff from funext real_output]
  exact exact_alternation
theorem real_prefix (d : Nat) (hd : d < 98) :
    (if diff d < 0 then (-1:Int) else if 0 < diff d then 1 else 0) =
      (if d < 83 then 0 else if d = 83 then -1
       else if d < 87 then 1 else if d < 97 then -1 else 1) := by
  rw [real_output]
  exact exact_prefix ⟨d, hd⟩
theorem onto_nonneg (d i : Nat) : 0 ≤ onto d i := by
  induction d generalizing i with
  | zero => simp only [onto]; split <;> omega
  | succ d ih =>
    rw [onto, advance]
    exact Int.mul_nonneg (by omega) (Int.add_nonneg (ih i) (ih _))
theorem onto_pos (d i : Nat) (hi : 0 < i) (hd : i ≤ d) : 0 < onto d i := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    rw [onto, advance]
    apply Int.mul_pos (by omega)
    by_cases h : i ≤ d
    · exact Int.add_pos_of_pos_of_nonneg (ih i hi h) (onto_nonneg _ _)
    · apply Int.add_pos_of_nonneg_of_pos (onto_nonneg _ _)
      cases d with
      | zero =>
        rw [show i-1 = 0 by omega]
        decide
      | succ d => exact ih _ (by omega) (by omega)
theorem dot_scaled (a b : Nat → Int) (m : Int) (n : Nat) :
    dot a (fun i => m * b i) n = m * dot a b n := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot, ih, dot, Int.mul_add, ← Int.mul_assoc, Int.mul_comm (a n) m, Int.mul_assoc]
def lower (b : Nat → Int) (m : Int) (i : Nat) : Int :=
  m * b i - (if i = 83 then 1 else 0)
theorem lower_output (b : Nat → Int) (m : Int) (d : Nat) (hd : 83 ≤ d) :
    output (lower b m) d = m * output b d - onto d 83 := by
  rw [fibres, fibres, lower_as_sub, Words.dot_sub, dot_scaled,
      Words.dot_single, ite_eq_left (by omega), Int.mul_one]
  where
    lower_as_sub : lower b m =
        fun i => m * b i - (if i = 83 then 1 else 0) := rfl
theorem lower_pattern (b : Nat → Int) (hb : ∀ i, pattern i (b i))
    (m : Int) (hm : 0 < m) (i : Nat) : pattern i (lower b m i) := by
  obtain ⟨hn, hp⟩ := hb i
  constructor
  · intro h
    by_cases hi : i = 83
    · exact Or.inl hi
    · rw [lower, ite_eq_right hi, Int.sub_zero] at h
      apply hn
      exact Int.lt_of_not_ge (fun he => (Int.not_le.mpr h)
        (Int.mul_nonneg (Int.le_of_lt hm) he))
  · intro h
    apply hp
    apply Int.lt_of_not_ge
    intro he
    have h' := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hm) he
    rw [lower] at h
    split at h <;> omega
theorem pattern_sign {s : Bool} {i : Nat} {x : Int} (p : pattern i x) (h : Sign s x) :
    (s = false ∧ (i = 83 ∨ (86 ≤ i ∧ i ≤ 92))) ∨
    (s = true ∧ ((84 ≤ i ∧ i ≤ 85) ∨ (93 ≤ i ∧ i ≤ 160))) := by
  cases s
  · exact Or.inl ⟨rfl, p.1 h⟩
  · exact Or.inr ⟨rfl, p.2 h⟩
theorem pattern_bound (b : Nat → Int) (hb : ∀ i, pattern i (b i)) :
    ¬ Alt (output b) 5 false 0 := by
  intro h
  obtain ⟨i, _, hi, j, ij, hj, k, jk, hk, l, kl, hl, m, lm, hm, _⟩ := variation _ _ _ h
  have a := pattern_sign (hb i) hi
  have c := pattern_sign (hb j) hj
  have d := pattern_sign (hb k) hk
  have e := pattern_sign (hb l) hl
  have f := pattern_sign (hb m) hm
  simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
    false_and, true_and, or_false, false_or] at a c d e f
  omega
theorem lower_pos (b : Nat → Int) (m : Int) (d : Nat) (hd : 83 ≤ d)
    (hm : onto d 83 < m) (h : 0 < output b d) : 0 < output (lower b m) d := by
  rw [lower_output b m d hd]
  have ho := onto_nonneg d 83
  have hx := Int.mul_le_mul_of_nonneg_left (show 1 ≤ output b d by omega)
    (show 0 ≤ m by omega)
  rw [Int.mul_one] at hx
  omega
theorem lower_neg (b : Nat → Int) (m : Int) (d : Nat) (hd : 83 ≤ d)
    (hm : 0 < m) (h : output b d ≤ 0) : output (lower b m) d < 0 := by
  rw [lower_output b m d hd]
  have ho := onto_pos d 83 (by decide) hd
  have hx := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hm) h
  omega
theorem tail_positive (b : Nat → Int) (hb : ∀ i, pattern i (b i))
    (hw : output b 83 < 0 ∧ 0 < output b 84 ∧ output b 87 < 0 ∧ 0 < output b 97)
    (d : Nat) (hd : 97 ≤ d) : 0 < output b d := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hw
  by_cases he : d = 97
  · exact he.symm ▸ h₄
  apply Int.lt_of_not_ge
  intro hn
  let m := onto 84 83 + onto 97 83 + 1
  have hm : 0 < m ∧ onto 84 83 < m ∧ onto 97 83 < m := by
    have h₅ := onto_nonneg 84 83
    have h₆ := onto_nonneg 97 83
    unfold m
    omega
  apply pattern_bound _ (lower_pattern b hb m hm.1)
  exact ⟨83, by decide, lower_neg b m 83 (by decide) hm.1 (Int.le_of_lt h₁),
    84, by decide, lower_pos b m 84 (by decide) hm.2.1 h₂,
    87, by decide, lower_neg b m 87 (by decide) hm.1 (Int.le_of_lt h₃),
    97, by decide, lower_pos b m 97 (by decide) hm.2.2 h₄,
    d, by omega, lower_neg b m d (by omega) hm.1 hn, trivial⟩
theorem real_tail (d : Nat) (hd : 97 ≤ d) : 0 < diff d := by
  rw [real_output]
  exact tail_positive coeffDiff all_indices four_witnesses d hd
theorem real_sign (d : Nat) :
    (if diff d < 0 then (-1:Int) else if 0 < diff d then 1 else 0) =
      (if d < 83 then 0 else if d = 83 then -1
       else if d < 87 then 1 else if d < 97 then -1 else 1) := by
  by_cases h : d < 98
  · exact real_prefix d h
  · have hp := real_tail d (by omega)
    rw [ite_eq_right (by omega), ite_eq_left hp, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem read_sign (d : Nat) (x : Int)
    (h : (if x < 0 then (-1:Int) else if 0 < x then 1 else 0) =
      (if d < 83 then 0 else if d = 83 then -1
       else if d < 87 then 1 else if d < 97 then -1 else 1)) :
    (x = 0 ↔ d < 83) ∧
    (x < 0 ↔ d = 83 ∨ (87 ≤ d ∧ d < 97)) ∧
    (0 < x ↔ (84 ≤ d ∧ d < 87) ∨ 97 ≤ d) := by
  split at h <;> omega
theorem counts_order (d : Nat) :
    (successes G d = successes H d ↔ d < 83) ∧
    (successes G d < successes H d ↔ d = 83 ∨ (87 ≤ d ∧ d < 97)) ∧
    (successes H d < successes G d ↔ (84 ≤ d ∧ d < 87) ∨ 97 ≤ d) := by
  have h := read_sign d _ (real_sign d)
  unfold diff at h
  omega
theorem probability_order (d : Nat) :
    let Dg := (Words.words (List.range G.sum) d).length
    let Dh := (Words.words (List.range H.sum) d).length
    Dg = 164^d ∧ Dh = 164^d ∧ 0 < Dg ∧ 0 < Dh ∧
    (successes G d * Dh = successes H d * Dg ↔ d < 83) ∧
    (successes G d * Dh < successes H d * Dg ↔ d = 83 ∨ (87 ≤ d ∧ d < 97)) ∧
    (successes H d * Dg < successes G d * Dh ↔ (84 ≤ d ∧ d < 87) ∨ 97 ≤ d) := by
  obtain ⟨hg, hh, _, hlen, hpos⟩ := equal_space d
  dsimp only
  rw [hg, hh, hlen]
  refine ⟨rfl, rfl, hpos, hpos, ?_⟩
  rw [Nat.mul_right_cancel_iff hpos, Nat.mul_lt_mul_right hpos, Nat.mul_lt_mul_right hpos]
  exact counts_order d
end Coupon.DrawExample
namespace Coupon.GraphVariation
open Unions
noncomputable def m (g : List Nat) (j : Nat) : Nat :=
  Words.matchings (List.range g.sum) (left g) (right g) j
noncomputable def matchDiff (g h : List Nat) (j : Nat) : Int := (m g j : Int) - m h j
noncomputable def drawDiff (g h : List Nat) (d : Nat) : Int :=
  (successes g d : Int) - successes h d
theorem cutoff (g : List Nat) (hg : admissible g) (j : Nat) (hj : g.sum/2 < j) :
    m g j = 0 := by
  unfold m
  rw [← matching_entry g (positive g hg)]
  exact matching_cutoff g hg j hj
theorem dot_truncate (a b : Nat → Int) (lo hi : Nat) (hle : lo ≤ hi)
    (hz : ∀ i, lo ≤ i → b i = 0) : dot a b hi = dot a b lo := by
  induction hi with
  | zero => rw [show lo = 0 by omega]
  | succ hi ih =>
    by_cases h : lo = hi+1
    · rw [h]
    · rw [dot, hz hi (by omega), Int.mul_zero, Int.add_zero, ih (by omega)]
theorem half_formula (g : List Nat) (hg : admissible g) (d : Nat) :
    (successes g d : Int) =
      dot (fun j => onto d (g.sum-j)) (fun j => (m g j : Int)) (g.sum/2+1) := by
  rw [successes, Words.matching_formula List.nodup_range (left_mem g) (right_mem g),
      List.length_range]
  apply dot_truncate _ (fun j => (m g j : Int)) _ _ (by omega)
  intro j hj
  rw [cutoff g hg j (by omega)]
  rfl
def factorial : Nat → Nat
  | 0 => 1
  | i+1 => (i+1) * factorial i
def stirling : Nat → Nat → Nat
  | 0, i => if i = 0 then 1 else 0
  | _+1, 0 => 0
  | d+1, i+1 => (i+1) * stirling d (i+1) + stirling d i
theorem onto_stirling (d i : Nat) : onto d i = ((factorial i * stirling d i : Nat) : Int) := by
  induction d generalizing i with
  | zero => cases i <;> simp [onto, stirling, factorial]
  | succ d ih =>
    rw [onto, advance, ih, ih]
    cases i with
    | zero => simp [stirling]
    | succ i =>
      rw [Nat.add_sub_cancel, stirling, factorial]
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      grind only
theorem dot_as_sum (a b : Nat → Nat) (n : Nat) :
    dot (fun i => (a i : Int)) (fun i => (b i : Int)) n =
      (((List.range n).map (fun i => b i * a i)).sum : Nat) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot, ih, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Int.natCast_add, Int.natCast_mul, Int.mul_comm (a n : Int)]
theorem count_formula (g : List Nat) (hg : admissible g) (d : Nat) :
    successes g d =
      ((List.range (g.sum/2+1)).map
        (fun j => m g j * factorial (g.sum-j) * stirling d (g.sum-j))).sum := by
  apply Int.ofNat_inj.mp
  rw [half_formula g hg]
  simp only [onto_stirling, Nat.mul_assoc]
  exact dot_as_sum (fun j => factorial (g.sum-j) * stirling d (g.sum-j)) (m g) _
def reversedDiff (g h : List Nat) (i : Nat) : Int :=
  ((supports g)[i]?.getD 0 : Int) - (supports h)[i]?.getD 0
theorem output_diff (g h : List Nat) (hg : admissible g) (hh : admissible h) :
    drawDiff g h = output (reversedDiff g h) := by
  funext d
  rw [drawDiff, successes_dot g hg, successes_dot h hh, fibres, ← Words.dot_sub]
  rfl
theorem reversed_entry (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (i : Nat) :
    reversedDiff g h i = if i ≤ g.sum then matchDiff g h (g.sum-i) else 0 := by
  rw [reversedDiff, supports_card g hg, supports_card h hh, ← he, matchDiff, m, m,
      subset_masks, subset_masks]
  split <;> simp
theorem alt_weaken {f : Nat → Int} {r u v : Nat} {s : Bool}
    (huv : u ≤ v) (a : Alt f r s v) : Alt f r s u := by
  cases r with
  | zero => trivial
  | succ r =>
    obtain ⟨i, hi, h, tail⟩ := a
    exact ⟨i, Nat.le_trans huv hi, h, tail⟩
theorem sign_ne {x : Int} {s : Bool} (h : Sign s x) : x ≠ 0 := by
  cases s <;> simp [Sign] at h <;> omega
theorem reverse_acc {a b : Nat → Int} {n : Nat}
    (h : ∀ i, a i = if i ≤ n then b (n-i) else 0)
    (r t lo : Nat) (s : Bool) (x : Alt a r s lo) (y : Alt b t (!s) (n+1-lo)) :
    ∃ z, Alt b (r+t) z 0 := by
  induction r generalizing t lo s with
  | zero => rw [Nat.zero_add]; exact ⟨!s, alt_weaken (Nat.zero_le _) y⟩
  | succ r ih =>
    obtain ⟨i, hi, hs, rest⟩ := x
    have hn : i ≤ n := by
      apply Nat.le_of_not_gt
      intro e
      exact sign_ne hs ((h i).trans (ite_eq_right (by omega)))
    rw [h i, ite_eq_left hn] at hs
    have acc : Alt b (t+1) (!(!s)) (n+1-(i+1)) := by
      rw [Bool.not_not]
      exact ⟨n-i, by omega, hs, alt_weaken (by omega) y⟩
    rw [show r+1+t = r+(t+1) by omega]
    exact ih _ _ _ rest acc
theorem variation_counts (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (r : Nat) (s : Bool) (a : Alt (drawDiff g h) r s 0) :
    ∃ z, Alt (matchDiff g h) r z 0 := by
  rw [output_diff g h hg hh] at a
  have v := variation _ _ _ a
  exact reverse_acc (reversed_entry g h hg hh he) r 0 0 s v trivial
theorem matchDiff_cutoff (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (i : Nat) (hi : g.sum/2 < i) :
    matchDiff g h i = 0 := by
  rw [matchDiff, cutoff g hg _ hi, cutoff h hh _ (by omega), Int.sub_self]
theorem alt_span {f : Nat → Int} {k n : Nat}
    (hb : ∀ i, f i ≠ 0 → k ≤ i ∧ i ≤ n) (r lo : Nat) (s : Bool)
    (a : Alt f (r+1) s lo) : max k lo + r ≤ n := by
  induction r generalizing lo s with
  | zero =>
    obtain ⟨i, hi, hs, _⟩ := a
    have h := hb i (sign_ne hs)
    omega
  | succ r ih =>
    obtain ⟨i, hi, hs, tail⟩ := a
    have h := hb i (sign_ne hs)
    have t := ih _ _ tail
    omega
theorem discrepancy_interval (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (k : Nat) (ha : ∀ i, i < k → m g i = m h i)
    (i : Nat) (hi : matchDiff g h i ≠ 0) : k ≤ i ∧ i ≤ g.sum/2 := by
  constructor
  · apply Nat.le_of_not_gt
    intro hlt
    exact hi (by rw [matchDiff, ha i hlt, Int.sub_self])
  · exact Nat.le_of_not_gt fun hlt => hi (matchDiff_cutoff g h hg hh he i hlt)
theorem initial_agreement (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (k : Nat) (ha : ∀ i, i < k → m g i = m h i)
    (r : Nat) (s : Bool) (a : Alt (drawDiff g h) (r+1) s 0) : k+r ≤ g.sum/2 := by
  obtain ⟨z, hz⟩ := variation_counts g h hg hh he _ s a
  have ht := alt_span (discrepancy_interval g h hg hh he k ha) _ _ _ hz
  omega
def denominator (g : List Nat) (d : Nat) : Nat := (Words.words (List.range g.sum) d).length
theorem space (g : List Nat) (d : Nat) :
    (Words.words (List.range g.sum) d).Nodup ∧ denominator g d = g.sum^d := by
  refine ⟨Words.nodup_words List.nodup_range _, ?_⟩
  rw [denominator, Words.length_words, List.length_range]
theorem positive_space (g : List Nat) (hn : 0 < g.sum) (d : Nat) :
    0 < denominator g d := by rw [(space g d).2]; exact Nat.pow_pos hn
noncomputable def cross (g h : List Nat) (d : Nat) : Int :=
  ((successes g d * denominator h d : Nat) : Int) -
  ((successes h d * denominator g d : Nat) : Int)
theorem cross_eq (g h : List Nat) (he : g.sum = h.sum) (d : Nat) :
    cross g h d = drawDiff g h d * (denominator g d : Int) := by
  have hd : denominator h d = denominator g d := by
    rw [(space h d).2, (space g d).2, he]
  rw [cross, hd, Int.natCast_mul, Int.natCast_mul, drawDiff, Int.sub_mul]
theorem cross_sign (g h : List Nat) (he : g.sum = h.sum) (hn : 0 < g.sum)
    (s : Bool) (d : Nat) : Sign s (cross g h d) ↔ Sign s (drawDiff g h d) := by
  have hx := positive_space g hn d
  have hp : (0 : Int) < (denominator g d : Int) := by omega
  rw [cross_eq g h he]
  cases s
  · change drawDiff g h d * _ < 0 ↔ drawDiff g h d < 0
    simpa only [Int.zero_mul] using
      (Int.mul_lt_mul_right (b := drawDiff g h d) (c := 0) hp)
  · change 0 < drawDiff g h d * _ ↔ 0 < drawDiff g h d
    simpa only [Int.zero_mul] using
      (Int.mul_lt_mul_right (b := 0) (c := drawDiff g h d) hp)
theorem cross_alt (g h : List Nat) (he : g.sum = h.sum) (hn : 0 < g.sum)
    (r : Nat) (s : Bool) (lo : Nat) :
    Alt (cross g h) r s lo ↔ Alt (drawDiff g h) r s lo := by
  induction r generalizing lo s with
  | zero => rfl
  | succ r ih => simp only [Alt, cross_sign g h he hn, ih]
theorem variation_probabilities (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (hn : 0 < g.sum) (r : Nat) (s : Bool)
    (a : Alt (cross g h) r s 0) : ∃ z, Alt (matchDiff g h) r z 0 :=
  variation_counts g h hg hh he r s ((cross_alt g h he hn _ _ _).mp a)
def atLeast (f : Nat → Int) (r : Nat) : Prop := r = 0 ∨ ∃ s, Alt f (r+1) s 0
def changeCount (f : Nat → Int) (r : Nat) : Prop :=
  atLeast f r ∧ ∀ q, atLeast f q → q ≤ r
theorem count_unique (f : Nat → Int) (r q : Nat)
    (hr : changeCount f r) (hq : changeCount f q) : r = q :=
  Nat.le_antisymm (hq.2 r hr.1) (hr.2 q hq.1)
theorem count_exists (f : Nat → Int) (n : Nat) (hb : ∀ r, atLeast f r → r ≤ n) :
    ∃ r, changeCount f r := by
  induction n with
  | zero => exact ⟨0, Or.inl rfl, hb⟩
  | succ n ih =>
    by_cases h : atLeast f (n+1)
    · exact ⟨n+1, h, hb⟩
    · apply ih
      intro r hr
      have hl := hb _ hr
      have he : r ≠ n+1 := by intro he; exact h (he ▸ hr)
      omega
theorem match_bound (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (k : Nat) (ha : ∀ i, i < k → m g i = m h i)
    (r : Nat) (hr : atLeast (matchDiff g h) r) : r ≤ g.sum/2-k := by
  rcases hr with rfl | ⟨s, h₁⟩
  · exact Nat.zero_le _
  have h₂ := alt_span (discrepancy_interval g h hg hh he k ha) _ _ _ h₁
  omega
theorem changes_transfer (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (r : Nat) (hr : atLeast (drawDiff g h) r) :
    atLeast (matchDiff g h) r := by
  rcases hr with rfl | ⟨s, h₁⟩
  · exact Or.inl rfl
  · exact Or.inr (variation_counts g h hg hh he _ s h₁)
theorem variation_bound (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) :
    ∃ r q, changeCount (drawDiff g h) r ∧ changeCount (matchDiff g h) q ∧
      r ≤ q ∧ q ≤ g.sum/2 := by
  have hb : ∀ q, atLeast (matchDiff g h) q → q ≤ g.sum/2 :=
    match_bound g h hg hh he 0 (fun i hi => by omega)
  obtain ⟨q, hq⟩ := count_exists _ _ hb
  have hd (r : Nat) (hr : atLeast (drawDiff g h) r) : r ≤ q :=
    hq.2 r (changes_transfer g h hg hh he r hr)
  obtain ⟨r, hr⟩ := count_exists _ _ hd
  exact ⟨r, q, hr, hq, hd _ hr.1, hb _ hq.1⟩
theorem cross_count (g h : List Nat) (he : g.sum = h.sum) (hn : 0 < g.sum) (r : Nat) :
    changeCount (cross g h) r ↔ changeCount (drawDiff g h) r := by
  simp only [changeCount, atLeast, cross_alt g h he hn]
theorem probability_bound (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (hn : 0 < g.sum) :
    ∃ r q, changeCount (cross g h) r ∧ changeCount (drawDiff g h) r ∧
      changeCount (matchDiff g h) q ∧ r ≤ q ∧ q ≤ g.sum/2 := by
  obtain ⟨r, q, hr, hq, hle, hb⟩ := variation_bound g h hg hh he
  exact ⟨r, q, (cross_count g h he hn _).mpr hr, hr, hq, hle, hb⟩
theorem first_discrepancy (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (hn : 0 < g.sum) (k : Nat)
    (ha : ∀ i, i < k → m g i = m h i) (hk : m g k ≠ m h k) :
    k ≤ g.sum/2 ∧ ∃ r q, changeCount (cross g h) r ∧ changeCount (drawDiff g h) r ∧
      changeCount (matchDiff g h) q ∧ r ≤ q ∧ q ≤ g.sum/2-k ∧ r ≤ g.sum/2-k := by
  have hne : matchDiff g h k ≠ 0 := by unfold matchDiff; omega
  have hle := (discrepancy_interval g h hg hh he k ha k hne).2
  obtain ⟨r, q, hc, hr, hq, hrq, _⟩ := probability_bound g h hg hh he hn
  have hb := match_bound g h hg hh he k ha q hq.1
  exact ⟨hle, r, q, hc, hr, hq, hrq, hb, Nat.le_trans hrq hb⟩
end Coupon.GraphVariation
namespace Coupon.Deletion
variable {α : Type}
def block (heads : List α) (tails : List (List α)) : List (List α) :=
  heads.flatMap fun a => tails.map (List.cons a)
def words (A : List α) : Nat → List (List α)
  | 0 => [[]]
  | s+1 => block A (words A s)
theorem mem_words (A : List α) (s : Nat) (w : List α) :
    w ∈ words A s ↔ w.length = s ∧ w ⊆ A := by
  induction s generalizing w with
  | zero => cases w <;> simp [words]
  | succ s ih =>
    cases w with
    | nil => simp [words, block]
    | cons x w =>
      simp [words, block, ih, List.cons_subset]
      grind
theorem block_nodup {P : List α} {W : List (List α)}
    (hp : P.Nodup) (hw : W.Nodup) : (block P W).Nodup := by
  induction P with
  | nil => simp [block]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hp
    change (W.map (List.cons x) ++ block xs W).Nodup
    refine List.nodup_append.mpr ⟨?_, ih hxs, ?_⟩
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact hw.imp (by simp)
    · intro a ha b hb he
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, t⟩ := List.mem_flatMap.mp hb
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp t
      cases he
      exact hx hy
theorem words_nodup {A : List α} (h : A.Nodup) (s : Nat) : (words A s).Nodup := by
  induction s with
  | zero => simp [words]
  | succ s ih => exact block_nodup h ih
def count (A : List α) (ok : List α → Bool) (s : Nat) : Nat :=
  (words A s).countP ok
def SupportOnly (ok : List α → Bool) : Prop :=
  ∀ u v : List α, (∀ a, a ∈ u ↔ a ∈ v) → ok u = ok v
def cuts : List α → List (List α)
  | [] => []
  | a :: w => w :: (cuts w).map (List.cons a)
theorem cuts_length (w : List α) : (cuts w).length = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [cuts, ih]
theorem saved (ok : List α → Bool) (h : SupportOnly ok) (w : List α) (good : ok w) :
    ∃ R : List α, R.Nodup ∧ R ⊆ w ∧ w.length ≤ R.length + (cuts w).countP ok := by
  induction w generalizing ok with
  | nil => exact ⟨[], by simp⟩
  | cons a w ih =>
    have fixed : SupportOnly (ok ∘ List.cons a) := by
      intro u v huv
      apply h
      intro b
      simp only [List.mem_cons, huv b]
    obtain ⟨R, hr, sub, bound⟩ := ih _ fixed good
    rw [cuts, List.countP_cons, List.countP_map, List.length_cons]
    by_cases ha : a ∈ w
    · have gw : ok w = true := by
        rw [h w (a :: w) (by intro b; simp only [List.mem_cons]; grind)]
        exact good
      refine ⟨R, hr, List.subset_cons_of_subset a sub, ?_⟩
      rw [ite_eq_left gw]
      omega
    · have ar : a ∉ R := fun hm => ha (sub hm)
      exact ⟨a :: R, List.nodup_cons.mpr ⟨ar, hr⟩, List.cons_subset_cons a sub,
        by rw [List.length_cons]; omega⟩
def sameSupport [DecidableEq α] (w v : List α) : Bool :=
  w.all (fun a => v.contains a) && v.all (fun a => w.contains a)
theorem sameSupport_iff [DecidableEq α] (w v : List α) :
    sameSupport w v = true ↔ ∀ a, a ∈ w ↔ a ∈ v := by
  simp only [sameSupport, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  exact ⟨fun ⟨f,g⟩ a => ⟨f a, g a⟩, fun h => ⟨fun a => (h a).mp, fun a => (h a).mpr⟩⟩
theorem preserving [DecidableEq α] (w A : List α) (sub : w ⊆ A) :
    w.length - A.length ≤ (cuts w).countP (sameSupport w) := by
  have stable : SupportOnly (sameSupport w) := by
    intro u v h
    rw [Bool.eq_iff_iff, sameSupport_iff, sameSupport_iff]
    simp only [h]
  obtain ⟨R, hr, rw', bound⟩ := saved (sameSupport w) stable w
    ((sameSupport_iff w w).mpr (fun _ => Iff.rfl))
  have size := hr.length_le_of_subset (rw'.trans sub)
  omega
theorem saved_total (ok : List α → Bool) (k : Nat) (W : List (List α))
    (h : ∀ w ∈ W, ok w → k ≤ (cuts w).countP ok) :
    k * W.countP ok ≤ (W.flatMap cuts).countP ok := by
  induction W with
  | nil => simp
  | cons w W ih =>
    have rest := ih (fun v hv => h v (by simp [hv]))
    rw [List.countP_cons, List.flatMap_cons, List.countP_append, Nat.mul_add]
    split
    · next hw => have := h w (by simp) hw; rw [Nat.mul_one]; omega
    · rw [Nat.mul_zero]; omega
theorem head_split (a : α) (ok : List α → Bool) (W : List (List α)) :
    ((W.map (List.cons a)).flatMap cuts).countP ok =
      W.countP ok + (W.flatMap cuts).countP (ok ∘ List.cons a) := by
  induction W with
  | nil => simp
  | cons w W ih =>
    simp only [List.map_cons, List.flatMap_cons, List.countP_append, cuts,
      List.countP_cons, List.countP_map, ih]
    omega
theorem reinsertion (A : List α) (ok : List α → Bool) (s : Nat) :
    ((words A s).flatMap cuts).countP ok = s * A.length * count A ok (s-1) := by
  induction s generalizing ok with
  | zero => simp [words, cuts]
  | succ s ih =>
    have blocks (P : List α) :
        ((block P (words A s)).flatMap cuts).countP ok =
        P.length * count A ok s +
          s * A.length * (block P (words A (s-1))).countP ok := by
      induction P with
      | nil => simp [block]
      | cons a P ip =>
        unfold block at *
        simp only [List.flatMap_cons, List.flatMap_append, List.countP_append,
          head_split, List.countP_map, ih, ip, List.length_cons]
        unfold count
        grind only
    rw [words, blocks, Nat.succ_sub_one]
    cases s with
    | zero => simp
    | succ s =>
      rw [Nat.succ_sub_one]
      change A.length * count A ok (s+1) + (s+1) * A.length * count A ok (s+1) = _
      grind only
theorem deletion (A : List α) (ok : List α → Bool) (h : SupportOnly ok) (s : Nat) :
    (s - A.length) * count A ok s ≤ s * A.length * count A ok (s-1) := by
  rw [← reinsertion]
  apply saved_total
  intro w hw good
  obtain ⟨len, sub⟩ := (mem_words A s w).mp hw
  obtain ⟨R, hr, rw', bound⟩ := saved ok h w good
  have size := hr.length_le_of_subset (rw'.trans sub)
  omega
def covers [DecidableEq α] (clauses : List (List α)) (w : List α) : Bool :=
  clauses.all fun C => C.any fun a => w.contains a
theorem covers_iff [DecidableEq α] (clauses : List (List α)) (w : List α) :
    covers clauses w = true ↔ ∀ C ∈ clauses, ∃ a ∈ C, a ∈ w := by
  simp [covers, List.all_eq_true, List.any_eq_true]
theorem covers_support [DecidableEq α] (clauses : List (List α)) :
    SupportOnly (covers clauses) := by
  intro u v h
  rw [Bool.eq_iff_iff, covers_iff, covers_iff]
  simp only [h]
def falling (d : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => d * falling (d-1) k
theorem falling_split (d a b : Nat) :
    falling d (a+b) = falling d a * falling (d-a) b := by
  induction a generalizing d with
  | zero => simp [falling]
  | succ a ih =>
    rw [Nat.succ_add, falling, ih, falling, Nat.mul_assoc]
    rw [show d-1-a = d-(a+1) by omega]
theorem falling_factorial {k d : Nat} (h : k ≤ d) :
    falling d k * falling (d-k) (d-k) = falling d d := by
  rw [← falling_split, Nat.add_sub_of_le h]
theorem deletion_product (A : List α) (ok : List α → Bool) (h : SupportOnly ok)
    (d r : Nat) :
    falling (d - A.length) r * count A ok d ≤
      falling d r * A.length ^ r * count A ok (d-r) := by
  induction r generalizing d with
  | zero => simp [falling]
  | succ r ih =>
    rw [falling, falling, Nat.pow_succ]
    have hstep := deletion A ok h d
    have hprod := ih (d-1)
    rw [show d - 1 - A.length = d - A.length - 1 by omega,
      show d-1-r = d-(r+1) by omega] at hprod
    calc
      _ = falling (d - A.length - 1) r * ((d - A.length) * count A ok d) := by ac_rfl
      _ ≤ falling (d - A.length - 1) r * (d * A.length * count A ok (d-1)) :=
        Nat.mul_le_mul_left _ hstep
      _ = d * A.length * (falling (d - A.length - 1) r * count A ok (d-1)) := by ac_rfl
      _ ≤ d * A.length * (falling (d-1) r * A.length ^ r * count A ok (d-(r+1))) :=
        Nat.mul_le_mul_left _ hprod
      _ = _ := by ac_rfl
theorem power_lower {z d r : Nat} (h : z ≤ d-r) : z^r ≤ falling d r := by
  induction r generalizing d with
  | zero => simp [falling]
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_comm, falling]
    exact Nat.mul_le_mul (by omega) (ih (by omega))
theorem deletion_power (A : List α) (ok : List α → Bool) (h : SupportOnly ok)
    {d₀ d L r : Nat} (hd : d₀ ≤ d) (hr : r ≤ 2*L) :
    (d₀ - 2*L - A.length)^r * count A ok d ≤
      falling d r * A.length ^ r * count A ok (d-r) := by
  apply Nat.le_trans _ (deletion_product A ok h d r)
  exact Nat.mul_le_mul_right _ (power_lower (by omega))
theorem cover_deletion [DecidableEq α] (A : List α) (clauses : List (List α))
    (s : Nat) :
    (s - A.length) * count A (covers clauses) s ≤
      s * A.length * count A (covers clauses) (s-1) :=
  deletion A _ (covers_support clauses) s
def sumTo (L : Nat) (f : Nat → Nat) : Nat :=
  match L with
  | 0 => 0
  | i+1 => sumTo i f + f (i+1)
theorem sum_mono (L : Nat) (f g : Nat → Nat)
    (h : ∀ i, 1 ≤ i → i ≤ L → f i ≤ g i) :
    sumTo L f ≤ sumTo L g := by
  induction L with
  | zero => exact Nat.le_refl _
  | succ L ih =>
    exact Nat.add_le_add (ih (fun i hi hi' => h i hi (by omega)))
      (h (L+1) (by omega) (Nat.le_refl _))
theorem mul_sum (a L : Nat) (f : Nat → Nat) :
    a * sumTo L f = sumTo L (fun i => a * f i) := by
  induction L with
  | zero => simp [sumTo]
  | succ L ih => rw [sumTo, Nat.mul_add, ih]; rfl
theorem sum_mul (L : Nat) (f : Nat → Nat) (a : Nat) :
    sumTo L f * a = sumTo L (fun i => f i * a) := by
  induction L with
  | zero => simp [sumTo]
  | succ L ih => rw [sumTo, Nat.add_mul, ih]; rfl
def scaledTerm (L N z i : Nat) : Nat :=
  falling L (L-i) * N^(L-i) * z^i
def insertTerm (L d : Nat) (D : Nat → Nat) (a b : Nat) : Nat :=
  falling L (L-a) * falling L (L-b) * falling d (a+b) * D (d-(a+b))
theorem insert_bound (A : List α) (ok : List α → Bool) (h : SupportOnly ok)
    {d₀ d L a b : Nat} (hd : d₀ ≤ d) (ha : a ≤ L) (hb : b ≤ L) :
    scaledTerm L A.length (d₀-2*L-A.length) a *
      scaledTerm L A.length (d₀-2*L-A.length) b * count A ok d ≤
      A.length^(2*L) * insertTerm L d (count A ok) a b := by
  have step := deletion_power A ok h hd (L := L) (r := a+b) (by omega)
  have powers : A.length^(L-a) * A.length^(L-b) * A.length^(a+b) = A.length^(2*L) := by
    rw [← Nat.pow_add, ← Nat.pow_add, show L-a+(L-b)+(a+b) = 2*L by omega]
  unfold scaledTerm insertTerm
  let t := falling L (L-a) * falling L (L-b) * A.length^(L-a) * A.length^(L-b)
  calc
    _ = t * ((d₀-2*L-A.length)^(a+b) * count A ok d) := by
      unfold t
      rw [Nat.pow_add]
      ac_rfl
    _ ≤ t * (falling d (a+b) * A.length^(a+b) * count A ok (d-(a+b))) :=
      Nat.mul_le_mul_left _ step
    _ = _ := by unfold t; rw [← powers]; ac_rfl
theorem truncated_square (A : List α) (ok : List α → Bool) (h : SupportOnly ok)
    {d₀ d : Nat} (hd : d₀ ≤ d) (L : Nat) :
    (sumTo L (scaledTerm L A.length (d₀-2*L-A.length)))^2 * count A ok d ≤
      A.length^(2*L) * sumTo L (fun a => sumTo L (insertTerm L d (count A ok) a)) := by
  rw [Nat.pow_two, sum_mul, sum_mul, mul_sum]
  apply sum_mono
  intro a _ ha
  rw [mul_sum, sum_mul, mul_sum]
  apply sum_mono
  intro b _ hb
  exact insert_bound A ok h hd ha hb
def extend (A : List α) : List (Option α) := none :: A.map some
theorem extend_nodup {A : List α} (h : A.Nodup) : (extend A).Nodup := by
  refine List.nodup_cons.mpr ⟨by simp, ?_⟩
  unfold List.Nodup
  rw [List.pairwise_map]
  exact h.imp (by simp)
def multiplicity : List (Option α) → Nat
  | [] => 0
  | none :: w => multiplicity w + 1
  | some _ :: w => multiplicity w
def strip : List (Option α) → List α
  | [] => []
  | none :: w => strip w
  | some a :: w => a :: strip w
def exactly (i : Nat) (ok : List α → Bool) (w : List (Option α)) : Bool :=
  (multiplicity w == i) && ok (strip w)
def required (ok : List α → Bool) (w : List (Option α)) : Bool :=
  decide (0 < multiplicity w) && ok (strip w)
def fac (i : Nat) := falling i i
theorem fac_succ (i : Nat) : fac (i+1) = (i+1) * fac i := by
  simp [fac, falling]
theorem quotient_factor {i L : Nat} (h : i ≤ L) :
    falling L (L-i) * fac i = fac L := by
  have e := falling_factorial (Nat.sub_le L i)
  rw [Nat.sub_sub_self h] at e
  exact e
theorem scaled_factor {i L : Nat} (h : i ≤ L) (N z : Nat) :
    scaledTerm L N z i * fac i = fac L * N^(L-i) * z^i := by
  unfold scaledTerm
  rw [← quotient_factor h]
  ac_rfl
theorem falling_zero {n k : Nat} (h : n < k) : falling n k = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [falling]
    cases n with
    | zero => simp
    | succ n => rw [ih (by omega), Nat.mul_zero]
theorem falling_head (n k : Nat) :
    (k+1) * falling n k + falling n (k+1) = falling (n+1) (k+1) := by
  rw [falling_split n k 1]
  simp only [falling, Nat.succ_sub_one, Nat.mul_one]
  by_cases h : k ≤ n
  · rw [Nat.mul_comm (falling n k), ← Nat.add_mul, show k+1+(n-k) = n+1 by omega]
  · rw [falling_zero (show n < k by omega)]
    simp
theorem marked_fresh (A : List α) (ok : List α → Bool) (n k : Nat) :
    fac k * count (extend A) (exactly k ok) n =
      falling n k * count A ok (n-k) := by
  induction n generalizing k ok with
  | zero =>
    cases k with
    | zero => simp [count, words, exactly, strip, multiplicity, fac, falling]
    | succ k => simp [count, words, exactly, multiplicity, falling]
  | succ n ih =>
    have old (P : List α) (j : Nat) :
        fac j * (block (P.map some) (words (extend A) n)).countP (exactly j ok) =
        falling n j * (block P (words A (n-j))).countP ok := by
      induction P with
      | nil => simp [block]
      | cons a P ip =>
        have t := ih (ok ∘ List.cons a) j
        change fac j * ((words (extend A) n).map (List.cons (some a)) ++
          block (P.map some) (words (extend A) n)).countP (exactly j ok) = _
        rw [List.countP_append, Nat.mul_add, ip, List.countP_map]
        change fac j * count (extend A) (exactly j (ok ∘ List.cons a)) n + _ =
          falling n j * ((words A (n-j)).map (List.cons a) ++
            block P (words A (n-j))).countP ok
        rw [t, List.countP_append, List.countP_map, Nat.mul_add]
        rfl
    change fac k * ((words (extend A) n).map (List.cons none) ++
      block (A.map some) (words (extend A) n)).countP (exactly k ok) = _
    rw [List.countP_append, Nat.mul_add, old, List.countP_map]
    cases k with
    | zero =>
      have e : exactly 0 ok ∘ List.cons none = fun _ => false := by
        funext w
        simp [exactly, multiplicity]
      rw [e, List.countP_false]
      simp [Function.const, falling, count, words]
    | succ k =>
      have e : exactly (k+1) ok ∘ List.cons none = exactly k ok := by
        funext w
        simp [exactly, multiplicity, strip]
      rw [e, fac_succ, Nat.mul_assoc, ← count, ih, Nat.succ_sub_succ_eq_sub, ← falling_head]
      change _ + falling n (k+1) * count A ok (n-(k+1)+1) = _
      by_cases h : k+1 ≤ n
      · rw [show n-(k+1)+1 = n-k by omega, ← Nat.mul_assoc, ← Nat.add_mul]
      · rw [falling_zero (by omega : n < k+1)]
        simp [Nat.mul_assoc]
theorem marked_pair (A : List α) (ok : List α → Bool) (d a b : Nat) :
    fac a * fac b * count (extend (extend A)) (exactly a (exactly b ok)) d =
      falling d (a+b) * count A ok (d-(a+b)) := by
  rw [Nat.mul_comm (fac a), Nat.mul_assoc, marked_fresh, Nat.mul_left_comm,
    marked_fresh, falling_split, Nat.sub_sub, Nat.mul_assoc]
theorem insert_eq (A : List α) (ok : List α → Bool) (d : Nat)
    {L a b : Nat} (ha : a ≤ L) (hb : b ≤ L) :
    insertTerm L d (count A ok) a b =
      (fac L)^2 * count (extend (extend A)) (exactly a (exactly b ok)) d := by
  unfold insertTerm
  rw [Nat.mul_assoc, ← marked_pair]
  calc
    _ = (falling L (L-a) * fac a) * (falling L (L-b) * fac b) *
        count (extend (extend A)) (exactly a (exactly b ok)) d := by ac_rfl
    _ = _ := by rw [quotient_factor ha, quotient_factor hb, Nat.pow_two]
theorem sum_add (L : Nat) (f g : Nat → Nat) :
    sumTo L (fun i => f i + g i) = sumTo L f + sumTo L g := by
  induction L with
  | zero => simp [sumTo]
  | succ L ih => simp only [sumTo, ih]; omega
theorem single_point (L k : Nat) (t : Bool) :
    sumTo L (fun i => if k = i ∧ t then 1 else 0) =
      if 0 < k ∧ k ≤ L ∧ t then 1 else 0 := by
  induction L with
  | zero => rw [sumTo]; grind
  | succ L ih =>
    rw [sumTo, ih]
    grind
theorem count_truncated (W : List (List (Option α))) (ok : List α → Bool) (L : Nat) :
    sumTo L (fun i => W.countP (exactly i ok)) ≤ W.countP (required ok) := by
  induction W with
  | nil => induction L <;> simp_all [sumTo]
  | cons w W ih =>
    have e (i : Nat) : (w :: W).countP (exactly i ok) =
        W.countP (exactly i ok) + if multiplicity w = i ∧ ok (strip w) then 1 else 0 := by
      rw [List.countP_cons]
      simp [exactly]
    simp only [e]
    rw [sum_add, single_point, List.countP_cons]
    apply Nat.add_le_add ih
    simp only [required, Bool.and_eq_true, decide_eq_true_eq]
    grind
theorem count_exact (W : List (List (Option α))) (a : Nat) (ok : List α → Bool) :
    W.countP (exactly a ok) =
      ((W.filter (fun w => multiplicity w == a)).map strip).countP ok := by
  rw [List.countP_map, List.countP_filter]
  simp only [Bool.and_comm]
  rfl
theorem pair_truncated (W : List (List (Option (Option α)))) (ok : List α → Bool)
    (L : Nat) :
    sumTo L (fun a => sumTo L (fun b => W.countP (exactly a (exactly b ok)))) ≤
      W.countP (required (required ok)) := by
  apply Nat.le_trans _ (count_truncated W (required ok) L)
  apply sum_mono
  intro a _ _
  simp only [count_exact W a]
  exact count_truncated _ ok L
theorem two_required (A : List α) (ok : List α → Bool) (h : SupportOnly ok)
    {d₀ d : Nat} (hd : d₀ ≤ d) (L : Nat) :
    (sumTo L (scaledTerm L A.length (d₀-2*L-A.length)))^2 * count A ok d ≤
      (fac L * A.length^L)^2 * count (extend (extend A)) (required (required ok)) d := by
  apply Nat.le_trans (truncated_square A ok h hd L)
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm L 2, Nat.mul_comm (fac L ^ 2), Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (pair_truncated (words (extend (extend A)) d) ok L))
  rw [mul_sum]
  apply sum_mono
  intro a _ ha
  rw [mul_sum]
  apply sum_mono
  intro b _ hb
  exact Nat.le_of_eq (insert_eq A ok d ha hb)
theorem mem_strip (w : List (Option α)) (a : α) : a ∈ strip w ↔ some a ∈ w := by
  induction w with
  | nil => simp [strip]
  | cons x w ih => cases x <;> simp [strip, ih]
theorem fresh_present (w : List (Option α)) : 0 < multiplicity w ↔ none ∈ w := by
  induction w with
  | nil => simp [multiplicity]
  | cons x w ih => cases x <;> simp [multiplicity, ih]
theorem required_pair_iff [DecidableEq α] (clauses : List (List α))
    (w : List (Option (Option α))) :
    required (required (covers clauses)) w = true ↔
      none ∈ w ∧ some none ∈ w ∧ ∀ C ∈ clauses, ∃ a ∈ C, some (some a) ∈ w := by
  simp only [required, Bool.and_eq_true, decide_eq_true_eq, fresh_present, covers_iff, mem_strip]
theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [fac_succ]
    exact Nat.mul_pos (Nat.succ_pos n) ih
theorem scale_pos {N : Nat} (hn : 0 < N) (L : Nat) : 0 < (fac L * N^L)^2 :=
  Nat.pow_pos (Nat.mul_pos (fac_pos L) (Nat.pow_pos hn))
theorem cover_two_required [DecidableEq α] (A : List α) (clauses : List (List α))
    {d₀ d : Nat} (hd : d₀ ≤ d) (L : Nat) :
    (sumTo L (scaledTerm L A.length (d₀-2*L-A.length)))^2 * count A (covers clauses) d ≤
      (fac L * A.length^L)^2 *
        count (extend (extend A)) (required (required (covers clauses))) d :=
  two_required A _ (covers_support clauses) hd L
end Coupon.Deletion
namespace Coupon.WordBridgeTest
open WordSeries Unions Real
noncomputable section
theorem factorial_eq (k : ℕ) : GraphVariation.factorial k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => rw [GraphVariation.factorial, Nat.factorial_succ, ih]
theorem stirling_eq (d k : ℕ) :
    GraphVariation.stirling d k = WordSeries.stirling d k := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    cases k with
    | zero => rfl
    | succ k => rw [GraphVariation.stirling, WordSeries.stirling, ih, ih]
theorem count_law (g : List ℕ) (hg : admissible g) :
    CountLaw g.sum (g.sum/2) (GraphVariation.m g) (successes g) := by
  intro d
  rw [GraphVariation.count_formula g hg d]
  simp only [factorial_eq, stirling_eq]
theorem graph_series (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum) (t : ℝ) :
    HasSum (fun d : ℕ => (g.sum:ℝ)^d *
      ((successes g d:ℝ) / GraphVariation.denominator g d) * t^d / d.factorial)
      (Q g.sum (g.sum/2) (GraphVariation.m g) (exp t - 1)) := by
  refine (probability_hasSum hn (count_law g hg) t).congr_fun ?_
  intro d
  rw [(GraphVariation.space g d).2, Nat.cast_pow, probability]
def good (g : List ℕ) : List (List ℕ) := by
  classical
  let A := List.range g.sum
  exact (Words.subsets A).filter (fun M =>
    decide (Words.covered (left g) (right g) (Words.seen (Words.complement A M))))
theorem good_mem (g M : List ℕ) : M ∈ good g ↔
    M.Sublist (List.range g.sum) ∧ Words.matching (left g) (right g) M := by
  simp only [good, List.mem_filter, Words.mem_subsets, decide_eq_true_eq,
    Words.covered_complement (left_mem g) (right_mem g)]
theorem good_nodup (g : List ℕ) : (good g).Nodup :=
  (Words.nodup_subsets List.nodup_range).filter _
theorem hist_good (g : List ℕ) (j : ℕ) : hist (good g) j = GraphVariation.m g j := by
  classical
  unfold hist good GraphVariation.m Words.matchings Words.count
  rw [List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro M _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq,
    Words.covered_complement (left_mem g) (right_mem g)]
theorem full_event (g : List ℕ) (p : ℝ) :
    event p (List.range g.sum) (Words.subsets (List.range g.sum)) = 1 :=
  event_total Words.subsets rfl (fun _ _ => rfl)
    (fun A M => (Words.mem_subsets A M).mp) _ List.nodup_range p
theorem graph_retention (g : List ℕ) (hg : admissible g) (t : ℝ) (ht : 0 ≤ t) :
    let p := 1-exp (-t)
    0 ≤ p ∧ p ≤ 1 ∧
    event p (List.range g.sum) (good g) =
      exp (-(g.sum:ℝ)*t) * Q g.sum (g.sum/2) (GraphVariation.m g) (exp t - 1) := by
  refine ⟨(keep_range ht).1, (keep_range ht).2, ?_⟩
  have e := event_formula (List.range g.sum) (good g)
    (fun M hM => Words.picked_sublist List.nodup_range ((good_mem g M).mp hM).1)
    (hist_good g) (GraphVariation.cutoff g hg) (by rw [List.length_range]; omega) t
  rw [List.length_range] at e
  exact e
def wt (g : List ℕ) (y : ℝ) (w : List Bool) : ℝ := by
  classical
  exact if ok g w then y^(w.count false) else 0
theorem count_bits (w : List Bool) : w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp <;> omega
open scoped Classical in
theorem wt_mask (g : List ℕ) (y : ℝ) (M : List ℕ)
    (hm : M ∈ Words.subsets (List.range g.sum)) :
    wt g y (Words.mask (List.range g.sum) M) =
      (if Words.covered (left g) (right g)
        (Words.seen (Words.complement (List.range g.sum) M)) then y^(g.sum-M.length) else 0) := by
  classical
  have z : (Words.mask (List.range g.sum) M).count true = M.length :=
    Words.mask_size _ M List.nodup_range ((Words.mem_subsets _ _).mp hm)
  have e := count_bits (Words.mask (List.range g.sum) M)
  rw [z, Words.mask_length, List.length_range] at e
  simp only [wt, mask_ok, Words.covered_complement (left_mem g) (right_mem g),
    ← Nat.sub_eq_of_eq_add e.symm]
theorem Q_masks (g : List ℕ) (hg : admissible g) (y : ℝ) :
    Q g.sum (g.sum/2) (GraphVariation.m g) y =
      ((CycleCount.words g.sum).map (wt g y)).sum := by
  classical
  have e := Words.masks_enum (List.range g.sum) List.nodup_range
  rw [List.length_range] at e
  rw [Q_by_support _ (good g) (hist_good g) (GraphVariation.cutoff g hg),
    ← e, List.map_map]
  have z := List.map_congr_left (l := Words.subsets (List.range g.sum)) (wt_mask g y)
  change _ = ((Words.subsets (List.range g.sum)).map
      (fun M => wt g y (Words.mask (List.range g.sum) M))).sum
  rw [z, List.sum_map_ite, List.sum_map_zero, add_zero]
  rfl
theorem same_valid (a b : Bool) (w : List Bool) :
    CycleCount.valid a b w = LogSwitch.valid a b w := by
  induction w generalizing a with
  | nil => rfl
  | cons c w ih => rw [CycleCount.valid, LogSwitch.valid, ih]
theorem same_cyclic (w : List Bool) :
    CycleCount.cyclic w = LogSwitch.cyclic w := by
  cases w with
  | nil => rfl
  | cons b w => exact same_valid b b w
theorem same_words (n : ℕ) :
    CycleCount.words n = LogSwitch.words n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [CycleCount.words, LogSwitch.words, ih]
theorem wt_append (g : List ℕ) (y : ℝ) (u v : List Bool) :
    wt (u.length::g) y (u++v) =
      LogSwitch.cyclicWeight y u * wt g y v := by
  classical
  simp only [wt, ok, List.length_append, Nat.le_add_right, true_and, List.take_left,
    List.drop_left, List.count_append, pow_add, same_cyclic, LogSwitch.cyclicWeight]
  by_cases e : ok g v <;> cases h : LogSwitch.cyclic u <;> simp [e]
theorem map_block (b : Bool) (P R : List (List Bool)) :
    block (P.map (b :: ·)) R = (block P R).map (b :: ·) := by
  simp [block, List.flatMap_map, List.map_flatMap, Function.comp_def]
theorem words_block (n m : ℕ) :
    CycleCount.words (n+m) = block (CycleCount.words n) (CycleCount.words m) := by
  induction n with
  | zero => simp [CycleCount.words, block]
  | succ n ih =>
    rw [Nat.succ_add, CycleCount.words, ih, CycleCount.words]
    have app (P R S : List (List Bool)) : block (P++R) S = block P S ++ block R S := by
      simp [block]
    rw [app, map_block, map_block]
theorem block_sum (g : List ℕ) (y : ℝ) (n : ℕ) (P R : List (List Bool))
    (size : ∀ u ∈ P, u.length = n) :
    ((block P R).map (wt (n::g) y)).sum =
      (P.map (LogSwitch.cyclicWeight y)).sum * (R.map (wt g y)).sum := by
  induction P with
  | nil => simp [block]
  | cons u P ih =>
    have e : block (u::P) R = R.map (u ++ ·) ++ block P R := by rfl
    have z : wt (n::g) y ∘ (u ++ ·) =
        fun v => LogSwitch.cyclicWeight y u * wt g y v := by
      rw [← size u (by simp)]
      funext v
      exact wt_append g y u v
    rw [e, List.map_append, List.sum_append, List.map_map, z,
      List.sum_map_mul_left, ih (fun w hw => size w (by simp [hw])),
      List.map_cons, List.sum_cons, add_mul]
theorem masks_product (g : List ℕ) (hg : admissible g) (y : ℝ) :
    ((CycleCount.words g.sum).map (wt g y)).sum = LogSwitch.coverProduct y g := by
  induction g with
  | nil => simp [CycleCount.words, wt, ok, LogSwitch.coverProduct]
  | cons n g ih =>
    have hn := (hg n (by simp)).2
    have htail : admissible g := fun i hi => hg i (by simp [hi])
    rw [List.sum_cons, words_block, block_sum _ _ _ _ _
      (fun u hu => (CycleCount.mem_words _ _).mp hu), same_words n, ih htail]
    cases n with
    | zero => omega
    | succ n =>
      rw [← LogSwitch.cycle_sum]
      simp [LogSwitch.coverProduct]
theorem Q_product (g : List ℕ) (hg : admissible g) (y : ℝ) :
    Q g.sum (g.sum/2) (GraphVariation.m g) y = LogSwitch.coverProduct y g :=
  (Q_masks g hg y).trans (masks_product g hg y)
theorem union_product (g h : List ℕ) (hg : admissible g) (hh : admissible h) (y : ℝ) :
    Q (g++h).sum ((g++h).sum/2) (GraphVariation.m (g++h)) y =
      Q g.sum (g.sum/2) (GraphVariation.m g) y * Q h.sum (h.sum/2) (GraphVariation.m h) y := by
  have both : admissible (g++h) := by
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact hg i h
    · exact hh i h
  rw [Q_product _ both, Q_product _ hg, Q_product _ hh]
  simp [LogSwitch.coverProduct]
theorem graph_series_product (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum) (t : ℝ) :
    HasSum (fun d : ℕ => (g.sum:ℝ)^d *
      ((successes g d:ℝ) / GraphVariation.denominator g d) * t^d / d.factorial)
      (LogSwitch.coverProduct (exp t - 1) g) := by
  rw [← Q_product g hg]
  exact graph_series g hg hn t
theorem graph_retention_product (g : List ℕ) (hg : admissible g) (t : ℝ) (ht : 0 ≤ t) :
    event (1-exp (-t)) (List.range g.sum) (good g) =
      exp (-(g.sum:ℝ)*t) * LogSwitch.coverProduct (exp t - 1) g := by
  rw [← Q_product g hg]
  exact (graph_retention g hg t ht).2.2
end
end Coupon.WordBridgeTest
namespace Coupon.SmallProbability
open Real LogSwitch Unions
noncomputable section
theorem log_step (x : ℝ) (hx : 0 < x) :
    1 ≤ (x + 1/2) * (log (x+1) - log x) := by
  have lo : 0 ≤ 1/(2*x+1) := by positivity
  have hi : 1/(2*x+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have b := Real.sum_range_le_log_div lo hi 1
  rw [show (1+1/(2*x+1))/(1-1/(2*x+1)) = (x+1)/x by
    rw [div_eq_iff (by linarith)]
    field_simp
    ring, Real.log_div (by positivity) hx.ne'] at b
  simp at b
  have h : 2/(2*x+1) ≤ log (x+1) - log x := by
    rw [div_eq_mul_inv]
    norm_num at b
    linarith
  have := (div_le_iff₀ (by positivity : 0 < 2*x+1)).mp h
  linarith
theorem factorial_bound (n : ℕ) (hn : 0 < n) :
    log (n.factorial : ℝ) ≤ 1 + ((n:ℝ)+1/2) * log n - n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.log_mul
      (by positivity) (by positivity)]
    linarith [log_step n (by exact_mod_cast hn)]
theorem poisson_mass (n : ℕ) (hn : 0 < n) :
    exp (-1) / √(n:ℝ) ≤ exp (-(n:ℝ)) * (n:ℝ)^n / n.factorial := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_exp, Real.log_sqrt h.le, Real.log_pow]
  linarith [factorial_bound n hn]
theorem power_sum (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) (hj : 1 ≤ j) :
    a^j+b^j ≤ (a+b)^j := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [pow_succ, pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (add_nonneg ha hb),
      show 0 ≤ a^j*b by positivity, show 0 ≤ b^j*a by positivity]
theorem pair_cap (g : List ℕ) (hg : admissible g) (a b : ℝ) :
    0 ≤ F a b g ∧ F a b g ≤ (a^2+b^2)^(g.sum/2) := by
  induction g with
  | nil => simp [F]
  | cons n g ih =>
    obtain ⟨h₀,h₁⟩ := hg n List.mem_cons_self
    have ht : admissible g := fun k hk => hg k (List.mem_cons_of_mem n hk)
    obtain ⟨lo,hi⟩ := ih ht
    have he : n = 2*(n/2) := by omega
    have hn : 0 ≤ a^n + b^n := by rw [he, pow_mul, pow_mul]; positivity
    have hb : a^n + b^n ≤ (a^2+b^2)^(n/2) := by
      have t := power_sum _ _ (sq_nonneg a) (sq_nonneg b) (n/2) (by omega)
      rw [← pow_mul, ← pow_mul, ← he] at t
      exact t
    rw [List.sum_cons, show (n+g.sum)/2=n/2+g.sum/2 by omega, pow_add]
    exact ⟨mul_nonneg hn lo, mul_le_mul hb hi lo (by positivity)⟩
theorem signed_counts :
    DrawExample.diff 83 = -4096 * (Nat.factorial 83 : ℤ) ∧
    DrawExample.diff 84 = 58060800 * (Nat.factorial 83 : ℤ) := by
  rw [DrawExample.real_output, DrawExample.real_output]
  set_option maxRecDepth 8000 in
  set_option maxHeartbeats 1500000 in
    decide +kernel
def prob (g : List ℕ) (d : ℕ) : ℝ := (successes g d:ℝ) / GraphVariation.denominator g d
theorem cap (g : List ℕ) (hg : admissible g) (t : ℝ) (ht : 0 < t) :
    exp (-(g.sum:ℝ)*t) * coverProduct (exp t-1) g ≤ (1-exp (-2*t))^(g.sum/2) := by
  have hy : 0 < exp t - 1 := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  rw [cover_eq_F hy]
  have h := (pair_cap g hg (U (exp t-1)) (V (exp t-1))).2
  apply (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans
  have hsum : U (exp t-1)^2 + V (exp t-1)^2 = exp (2*t) - 1 := by
    obtain ⟨s,p,_⟩ := root_relations hy
    rw [two_mul, Real.exp_add]
    nlinarith [congrArg (fun z : ℝ => z^2) s]
  have he := even_sum g hg
  have e : exp (-(g.sum:ℝ)*t) = exp (-2*t) ^ (g.sum/2) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    have hh : (g.sum:ℝ) = 2*((g.sum/2:ℕ):ℝ) := by exact_mod_cast (show g.sum=2*(g.sum/2) by omega)
    rw [hh]
    ring
  rw [hsum,e,← mul_pow,mul_sub,← Real.exp_add,show -2*t+2*t=0 by ring,Real.exp_zero,mul_one]
theorem single (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum)
    (d : ℕ) (t : ℝ) (ht : 0 < t) (hh : (g.sum:ℝ)*t=d) :
    exp (-(d:ℝ)) * (d:ℝ)^d / d.factorial * prob g d ≤ (1-exp (-2*t))^(g.sum/2) := by
  have S := WordBridgeTest.graph_series_product g hg hn t
  apply le_trans _ (cap g hg t ht)
  rw [neg_mul,hh]
  have single :
      (g.sum:ℝ)^d * prob g d * t^d / d.factorial ≤ coverProduct (exp t-1) g := by
    rw [← S.tsum_eq]
    apply S.summable.le_tsum d
    intro k _
    positivity
  have a := mul_le_mul_of_nonneg_left single (exp_pos (-(d:ℝ))).le
  convert a using 1
  rw [show (d:ℝ)^d = (g.sum:ℝ)^d*t^d by rw [← mul_pow,hh]]
  ring
theorem compact_cap (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum)
    (d : ℕ) (hd : 0 < d) (b : ℝ) (hdn : (d:ℝ) ≤ b * g.sum) :
    exp (-1) / √(d:ℝ) * prob g d ≤ exp (-(exp (-2*b)/2) * g.sum) := by
  have hp : 0 ≤ prob g d := by unfold prob; positivity
  have h : (0:ℝ) < g.sum := by exact_mod_cast hn
  let t := (d:ℝ)/g.sum
  have ht : 0 < t := by unfold t; positivity
  have hb' : t ≤ b := (div_le_iff₀ h).mpr hdn
  have hh : (g.sum:ℝ)*t=d := mul_div_cancel₀ _ h.ne'
  apply (mul_le_mul_of_nonneg_right (poisson_mass d hd) hp).trans
  apply (single g hg hn d t ht hh).trans
  have he := even_sum g hg
  have he' : (g.sum:ℝ) = 2*((g.sum/2:ℕ):ℝ) := by
    exact_mod_cast (show g.sum=2*(g.sum/2) by omega)
  rw [show -(exp (-2*b)/2) * g.sum = ((g.sum/2:ℕ):ℝ) * -exp (-2*b) by rw [he']; ring,
      Real.exp_natCast_mul]
  apply pow_le_pow_left₀ (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))
  linarith [exp_le_exp.mpr (show -2*b ≤ -2*t by linarith), Real.add_one_le_exp (-exp (-2*b))]
theorem exponential (b : ℝ) (hb : 0 < b) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ g : List ℕ, admissible g → 0 < g.sum →
      ∀ d : ℕ, 0 < d → (d:ℝ) ≤ b * g.sum → prob g d ≤ C * exp (-c * g.sum) := by
  let c := exp (-2*b)/4
  have hc : 0 < c := by unfold c; positivity
  refine ⟨b / (c * exp (-1)), c, by positivity, hc, ?_⟩
  intro g hg hn d hd hd'
  have h := compact_cap g hg hn d hd b hd'
  have he : exp (-(exp (-2*b)/2) * g.sum) * exp (c*g.sum) = exp (-c*g.sum) := by
    rw [← Real.exp_add]; congr 1; unfold c; ring
  have hs : √(d:ℝ) ≤ (d:ℝ) := by
    have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ d by positivity)]
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  calc
    prob g d ≤ (√(d:ℝ) / exp (-1)) * exp (-(exp (-2*b)/2) * g.sum) := by
      have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ √(d:ℝ) / exp (-1) by positivity)
      convert h' using 1
      field_simp
    _ ≤ (b / (c * exp (-1)) * exp (c*g.sum)) * exp (-(exp (-2*b)/2) * g.sum) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      have hh : c * √(d:ℝ) ≤ b * exp (c*g.sum) := by
        calc
          _ ≤ c * (b*g.sum) := mul_le_mul_of_nonneg_left (hs.trans hd') hc.le
          _ = b * (c*g.sum) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (c*g.sum)]) hb.le
      field_simp
      linarith
    _ = _ := by rw [← he]; ring
end
end Coupon.SmallProbability
namespace Coupon.ProbabilityBridge
open Real Unions SeriesCoefficient
noncomputable section
def probability (g : List ℕ) (d : ℕ) :=
  (successes g d:ℝ) / GraphVariation.denominator g d
def coefficient (g : List ℕ) (d : ℕ) :=
  iteratedDeriv d (fun t : ℝ => LogSwitch.coverProduct (exp t-1) g) 0 / (d.factorial:ℝ)
theorem counting (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum) (d : ℕ) :
    coefficient g d = scale g.sum d * probability g d := by
  refine taylor (a := fun i => scale g.sum i * probability g i) (f := fun t => LogSwitch.coverProduct (exp t-1) g) ?_ d
  intro t
  have h := WordBridgeTest.graph_series_product g hg hn t
  apply h.congr
  intro s
  apply Finset.sum_congr rfl
  intro j _
  unfold scale probability
  ring
theorem bridge (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum)
    {P : ℂ → ℂ} (hP : Differentiable ℂ P)
    (he : ∀ t : ℝ, P t = (LogSwitch.coverProduct (exp t-1) g:ℂ)) :
    Represents P g.sum (probability g) :=
  of_real hP (WordBridgeTest.graph_series_product g hg hn) he
theorem exponential_comparison {g h : List ℕ} (hg : admissible g) (hh : admissible h)
    (hn : 0 < g.sum) (eq : h.sum = g.sum) (d : ℕ) (r : ℝ) :
    exp r * coefficient h d < coefficient g d ↔
      exp r * probability h d < probability g d := by
  rw [counting g hg hn,counting h hh (by omega),eq,mul_left_comm (exp r)]
  exact mul_lt_mul_iff_right₀ (scale_pos hn d)
theorem coefficient_pos {g : List ℕ} (hg : admissible g) (hn : 0 < g.sum) (d : ℕ) :
    0 < coefficient g d ↔ 0 < probability g d := by
  rw [counting g hg hn]
  exact mul_pos_iff_of_pos_left (scale_pos hn d)
theorem log_ratio {g h : List ℕ} (hg : admissible g) (hh : admissible h)
    (hn : 0 < g.sum) (eq : h.sum = g.sum) (d : ℕ)
    (hp : 0 < coefficient g d) (hq : 0 < coefficient h d) :
    exp (log (coefficient g d) - log (coefficient h d)) =
      probability g d / probability h d := by
  rw [exp_sub,exp_log hp,exp_log hq,counting g hg hn,counting h hh (by omega),eq,
    mul_div_mul_left _ _ (scale_pos hn d).ne']
theorem gap {g h : List ℕ} (hg : admissible g) (hh : admissible h)
    (hn : 0 < g.sum) (eq : h.sum = g.sum) (d : ℕ)
    (hp : 0 < coefficient g d) (hq : 0 < coefficient h d) (r : ℝ) :
    r ≤ log (coefficient g d) - log (coefficient h d) ↔
      exp r * probability h d ≤ probability g d := by
  have hv := (coefficient_pos hh (by omega) d).mp hq
  rw [← exp_le_exp, log_ratio hg hh hn eq d hp hq, le_div_iff₀ hv]
end
end Coupon.ProbabilityBridge
namespace Coupon
open Lean.Grind
variable {R : Type} [Lean.Grind.CommRing R]
def cycle (y : R) : Nat → R
  | 0 => 2
  | 1 => y
  | r+2 => y*(cycle y (r+1) + cycle y r)
theorem trace (y u v : R) (a : u+v = y) (b : u*v = -y) (r : Nat) :
    cycle y r = u^r + v^r := by
  induction r using Nat.strongRecOn with
  | ind r hyp =>
    match r with
    | 0 => simp only [cycle, Lean.Grind.Semiring.pow_zero]; grind only
    | 1 => simp only [cycle, Lean.Grind.Semiring.pow_one]; exact a.symm
    | n+2 =>
      rw [cycle, hyp n (by omega), hyp (n+1) (by omega)]
      have hu : u*u = y*(u+1) := by grind only
      have hv : v*v = y*(v+1) := by grind only
      simp only [Lean.Grind.Semiring.pow_succ]
      grind only
theorem paired (y u v : R) (a : u+v = y) (b : u*v = -y) (j r : Nat) :
    v^(j+j)*u^(r+(j+j)) + u^(j+j)*v^(r+(j+j)) =
      y^(j+j)*cycle y r := by
  have key : u^(j+j)*v^(j+j) = y^(j+j) := by
    rw [← Lean.Grind.CommSemiring.mul_pow, b]
    have neg : (-y)^j * (-y)^j = y^j * y^j := by
      rw [← Lean.Grind.CommSemiring.mul_pow, ← Lean.Grind.CommSemiring.mul_pow, show -y * -y = y*y by grind only]
    rw [Lean.Grind.Semiring.pow_add, Lean.Grind.Semiring.pow_add, neg]
  rw [trace y u v a b r, Lean.Grind.Semiring.pow_add u r, Lean.Grind.Semiring.pow_add v r, ← key]
  grind only
theorem midpoint (y u v : R) (b : u*v = -y) (j : Nat) :
    u^(j+j)*v^(j+j) = y^(j+j) := by
  rw [← Lean.Grind.CommSemiring.mul_pow, b, Lean.Grind.Semiring.pow_add, Lean.Grind.Semiring.pow_add,
      ← Lean.Grind.CommSemiring.mul_pow, ← Lean.Grind.CommSemiring.mul_pow, show -y * -y = y*y by grind only]
def pairs : List Nat → List (Nat × Nat)
  | [] => [(0,0)]
  | r::rs => (pairs rs).map (fun (i,j) => (r+i,j)) ++
      (pairs rs).map (fun (i,j) => (i,r+j))
def termSum (w : Nat × Nat → R) : List (Nat × Nat) → R
  | [] => 0
  | p::ps => w p + termSum w ps
theorem sum_append (w : Nat × Nat → R) (ps qs : List (Nat × Nat)) :
    termSum w (ps ++ qs) = termSum w ps + termSum w qs := by
  induction ps with
  | nil => simp only [List.nil_append, termSum]; grind only
  | cons p ps ih => rw [List.cons_append, termSum, termSum, ih]; grind only
theorem term_map (w : Nat × Nat → R) (f : Nat × Nat → Nat × Nat)
    (s : R) (h : ∀ p, w (f p) = s*w p) (ps : List (Nat × Nat)) :
    termSum w (ps.map f) = s * termSum w ps := by
  induction ps with
  | nil => simp only [List.map_nil, termSum]; grind only
  | cons p ps ih => rw [List.map_cons, termSum, h, ih, termSum]; grind only
def coverProduct (y : R) : List Nat → R
  | [] => 1
  | r::rs => cycle y r * coverProduct y rs
theorem expand (y u v : R) (a : u+v = y) (b : u*v = -y) (rs : List Nat) :
    coverProduct y rs = termSum (fun (i,j) => u^i * v^j) (pairs rs) := by
  induction rs with
  | nil => simp only [coverProduct, pairs, termSum, Lean.Grind.Semiring.pow_zero]; grind only
  | cons r rs ih =>
    rw [coverProduct, trace y u v a b r, ih, pairs, sum_append]
    rw [term_map _ _ (u^r) (by intro p; cases p; simp only [Lean.Grind.Semiring.pow_add]; grind only)]
    rw [term_map _ _ (v^r) (by intro p; cases p; simp only [Lean.Grind.Semiring.pow_add]; grind only)]
    grind only
end Coupon
namespace Coupon.SharpRolle
open Filter Set RolleZeros
open scoped Topology
noncomputable section
variable {I : Domains}
theorem sharp {r : ℕ} {H : Frame} (hc : ∀ n, (I n).OrdConnected)
    (hp : ∀ n, ∀ x ∈ I n, 0 < x) (u : Good I r H) :
    ∀ᶠ n in atTop, ∀ a x, Roots (I n) (mix r H a n) (r+1) x → ∀ i ≤ r, a i = 0 := by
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
theorem bound {r : ℕ} {ε : Frame}
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ x ∈ I n, 0 < x)
    (small : ∀ i ≤ r, Small I r (ε i)) :
    ∀ᶠ n in atTop, ∀ (a x : ℕ → ℝ), Roots (I n)
      (fun y => ∑ i ∈ Finset.range (r+1), a i * y^i * (1 + ε i n y)) (r+1) x →
        ∀ i ≤ r, a i = 0 :=
  sharp hc hp (good_errors hp small)
end
end Coupon.SharpRolle
namespace Coupon.DrawGrid
open Set RolleZeros
open scoped Classical
noncomputable section
def Crossing (s : ℕ → ℝ) (a b : ℕ) : Prop :=
  a < b ∧ s a * s b < 0 ∧ ∀ i, a < i → i < b → s i = 0
def Reversal (s : ℕ → ℝ) (b : ℕ) : Prop := ∃ a, Crossing s a b
def InWindow (s : ℕ → ℝ) (L U b : ℕ) : Prop :=
  ∃ a, L ≤ a ∧ Crossing s a b ∧ b ≤ U
variable {s : ℕ → ℝ} {a b c d L U r : ℕ} {J : Set ℝ} {f : ℝ → ℝ} {w : ℕ → ℝ}
theorem ends (h : Crossing s a b) : s a ≠ 0 ∧ s b ≠ 0 := by
  have u := h.2.1.ne
  exact ⟨fun e => u (by rw [e,zero_mul]),fun e => u (by rw [e,mul_zero])⟩
theorem ordered (h : Crossing s a b) (k : Crossing s c d) (lt : b < d) :
    b ≤ c := by
  by_contra! ne
  exact (ends h).2 (k.2.2 b ne lt)
theorem unique (h : Crossing s a b) (k : Crossing s c b) : a = c := by
  rcases lt_trichotomy a c with l|e|l
  · exact ((ends k).1 (h.2.2 _ l k.1)).elim
  · exact e
  · exact ((ends h).1 (k.2.2 _ l h.1)).elim
theorem detect (ab : a < b) (opp : s a * s b < 0) :
    ∃ c d, a ≤ c ∧ Crossing s c d ∧ d ≤ b := by
  have e : ∃ k, a < k ∧ s a * s k < 0 := ⟨b,ab,opp⟩
  let d := Nat.find e
  obtain ⟨ad,h⟩ := Nat.find_spec e
  have z : s a ≠ 0 := fun u => opp.ne (by rw [u,zero_mul])
  let c := Nat.findGreatest (fun k => s k ≠ 0) (d-1)
  have ac : a ≤ c := Nat.le_findGreatest (show a ≤ d-1 by omega) z
  have cd : c ≤ d-1 := Nat.findGreatest_le _
  have nz : s c ≠ 0 := Nat.findGreatest_spec (P := fun k => s k ≠ 0) (by omega : a ≤ d-1) z
  have nn : 0 ≤ s a * s c := by
    rcases ac.eq_or_lt with eq|lt
    · rw [← eq]; exact mul_self_nonneg _
    · by_contra! v
      have l : d ≤ c := Nat.find_min' e ⟨lt,v⟩
      omega
  have pos : 0 < s a * s c := lt_of_le_of_ne nn (mul_ne_zero z nz).symm
  refine ⟨c,d,ac,⟨by omega,?_,?_⟩,Nat.find_min' e ⟨ab,opp⟩⟩
  · apply (mul_lt_mul_iff_right₀ (sq_pos_of_ne_zero z)).mp
    rw [mul_zero,show (s a)^2*(s c*s d) = (s a*s c)*(s a*s d) by ring]
    exact mul_neg_of_pos_of_neg pos h
  · intro k ck kd
    exact by_contra (Nat.findGreatest_is_greatest (P := fun k => s k ≠ 0) (n := d-1) ck (by omega))
def Models (s : ℕ → ℝ) (J : Set ℝ) (f : ℝ → ℝ) (w : ℕ → ℝ) (L U : ℕ) :=
  J.OrdConnected ∧ ContinuousOn f J ∧ StrictAntiOn w (Icc L U) ∧
    ∀ i ∈ Icc L U, w i ∈ J ∧ ∃ t : ℝ, 0 < t ∧ f (w i) = t * s i
theorem root (m : Models s J f w L U) (l : L ≤ a) (u : b ≤ U) (h : Crossing s a b) :
    ∃ y ∈ J, f y = 0 ∧ w b < y ∧ y < w a := by
  have ha : a ∈ Icc L U := ⟨l,h.1.le.trans u⟩
  have hb : b ∈ Icc L U := ⟨l.trans h.1.le,u⟩
  obtain ⟨ma,t,pt,ea⟩ := m.2.2.2 a ha
  obtain ⟨mb,v,pv,eb⟩ := m.2.2.2 b hb
  have le := (m.2.2.1 ha hb h.1).le
  have sub := m.1.out mb ma
  have cont := m.2.1.mono sub
  have n : f (w b)*f (w a) < 0 := by
    rw [ea,eb,show v*s b*(t*s a) = (v*t)*(s a*s b) by ring]
    exact mul_neg_of_pos_of_neg (mul_pos pv pt) h.2.1
  have z : (0:ℝ) ∈ f '' Ioo (w b) (w a) := by
    rcases mul_neg_iff.mp n with q|q
    · exact intermediate_value_Ioo' le cont ⟨q.2,q.1⟩
    · exact intermediate_value_Ioo le cont ⟨q.1,q.2⟩
  obtain ⟨y,hy,e⟩ := z
  exact ⟨y,sub (Ioo_subset_Icc_self hy),e,hy⟩
theorem list_roots (m : Models s J f w L U) (p : ℕ) (x : ℕ → ℕ)
    (mem : ∀ i < p, InWindow s L U (x i)) (lt : ∀ i, i+1 < p → x (i+1) < x i) :
    ∃ y, Roots J f p y ∧ ∀ i < p, ∃ a, L ≤ a ∧ Crossing s a (x i) ∧
      w (x i) < y i ∧ y i < w a := by
  have pick (i : ℕ) : ∃ t, i < p → (t ∈ J ∧ f t = 0) ∧
      ∃ a, L ≤ a ∧ Crossing s a (x i) ∧ w (x i) < t ∧ t < w a := by
    by_cases h : i < p
    · obtain ⟨a,ha,k,u⟩ := mem i h
      obtain ⟨t,ht,e,l,r⟩ := root m ha u k
      exact ⟨t,fun _ => ⟨⟨ht,e⟩,a,ha,k,l,r⟩⟩
    · exact ⟨0,fun t => (h t).elim⟩
  choose y hy using pick
  refine ⟨y,⟨fun i hi => (hy i hi).1,?_⟩,fun i hi => (hy i hi).2⟩
  intro i hi
  obtain ⟨a,ha,k,_,h⟩ := (hy i (by omega)).2
  obtain ⟨b,hb,j,l,_⟩ := (hy (i+1) hi).2
  have e := ordered j k (lt i hi)
  obtain ⟨_,_,_,u⟩ := mem i (by omega)
  have au := k.1.le.trans u
  exact h.trans_le ((m.2.2.1.antitoneOn
    (show x (i+1) ∈ Icc L U from ⟨hb.trans j.1.le,e.trans au⟩)
    ⟨ha,au⟩ e).trans l.le)
def AtMost (J : Set ℝ) (f : ℝ → ℝ) (r : ℕ) := ∀ y, ¬ Roots J f (r+1) y
theorem near (m : Models s J f w L U) (bound : AtMost J f r) (u : b ≤ U)
    (low : L + (r+1) ≤ b) (h : Crossing s a b) : b ≤ a + (r+1) := by
  by_contra! large
  apply bound (fun i => w (b-1-i))
  constructor
  · intro i hi
    have sub := m.2.2.2 (b-1-i) ⟨by omega,by omega⟩
    obtain ⟨t,_,e⟩ := sub.2
    exact ⟨sub.1,by rw [e,h.2.2 _ (by omega) (by omega),mul_zero]⟩
  · intro i hi
    exact m.2.2.1 ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega)
theorem in_band (m : Models s J f w L U) (bound : AtMost J f r)
    (tail : ∀ i, U ≤ i → 0 < s i) (low : L + (r+1) ≤ b) (h : Crossing s a b) :
    L ≤ a ∧ b ≤ U ∧ b ≤ a + (r+1) := by
  have u : b ≤ U := by
    by_contra! l
    by_cases k : U ≤ a
    · exact (not_lt_of_ge (mul_pos (tail a k) (tail b l.le)).le) h.2.1
    · exact (tail U le_rfl).ne' (h.2.2 _ (by omega) l)
  have dist := near m bound u low h
  exact ⟨by omega,u,dist⟩
theorem from_end (m : Models s J f w L U) (bound : AtMost J f r)
    (tail : ∀ i, U ≤ i → 0 < s i) (p : ℕ) (x : ℕ → ℕ)
    (mem : ∀ i < p, L + (r+1) ≤ x i ∧ Reversal s (x i))
    (lt : ∀ i, i+1 < p → x (i+1) < x i) :
    ∃ y, Roots J f p y ∧ ∀ i < p, ∃ a, Crossing s a (x i) ∧
      x i ≤ a + (r+1) ∧ w (x i) < y i ∧ y i < w a := by
  have all (i : ℕ) (hi : i < p) : InWindow s L U (x i) := by
    obtain ⟨l,a,h⟩ := mem i hi
    obtain ⟨ha,u,_⟩ := in_band m bound tail l h
    exact ⟨a,ha,h,u⟩
  obtain ⟨y,hy,h⟩ := list_roots m p x all lt
  refine ⟨y,hy,?_⟩
  intro i hi
  obtain ⟨a,_,ha,q⟩ := h i hi
  exact ⟨a,ha,(in_band m bound tail (mem i hi).1 ha).2.2,q⟩
theorem upper (m : Models s J f w L U) (bound : AtMost J f r)
    (tail : ∀ i, U ≤ i → 0 < s i) (x : ℕ → ℕ)
    (mem : ∀ i < r+1, L + (r+1) ≤ x i ∧ Reversal s (x i))
    (lt : ∀ i, i+1 < r+1 → x (i+1) < x i) : False := by
  obtain ⟨y,hy,_⟩ := from_end m bound tail _ x mem lt
  exact bound y hy
theorem cardinal (m : Models s J f w L U) (bound : AtMost J f r)
    (tail : ∀ i, U ≤ i → 0 < s i) (S : Finset ℕ)
    (sub : ∀ b ∈ S, L + (r+1) ≤ b ∧ Reversal s b) : S.card ≤ r := by
  by_contra! large
  let emb := S.orderEmbOfFin (rfl : S.card = S.card)
  let x := fun i : ℕ => if h : i < r+1 then emb ⟨r-i,by omega⟩ else 0
  apply upper m bound tail x
  · intro i hi
    apply sub
    simp only [x,dite_eq_left hi]
    exact S.orderEmbOfFin_mem _ _
  · intro i hi
    simp only [x,dite_eq_left hi,dite_eq_left (show i < r+1 by omega)]
    exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
theorem at_most_tail (m : Models s J f w L U) (bound : AtMost J f r)
    (tail : ∀ i, U ≤ i → 0 < s i) (B : ℕ) (low : L + (r+1) ≤ B) :
    ∃ S : Finset ℕ, S.card ≤ r ∧ ∀ b, b ∈ S ↔ B ≤ b ∧ Reversal s b := by
  let S := (Finset.Icc B U).filter (Reversal s)
  have exactS (b : ℕ) : b ∈ S ↔ B ≤ b ∧ Reversal s b := by
    constructor
    · intro v
      obtain ⟨i,e⟩ := Finset.mem_filter.mp v
      exact ⟨(Finset.mem_Icc.mp i).1,e⟩
    · rintro ⟨le,a,h⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨le,(in_band m bound tail (low.trans le) h).2.1⟩,a,h⟩
  refine ⟨S,cardinal m bound tail S ?_,exactS⟩
  intro b hb
  obtain ⟨l,v⟩ := (exactS b).mp hb
  exact ⟨low.trans l,v⟩
theorem at_most_window (m : Models s J f w L U) (bound : AtMost J f r) :
    ((Finset.Icc L U).filter (InWindow s L U)).card ≤ r := by
  let S := (Finset.Icc L U).filter (InWindow s L U)
  change S.card ≤ r
  by_contra! large
  let emb := S.orderEmbOfFin (rfl : S.card = S.card)
  let x := fun i : ℕ => if h : i < r+1 then emb ⟨r-i,by omega⟩ else 0
  have mem (i : ℕ) (hi : i < r+1) : InWindow s L U (x i) := by
    have h : x i ∈ S := by
      simp only [x,dite_eq_left hi]
      exact S.orderEmbOfFin_mem _ _
    exact (Finset.mem_filter.mp h).2
  have lt (i : ℕ) (hi : i+1 < r+1) : x (i+1) < x i := by
    simp only [x,dite_eq_left hi,dite_eq_left (show i < r+1 by omega)]
    exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
  obtain ⟨y,hy,_⟩ := list_roots m _ x mem lt
  exact bound y hy
end
end Coupon.DrawGrid
namespace Coupon.CompactDraw
open Set DrawGrid
open scoped Classical
noncomputable section
def reversals (s : ℕ → ℝ) (n : ℕ) (a b : ℝ) :=
  {d : ℕ | ∃ c, Crossing s c d ∧ (c:ℝ)/n ∈ Icc a b ∧ (d:ℝ)/n ∈ Icc a b}
variable {s : ℕ → ℝ} {n : ℕ} {a b : ℝ} {f : ℂ → ℂ}
theorem discrete (hn : 0 < n) (hb : 0 ≤ b) (d : ℕ) :
    d ∈ reversals s n a b ↔ InWindow s ⌈a*n⌉₊ ⌊b*n⌋₊ d := by
  have p : (0:ℝ) < n := by positivity
  constructor
  · rintro ⟨c,h,l,u⟩
    exact ⟨c,Nat.ceil_le.mpr ((le_div_iff₀ p).mp l.1),h,Nat.le_floor ((div_le_iff₀ p).mp u.2)⟩
  · rintro ⟨c,l,h,u⟩
    have e := div_le_div_of_nonneg_right (show (c:ℝ) ≤ d by exact_mod_cast h.1.le) p.le
    have q := (le_div_iff₀ p).mpr (Nat.ceil_le.mp l)
    have t := (div_le_iff₀ p).mpr ((Nat.le_floor_iff (mul_nonneg hb p.le)).mp u)
    exact ⟨c,h,⟨q,e.trans t⟩,q.trans e,t⟩
theorem finite (hn : 0 < n) (hb : 0 ≤ b) : (reversals s n a b).Finite := by
  apply (finite_Iic ⌊b*n⌋₊).subset
  intro d hd
  obtain ⟨_,_,_,u⟩ := (discrete hn hb d).mp hd
  exact u
def Interpolates (s : ℕ → ℝ) (n : ℕ) (a b : ℝ) (f : ℂ → ℂ) :=
  (∀ x ∈ Icc a b, (f (x:ℂ)).im = 0) ∧
    ∀ d : ℕ, (d:ℝ)/n ∈ Icc a b → ∃ t : ℝ, 0 < t ∧ (f ((d:ℂ)/n)).re = t*s d
theorem interval_root (hn : 0 < n) (m : Interpolates s n a b f)
    (cont : ContinuousOn (fun t : ℝ => (f (t:ℂ)).re) (Icc a b))
    {c d : ℕ} (h : Crossing s c d) (l : (c:ℝ)/n ∈ Icc a b) (u : (d:ℝ)/n ∈ Icc a b) :
    ∃ t ∈ Ioo ((c:ℝ)/n) ((d:ℝ)/n), f (t:ℂ) = 0 := by
  let F := fun t : ℝ => (f (t:ℂ)).re
  have e (i : ℕ) (v : (i:ℝ)/n ∈ Icc a b) : ∃ t : ℝ, 0 < t ∧ F ((i:ℝ)/n) = t*s i := by
    simpa [F] using m.2 i v
  obtain ⟨t,pt,et⟩ := e c l
  obtain ⟨v,pv,ev⟩ := e d u
  have p : (0:ℝ) < n := by positivity
  have le := div_le_div_of_nonneg_right (show (c:ℝ) ≤ d by exact_mod_cast h.1.le) p.le
  have sub : Icc ((c:ℝ)/n) ((d:ℝ)/n) ⊆ Icc a b := Icc_subset_Icc l.1 u.2
  have neg : F (c/n)*F (d/n) < 0 := by
    rw [et,ev,show t*s c*(v*s d)=(t*v)*(s c*s d) by ring]
    exact mul_neg_of_pos_of_neg (mul_pos pt pv) h.2.1
  have z : (0:ℝ) ∈ F '' Ioo ((c:ℝ)/n) ((d:ℝ)/n) := by
    rcases mul_neg_iff.mp neg with q|q
    · exact intermediate_value_Ioo' le (cont.mono sub) ⟨q.2,q.1⟩
    · exact intermediate_value_Ioo le (cont.mono sub) ⟨q.1,q.2⟩
  obtain ⟨y,hy,eq⟩ := z
  exact ⟨y,hy,Complex.ext eq (m.1 _ (sub (Ioo_subset_Icc_self hy)))⟩
theorem inject (hn : 0 < n) (m : Interpolates s n a b f)
    (cont : ContinuousOn (fun t : ℝ => (f (t:ℂ)).re) (Icc a b))
    (fin : {x : ℝ | x ∈ Icc a b ∧ f (x:ℂ) = 0}.Finite) :
    (reversals s n a b).ncard ≤ {x : ℝ | x ∈ Icc a b ∧ f (x:ℂ) = 0}.ncard := by
  have pick (i : ℕ) : ∃ t : ℝ, i ∈ reversals s n a b → (t ∈ Icc a b ∧ f (t:ℂ) = 0) ∧
      ∃ c, Crossing s c i ∧ t ∈ Ioo ((c:ℝ)/n) ((i:ℝ)/n) := by
    by_cases h : i ∈ reversals s n a b
    · obtain ⟨c,v,l,u⟩ := h
      obtain ⟨t,ht,e⟩ := interval_root hn m cont v l u
      exact ⟨t,fun _ => ⟨⟨⟨l.1.trans ht.1.le,ht.2.le.trans u.2⟩,e⟩,c,v,ht⟩⟩
    · exact ⟨0,fun i => (h i).elim⟩
  choose y hy using pick
  apply Set.ncard_le_ncard_of_injOn y (fun i hi => (hy i hi).1) _ fin
  apply StrictMonoOn.injOn
  intro i hi j hj lt
  obtain ⟨_,vi,_,ti⟩ := (hy i hi).2
  obtain ⟨c,vj,tj,_⟩ := (hy j hj).2
  exact ti.trans_le ((div_le_div_of_nonneg_right
    (show (i:ℝ) ≤ c by exact_mod_cast ordered vi vj lt) (by positivity)).trans tj.le)
theorem logarithmic (a b C : ℝ) (hC : 0 ≤ C) (U : Set ℂ)
    (ho : IsOpen U) (hu : ∀ t ∈ Icc a b, (t : ℂ) ∈ U) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 2 ≤ n → ∀ (s : ℕ → ℝ) (f : ℂ → ℂ),
      Interpolates s n a b f → DifferentiableOn ℂ f U → (∀ z ∈ U, ‖f z‖ ≤ (n:ℝ)^C) →
      (∃ y ∈ Icc a b, (n:ℝ)^(-C) ≤ ‖f (y : ℂ)‖) →
      ((reversals s n a b).ncard : ℝ) ≤ B * Real.log n := by
  obtain ⟨B,hB,z⟩ := DiskZeros.logarithmic_zero_bound a b C hC U ho hu
  refine ⟨B,hB,?_⟩
  intro n hn s f m hf up lo
  obtain ⟨fin,bound⟩ := z n (by exact_mod_cast hn) f hf up lo
  have cont := Complex.continuous_re.comp_continuousOn
    (hf.continuousOn.comp Complex.continuous_ofReal.continuousOn hu)
  exact le_trans (Nat.cast_le.mpr (inject (by omega) m cont fin)) bound
end
end Coupon.CompactDraw
namespace Coupon.TailCounts
open Deletion TailWindow Real Filter Finset
noncomputable section
theorem fac_eq (i : ℕ) : fac i = i.factorial := by
  induction i with
  | zero => rfl
  | succ i ih => rw [fac_succ,ih,Nat.factorial_succ]
theorem cast_sum (f : ℕ → ℕ) (L : ℕ) :
    (sumTo L f : ℝ) = ∑ k ∈ Icc 1 L, (f k : ℝ) := by
  induction L with
  | zero => simp [sumTo]
  | succ L ih =>
    have e : Icc 1 (L+1) = insert (L+1) (Icc 1 L) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [sumTo, Nat.cast_add, ih, e, sum_insert (by simp), add_comm]
theorem scaled {i L N : ℕ} (h : i ≤ L) (p : 0 < N) (z : ℕ) :
    (scaledTerm L N z i : ℝ) =
      (fac L * (N : ℝ)^L) * (((z : ℝ)/N)^i/i.factorial) := by
  have e := scaled_factor h N z
  rw [fac_eq i] at e
  have a : (scaledTerm L N z i : ℝ) * i.factorial =
      (fac L : ℝ) * (N:ℝ)^(L-i) * (z:ℝ)^i := by exact_mod_cast e
  have pn : (N:ℝ) ≠ 0 := by positivity
  have pf : (i.factorial:ℝ) ≠ 0 := by positivity
  rw [div_pow, ← mul_div_assoc, eq_div_iff pf, a, ← mul_div_assoc, eq_div_iff (pow_ne_zero i pn)]
  calc
    _ = (fac L : ℝ)*((N:ℝ)^(L-i)*N^i)*z^i := by ring
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel h]
theorem scale_sum {N : ℕ} (p : 0 < N) (L z : ℕ) :
    (sumTo L (scaledTerm L N z) : ℝ) = (fac L * (N:ℝ)^L) *
      ∑ i ∈ Icc 1 L, ((z:ℝ)/N)^i/i.factorial := by
  rw [cast_sum, Finset.mul_sum]
  exact sum_congr rfl fun _ hi => scaled (mem_Icc.mp hi).2 p z
variable {α : Type} [DecidableEq α]
theorem square (A : List α) (clauses : List (List α)) (p : 0 < A.length)
    {d₀ d : ℕ} (hd : d₀ ≤ d) (L : ℕ) :
    let z := d₀-2*L-A.length
    let S := ∑ i ∈ Icc 1 L, ((z:ℝ)/A.length)^i/i.factorial
    S^2 * (count A (covers clauses) d : ℝ) ≤
      count (extend (extend A)) (required (required (covers clauses))) d := by
  intro z S
  let c := (fac L : ℝ) * (A.length : ℝ)^L
  have hc : 0 < c := by unfold c; rw [fac_eq]; positivity
  have he : (sumTo L (scaledTerm L A.length z) : ℝ) = c*S :=
    scale_sum p L z
  have h : (sumTo L (scaledTerm L A.length z) : ℝ)^2 *
      count A (covers clauses) d ≤
      ((fac L : ℝ)*(A.length:ℝ)^L)^2 *
      count (extend (extend A)) (required (required (covers clauses))) d := by
    exact_mod_cast cover_two_required A clauses hd L
  rw [he, mul_pow, mul_assoc] at h
  exact le_of_mul_le_mul_left h (pow_pos hc 2)
theorem uniform (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : List α) (clauses : List (List α)),
      n ≤ 2*A.length → A.length ≤ n → ∀ d : ℕ, start n B ≤ d →
      (n : ℝ) * count A (covers clauses) d ≤
        4*exp (3-B)*count (extend (extend A)) (required (required (covers clauses))) d := by
  filter_upwards [tail B, eventually_ge_atTop 1] with n hn pn
  intro A clauses lo hi d hd
  have p : 0 < A.length := by omega
  have a := (hn A.length lo hi).2
  have b := square A clauses p hd (cut n)
  refine le_trans (mul_le_mul_of_nonneg_right a (Nat.cast_nonneg _)) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left b (by positivity)
end
end Coupon.TailCounts
namespace Coupon.TailOnto
open Deletion TailWindow Real Filter
noncomputable section
variable {α : Type}
theorem map_words (f : α → ℕ) (A : List α) (d : ℕ) :
    (words A d).map (List.map f) = Words.words (A.map f) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [words,block,Words.words,← ih,List.map_flatMap,List.flatMap_map]
    simp [Function.comp_def]
theorem count_onto (A : List α) (ha : A.Nodup) (p : List α → Bool)
    (hp : ∀ w : List α, p w = true ↔ A ⊆ w) (f : α → ℕ)
    (hf : Function.Injective f) (d : ℕ) :
    (count A p d : ℤ) = onto d A.length := by
  classical
  have hm := ha.map hf
  have h := Words.exact_support hm hm (List.Subset.refl _) d
  rw [List.length_map, ← map_words] at h
  rw [← h, count,Words.count,List.filter_map,List.length_map, List.countP_eq_length_filter]
  congr 2
  apply List.filter_congr
  intro w hw
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,decide_eq_true_eq,hp]
  have hw' := (mem_words A d w).mp hw
  constructor
  · intro he
    funext i
    exact propext ⟨fun hi => List.map_subset _ hw'.2 hi,fun hi => List.map_subset _ he hi⟩
  · intro h x hx
    have hx' : Words.seen (A.map f) (f x) := List.mem_map_of_mem hx
    rw [← h] at hx'
    obtain ⟨y,hy,hyx⟩ := List.mem_map.mp hx'
    rwa [← hf hyx]
def codeLetter (f : α → ℕ) : Option α → ℕ
  | none => 0
  | some a => f a + 1
theorem inj_codeLetter {f : α → ℕ} (h : Function.Injective f) :
    Function.Injective (codeLetter f) := by
  intro a b e
  cases a <;> cases b <;> simp [codeLetter,h.eq_iff] at *
  assumption
def singletons (A : List ℕ) := A.map fun i => [i]
theorem singles (A w : List ℕ) : covers (singletons A) w = true ↔ A ⊆ w := by
  simp [covers_iff,singletons, List.subset_def]
theorem doubles (A : List ℕ) (w : List (Option (Option ℕ))) :
    required (required (covers (singletons A))) w = true ↔ extend (extend A) ⊆ w := by
  simp [required_pair_iff, singletons, extend, List.subset_def]
theorem transfer (d k : ℕ) :
    onto d k = ((k.factorial * WordSeries.stirling d k : ℕ) : ℤ) := by
  induction d generalizing k with
  | zero => cases k <;> simp [onto, WordSeries.stirling]
  | succ d ih =>
    rw [onto, advance, ih, ih]
    cases k with
    | zero => simp [WordSeries.stirling]
    | succ k =>
      rw [Nat.add_sub_cancel, WordSeries.stirling, Nat.factorial_succ]
      push_cast
      ring
def weight (d k : ℕ) : ℝ := (k.factorial : ℝ) * WordSeries.stirling d k
theorem cast_count (A : List α) (ha : A.Nodup) (p : List α → Bool)
    (hp : ∀ w : List α, p w = true ↔ A ⊆ w) (f : α → ℕ)
    (hf : Function.Injective f) (d : ℕ) :
    (count A p d : ℝ) = weight d A.length := by
  have e := count_onto A ha p hp f hf d
  rw [transfer] at e
  unfold weight
  exact_mod_cast e
theorem uniform (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n ≤ 2*k → k ≤ n →
      ∀ d : ℕ, start n B ≤ d → (n:ℝ)*weight d k ≤ 4*exp (3-B)*weight d (k+2) := by
  filter_upwards [TailCounts.uniform (α := ℕ) B] with n hn
  intro k lo hi d hd
  let A := List.range k
  have ha : A.Nodup := List.nodup_range
  have e : A.length = k := List.length_range
  have h := hn A (singletons A) (by rwa [e]) (by rwa [e]) d hd
  rw [cast_count A ha _ (singles A) id Function.injective_id,
      cast_count _ (extend_nodup (extend_nodup ha)) _ (doubles A) _
        (inj_codeLetter (inj_codeLetter Function.injective_id))] at h
  simpa only [extend, List.length_cons, List.length_map, e, Nat.add_assoc] using h
theorem egf (k : ℕ) (t : ℝ) :
    HasSum (fun d : ℕ => weight d k * t^d / d.factorial) ((exp t - 1)^k) :=
  WordSeries.onto_hasSum k t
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
theorem lift_tr (U V : ℕ → ℝ) (a b : ℝ) (r j : ℕ)
    (h : ∀ k : ℕ, 2*j+r ≤ 2*k → k ≤ j+r → a*U k ≤ b*V (k+2)) :
    a*tr U r j ≤ b*tr V r (j+2) := by
  induction r using Nat.strongRecOn generalizing j with
  | ind r ih =>
    match r with
    | 0 =>
      rw [tr,tr,mul_add,mul_add]
      exact add_le_add (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
    | 1 =>
      rw [tr,tr]
      exact h _ (by omega) (by omega)
    | r+2 =>
      rw [tr,tr,mul_add,mul_add]
      apply add_le_add
      · exact ih (r+1) (by omega) (j+1) fun k l u => h k (by omega) (by omega)
      · exact ih r (by omega) (j+1) fun k l u => h k (by omega) (by omega)
theorem lift_prod (U V : ℕ → ℝ) (a b : ℝ) (g : List ℕ) (j : ℕ)
    (h : ∀ k : ℕ, 2*j+g.sum ≤ 2*k → k ≤ j+g.sum → a*U k ≤ b*V (k+2)) :
    a*prod U g j ≤ b*prod V g (j+2) := by
  induction g generalizing j with
  | nil => exact h j (by simp) (by simp)
  | cons r g ih =>
    rw [List.sum_cons] at h
    apply lift_tr
    intro k l u
    exact ih k fun m x y => h m (by omega) (by omega)
theorem tr_pos (W : ℕ → ℝ) (r j : ℕ)
    (h : ∀ k : ℕ, 2*j+r ≤ 2*k → k ≤ j+r → 0 < W k) : 0 < tr W r j := by
  induction r using Nat.strongRecOn generalizing j with
  | ind r ih =>
    match r with
    | 0 =>
      rw [tr]
      exact add_pos (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
    | 1 => rw [tr]; exact h _ (by omega) (by omega)
    | r+2 =>
      rw [tr]
      exact add_pos (ih (r+1) (by omega) (j+1) fun k l u => h k (by omega) (by omega))
        (ih r (by omega) (j+1) fun k l u => h k (by omega) (by omega))
theorem prod_pos (W : ℕ → ℝ) (g : List ℕ) (j : ℕ)
    (h : ∀ k : ℕ, 2*j+g.sum ≤ 2*k → k ≤ j+g.sum → 0 < W k) :
    0 < prod W g j := by
  induction g generalizing j with
  | nil => exact h j (by simp) (by simp)
  | cons r g ih =>
    rw [List.sum_cons] at h
    apply tr_pos
    intro k l u
    exact ih k fun m x y => h m (by omega) (by omega)
theorem rest_sum (g : List ℕ) (r : ℕ) : (rest g r).sum = r + g.sum := by
  by_cases e : r=0 <;> simp [rest,e]
theorem stirling_pos {d k : ℕ} (p : 0 < k) (h : k ≤ d) : 0 < WordSeries.stirling d k := by
  induction d generalizing k with
  | zero => omega
  | succ d ih =>
    obtain _|k := k
    · omega
    rw [WordSeries.stirling]
    by_cases he : k+1 ≤ d
    · have : 0 < WordSeries.stirling d (k+1) := ih p he
      positivity
    · by_cases hk : k = 0
      · have : d = 0 := by omega
        subst k d
        decide
      · have : 0 < WordSeries.stirling d k := ih (by omega) (by omega)
        omega
theorem positive (g : List ℕ) (j r d : ℕ) (p : 0 < 2*j+r+g.sum)
    (hd : 2*j+r+g.sum ≤ d) : 0 < K g j r d := by
  apply prod_pos
  rw [rest_sum]
  intro k l u
  have h := stirling_pos (d:=d) (k:=k) (by omega) (by omega)
  unfold weight
  positivity
theorem step (W : ℕ → ℝ) (r j : ℕ) (h : ∀ k : ℕ, j+1 ≤ k → k ≤ j+r → 0 < W k) :
    tr W r (j+1) ≤ tr W (r+1) j ∨ r = 0 := by
  cases r with
  | zero => exact .inr rfl
  | succ r =>
    left
    conv_rhs => rw [tr]
    exact le_add_of_nonneg_right (tr_pos W r (j+1) fun k l u => h k (by omega) (by omega)).le
theorem insert_four (W : ℕ → ℝ) (r j : ℕ)
    (h : ∀ k : ℕ, j+1 ≤ k → k ≤ j+r+4 → 0 < W k) :
    (if r = 0 then W (j+4) else tr W r (j+4)) ≤ tr W (r+4) j := by
  have e3 := (step W (r+3) j fun k l u => h k (by omega) (by omega)).resolve_right (by omega)
  apply le_trans _ e3
  have e2' := (step W (r+2) (j+1) fun k l u => h k (by omega) (by omega)).resolve_right (by omega)
  apply le_trans _ e2'
  have e1' := (step W (r+1) (j+2) fun k l u => h k (by omega) (by omega)).resolve_right (by omega)
  apply le_trans _ e1'
  split
  · subst r; exact le_rfl
  · exact (step W r (j+3) fun k l u => h k (by omega) (by omega)).resolve_right (by omega)
theorem compare (g : List ℕ) (j r d : ℕ) (hd : 2*j+(r+4)+g.sum ≤ d) :
    K g (j+4) r d ≤ K g j (r+4) d := by
  have h := insert_four (prod (weight d) g) r j (by
    intro k l u
    apply prod_pos
    intro m x y
    have p := stirling_pos (d := d) (k := m) (by omega) (by omega)
    unfold weight
    positivity)
  by_cases e : r = 0 <;> simpa [K,rest,prod,e] using h
theorem uniform (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (g : List ℕ) (j r d : ℕ),
      n = 2*j+(r+4)+g.sum → start n B ≤ d →
      0 < K g j (r+4) d ∧ 0 < K g (j+2) r d ∧
      K g (j+2) r d / K g j (r+4) d ≤ 4*exp (3-B)/n := by
  filter_upwards [TailOnto.uniform B, TailWindow.numeric B] with n hn hn'
  intro g j r d e hd
  have np := hn'.2.1
  have lo := (hn'.2.2 n (by omega) le_rfl).1
  unfold rate at lo
  have nd : n ≤ d := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,zero_div] at lo
    exact lt_irrefl _ lo
  have p := positive g j (r+4) d (by omega) (by omega)
  refine ⟨p, positive _ _ _ _ (by omega) (by omega), ?_⟩
  rw [div_le_div_iff₀ p (by positivity),mul_comm _ (n:ℝ)]
  have h := lift_prod (weight d) (weight d) (n:ℝ) (4*exp (3-B)) (rest g r) (j+2) (by
    rw [rest_sum]
    intro k l u
    exact hn k (by omega) (by omega) d hd)
  exact h.trans (mul_le_mul_of_nonneg_left (compare g j r d (by omega)) (by positivity))
end
end Coupon.TailTrace
namespace Coupon.TailKernel
open TailTrace TailWindow TailOnto Real Filter
noncomputable section
def egf (W : ℕ → ℝ) (t v : ℝ) :=
  HasSum (fun d : ℕ => W d * t^d / d.factorial) v
theorem add {U V : ℕ → ℝ} {t u v : ℝ} (a : egf U t u) (b : egf V t v) :
    egf (fun d => U d + V d) t (u+v) := by
  unfold egf at *
  simpa only [add_mul,add_div] using a.add b
theorem trace_series (W : ℕ → ℕ → ℝ) (t y f : ℝ)
    (h : ∀ j, egf (fun d => W d j) t (y^j*f)) (r j : ℕ) :
    egf (fun d => tr (W d) r j) t (y^j*(Coupon.cycle y r*f)) := by
  induction r using Nat.strongRecOn generalizing j with
  | ind r ih =>
    match r with
    | 0 =>
      rw [Coupon.cycle,show y^j*(2*f)=y^j*f+y^j*f by ring]
      exact add (h j) (h j)
    | 1 =>
      rw [Coupon.cycle,show y^j*(y*f)=y^(j+1)*f by ring]
      exact h (j+1)
    | r+2 =>
      rw [Coupon.cycle,show y^j*(y*(Coupon.cycle y (r+1)+Coupon.cycle y r)*f)=
        y^(j+1)*(Coupon.cycle y (r+1)*f)+y^(j+1)*(Coupon.cycle y r*f) by ring]
      exact add (ih (r+1) (by omega) (j+1)) (ih r (by omega) (j+1))
theorem prod_series (g : List ℕ) (t : ℝ) (j : ℕ) :
    egf (fun d => prod (weight d) g j) t ((exp t-1)^j*coverProduct (exp t-1) g) := by
  induction g generalizing j with
  | nil => rw [coverProduct,mul_one]; exact TailOnto.egf j t
  | cons r g ih =>
    rw [coverProduct]
    exact trace_series (fun d => prod (weight d) g) t (exp t-1) _ ih r j
def Bfun (g : List ℕ) (j r : ℕ) (t : ℝ) :=
  let y := exp t - 1
  coverProduct y g * y^j * (if r = 0 then 1 else Coupon.cycle y r)
theorem series (g : List ℕ) (j r : ℕ) (t : ℝ) :
    egf (K g j r) t (Bfun g j r t) := by
  have e : Bfun g j r t = (exp t-1)^j*coverProduct (exp t-1) (rest g r) := by
    by_cases h : r=0
    · simp [Bfun,rest,h,mul_comm]
    · simp [Bfun,rest,h,coverProduct]
      ring
  rw [e]
  exact prod_series (rest g r) t j
def kernel (g : List ℕ) (j r d : ℕ) :=
  (d.factorial : ℝ) * (iteratedDeriv d (Bfun g j r) 0 / d.factorial)
theorem coefficient (g : List ℕ) (j r d : ℕ) :
    kernel g j r d = K g j r d := by
  have he := SeriesCoefficient.taylor (f := Bfun g j r) (a := fun i => K g j r i/i.factorial)
    (fun t => by
      have h := series g j r t
      unfold egf at h
      simpa only [div_mul_eq_mul_div] using h) d
  rw [kernel,he,mul_div_cancel₀ _ (by positivity : (d.factorial : ℝ) ≠ 0)]
theorem kernel_pos (g : List ℕ) (m j d : ℕ)
    (hp : 0 < m+g.sum) (hj : 2*j ≤ m) (hd : m+g.sum ≤ d) :
    0 < kernel g j (m-2*j) d := by
  rw [coefficient]
  exact positive _ _ _ _ (by omega) (by omega)
theorem ratio (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (g : List ℕ) (m j d : ℕ),
      n = m+g.sum → 2*(j+2) ≤ m → start n B ≤ d →
      0 < kernel g j (m-2*j) d ∧ 0 < kernel g (j+2) (m-2*(j+2)) d ∧
      kernel g (j+2) (m-2*(j+2)) d / kernel g j (m-2*j) d ≤ 4*exp (3-B)/n := by
  filter_upwards [TailTrace.uniform B] with n hn
  intro g m j d he h hd
  rw [coefficient,coefficient,show m-2*j = m-2*(j+2)+4 by omega]
  exact hn g j _ d (by omega) hd
end
end Coupon.TailKernel
namespace Coupon.TiltBounds
open Real TailTrace TailKernel
noncomputable section
theorem linear_trace (U V : ℕ → ℝ) (a b : ℝ) (r j : ℕ)
    (h : ∀ k : ℕ, 2*j+r ≤ 2*k → k ≤ j+r → a*U k ≤ b*V k) :
    a*tr U r j ≤ b*tr V r j := by
  induction r using Nat.strongRecOn generalizing j with
  | ind r ih =>
    match r with
    | 0 =>
      rw [tr,tr,mul_add,mul_add]
      exact add_le_add (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
    | 1 =>
      rw [tr,tr]
      exact h _ (by omega) (by omega)
    | r+2 =>
      rw [tr,tr,mul_add,mul_add]
      exact add_le_add
        (ih (r+1) (by omega) (j+1) fun k l u => h k (by omega) (by omega))
        (ih r (by omega) (j+1) fun k l u => h k (by omega) (by omega))
theorem linear_prod (U V : ℕ → ℝ) (a b : ℝ) (g : List ℕ) (j : ℕ)
    (h : ∀ k : ℕ, 2*j+g.sum ≤ 2*k → k ≤ j+g.sum → a*U k ≤ b*V k) :
    a*prod U g j ≤ b*prod V g j := by
  induction g generalizing j with
  | nil => exact h j (by simp) (by simp)
  | cons r g ih =>
    rw [List.sum_cons] at h
    apply linear_trace
    intro k l u
    exact ih k fun m x y => h m (by omega) (by omega)
theorem nonneg (g : List ℕ) (j r d : ℕ) : 0 ≤ K g j r d := by
  have h := linear_prod (TailOnto.weight d) (TailOnto.weight d) 0 1 (rest g r) j
    (fun k _ _ => by rw [zero_mul, one_mul, TailOnto.weight]; positivity)
  simpa only [zero_mul,one_mul,K] using h
theorem trace_eq (W : ℕ → ℝ) (y P : ℝ) (h : ∀ j, W j = y^j*P) (r j : ℕ) :
    tr W r j = y^j * (Coupon.cycle y r * P) := by
  induction r using Nat.strongRecOn generalizing j with
  | ind r ih =>
    match r with
    | 0 => rw [tr,h,Coupon.cycle]; ring
    | 1 => rw [tr,h,Coupon.cycle]; ring
    | r+2 =>
      rw [tr,ih (r+1) (by omega),ih r (by omega),Coupon.cycle]
      ring
theorem prod_eq (y : ℝ) (g : List ℕ) (j : ℕ) :
    prod (fun k => y^k) g j = y^j * Coupon.coverProduct y g := by
  induction g generalizing j with
  | nil => rw [prod,Coupon.coverProduct,mul_one]
  | cons r g ih =>
    rw [prod,Coupon.coverProduct]
    exact trace_eq _ _ _ ih r j
theorem base (g : List ℕ) (j r : ℕ) (t : ℝ) :
    Bfun g j r t = prod (fun k => (exp t-1)^k) (rest g r) j := by
  rw [prod_eq]
  by_cases h : r=0
  · simp [Bfun,rest,h,mul_comm]
  · simp [Bfun,rest,h,Coupon.coverProduct]
    ring
theorem positive (g : List ℕ) (j r : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < Bfun g j r t := by
  have he : 0 < exp t-1 := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  rw [base]
  exact TailTrace.prod_pos _ _ _ fun _ _ _ => by positivity
theorem half_scalar {t : ℝ} (ht : log 13 ≤ t) :
    2^2 * (exp (t/2)-1) ≤ exp t-1 := by
  have hp : 13 ≤ exp t := by simpa only [exp_log (by norm_num : (0:ℝ)<13)] using exp_le_exp.mpr ht
  have eq : exp t = exp (t/2)*exp (t/2) := by rw [← exp_add]; ring_nf
  have h : 3 ≤ exp (t/2) := by nlinarith [exp_pos (t/2)]
  nlinarith
theorem double_scalar {t : ℝ} (hl : log 13 ≤ t) (ht : t ≤ log 33) :
    exp (2*t)-1 ≤ 2^6 * (exp t-1) := by
  have hp : 13 ≤ exp t := by simpa only [exp_log (by norm_num : (0:ℝ)<13)] using exp_le_exp.mpr hl
  have hq : exp t ≤ 33 := by simpa only [exp_log (by norm_num : (0:ℝ)<33)] using exp_le_exp.mpr ht
  rw [two_mul, exp_add]
  nlinarith
theorem half (g : List ℕ) (j r n : ℕ) (hn : n = 2*j+r+g.sum)
    {t : ℝ} (ht : log 13 ≤ t) :
    2^n * Bfun g j r (t/2) ≤ Bfun g j r t := by
  have tp : 0 < t := lt_of_lt_of_le (log_pos (by norm_num)) ht
  have hp := half_scalar ht
  have p : 0 < exp (t/2)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by linarith))
  rw [base,base,← one_mul (prod (fun k => (exp t - 1)^k) (rest g r) j)]
  apply linear_prod
  intro k h _
  rw [rest_sum] at h
  rw [one_mul]
  calc
    _ ≤ (2:ℝ)^(2*k) * (exp (t/2)-1)^k := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    _ ≤ _ := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hp _
theorem double (g : List ℕ) (j r n : ℕ) (hn : n = 2*j+r+g.sum)
    {t : ℝ} (hl : log 13 ≤ t) (ht : t ≤ log 33) :
    Bfun g j r (2*t) ≤ 2^(6*n) * Bfun g j r t := by
  have tp : 0 < t := lt_of_lt_of_le (log_pos (by norm_num)) hl
  have hp := double_scalar hl ht
  have p : 0 < exp t-1 := sub_pos.mpr (one_lt_exp_iff.mpr tp)
  have q : 0 < exp (2*t)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by linarith))
  rw [base,base,← one_mul (prod _ _ _)]
  apply linear_prod
  intro k _ h
  rw [rest_sum] at h
  rw [one_mul]
  calc
    _ ≤ ((2:ℝ)^6 * (exp t-1))^k := pow_le_pow_left₀ (by positivity) hp _
    _ ≤ _ := by
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
end
end Coupon.TiltBounds
namespace Coupon.WindowMass
open TailKernel TailTrace Real Finset
noncomputable section
def term (W : ℕ → ℝ) (t : ℝ) (d : ℕ) := W d * t^d / d.factorial
def grid (n : ℕ) := (range (8*n+1)).filter fun d => 3*n ≤ 4*d
def cut (n : ℕ) (W : ℕ → ℝ) (t : ℝ) := ∑ d ∈ grid n, term W t d
theorem member {n d : ℕ} : d ∈ grid n ↔ 3*n ≤ 4*d ∧ d ≤ 8*n := by
  simp only [grid, mem_filter, mem_range]
  omega
theorem mass_nonneg {W : ℕ → ℝ} {t : ℝ} (h : ∀ d, 0 ≤ W d) (ht : 0 ≤ t) (d : ℕ) :
    0 ≤ term W t d := by
  have := h d
  unfold term
  positivity
theorem inside (n : ℕ) (W : ℕ → ℝ) (t : ℝ) :
    HasSum (fun d => if d ∈ grid n then term W t d else 0) (cut n W t) := by
  have e : (∑ d ∈ grid n, if d ∈ grid n then term W t d else 0) = cut n W t :=
    sum_congr rfl fun _ hd => ite_eq_left hd
  rw [← e]
  exact hasSum_sum_of_ne_finset_zero (fun _ hd => ite_eq_right hd)
theorem compare {W : ℕ → ℝ} {t : ℝ} (h : ∀ d, 0 ≤ W d) (ht : 0 < t) (n d : ℕ) :
    2^(n/4) * (term W t d - (if d ∈ grid n then term W t d else 0)) ≤
    2^n * term W (t/2) d + (2^(6*n))⁻¹ * term W (2*t) d := by
  have hp := mass_nonneg h (by positivity : 0 ≤ t/2) d
  have hq := mass_nonneg h (by positivity : 0 ≤ 2*t) d
  have hr := mass_nonneg h ht.le d
  by_cases hd : d ∈ grid n
  · rw [ite_eq_left hd,sub_self,mul_zero]
    positivity
  rw [ite_eq_right hd,sub_zero]
  rw [member] at hd
  by_cases lo : 4*d < 3*n
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have e : term W t d = 2^d * term W (t/2) d := by
      unfold term
      rw [div_pow]
      field_simp
    rw [e,← mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hp
  · apply le_add_of_nonneg_of_le (by positivity)
    have e : term W (2*t) d = 2^d * term W t d := by
      unfold term
      rw [mul_pow]
      ring
    rw [e,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_right_comm,← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hr
theorem tail (n : ℕ) {W : ℕ → ℝ} {E : ℝ → ℝ} (h : ∀ d, 0 ≤ W d)
    (he : ∀ t, HasSum (term W t) (E t)) {t : ℝ} (ht : 0 < t)
    (hl : 2^n * E (t/2) ≤ E t) (hu : E (2*t) ≤ 2^(6*n) * E t) :
    0 ≤ E t - cut n W t ∧ E t - cut n W t ≤ (2 / 2^(n/4)) * E t := by
  have hg := inside n W t
  constructor
  · apply sub_nonneg.mpr
    apply hasSum_le _ hg (he t)
    intro d
    split
    · exact le_rfl
    · exact mass_nonneg h ht.le d
  · have ha := ((he t).sub hg).mul_left ((2:ℝ)^(n/4))
    have hb := ((he (t/2)).mul_left ((2:ℝ)^n)).add
      ((he (2*t)).mul_left (((2:ℝ)^(6*n))⁻¹))
    have hc := hasSum_le (compare h ht n) ha hb
    have hd : ((2:ℝ)^(6*n))⁻¹ * E (2*t) ≤ E t := by
      rw [inv_mul_eq_div,div_le_iff₀ (by positivity),mul_comm (E t)]
      exact hu
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact hc.trans (by linarith)
theorem kernel (g : List ℕ) (j r n : ℕ) (hn : n = 2*j+r+g.sum)
    {t : ℝ} (hl : log 13 ≤ t) (hu : t ≤ log 33) :
    0 ≤ Bfun g j r t - cut n (K g j r) t ∧
      Bfun g j r t - cut n (K g j r) t ≤ (2 / 2^(n/4)) * Bfun g j r t :=
  tail n (TiltBounds.nonneg g j r) (series g j r)
    ((log_pos (by norm_num)).trans_le hl)
    (TiltBounds.half g j r n hn hl) (TiltBounds.double g j r n hn hl hu)
end
end Coupon.WindowMass
namespace Coupon.WindowRatios
open Real Filter WindowMass TailTrace TailKernel
noncomputable section
def loss (n : ℕ) := 2 / (2:ℝ)^(n/4)
theorem small (D : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, loss n ≤ δ * (n:ℝ)^(-D) := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have H := (tendsto_exp_mul_div_rpow_atTop D (log 2 / 8) (by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [H.eventually (eventually_ge_atTop (2/δ)), eventually_ge_atTop 8] with n ha hn
  have h : 2/δ ≤ exp (log 2 / 8 * n) / (n:ℝ)^D := ha
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have e : exp (log 2 / 8 * n) ≤ (2:ℝ)^(n/4) := by
    have u : (n:ℝ) ≤ 8*((n/4:ℕ):ℝ) := by
      exact_mod_cast (show n ≤ 8*(n/4) by omega)
    calc
      _ ≤ exp (((n/4:ℕ):ℝ) * log 2) := exp_le_exp.mpr (by nlinarith)
      _ = _ := by rw [exp_natCast_mul,exp_log (by norm_num)]
  have p' := Real.rpow_pos_of_pos p D
  have hs := h.trans (div_le_div_of_nonneg_right e p'.le)
  rw [div_le_div_iff₀ hd p'] at hs
  rw [loss, Real.rpow_neg p.le, ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) p',
    mul_comm δ]
  exact hs
theorem log_upper {a b ε : ℝ} (ha : 0 < a)
    (he : 0 ≤ ε) (hs : ε ≤ 1/2) (h : (1-ε)*a ≤ b) : log a ≤ log b + 2*ε := by
  have hp : 0 < 1-ε := by linarith
  have eq := log_le_log (mul_pos hp ha) h
  rw [log_mul hp.ne' ha.ne'] at eq
  have v := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at v
  have t : (1-ε)⁻¹ - 1 ≤ 2*ε := by
    rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ hp]
    nlinarith
  linarith
theorem directed (n : ℕ) (U V : ℕ → ℝ) (t a b δ : ℝ)
    (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (hu : ∀ d ∈ grid n, 0 < U d) (hv : ∀ d ∈ grid n, 0 < V d)
    (hlo : a - cut n U t ≤ loss n * a) (hhi : 0 ≤ b - cut n V t)
    (hs : loss n ≤ 1/2)
    (h : ∀ d ∈ grid n, log (U d) - log (V d) ≤ δ) :
    log a - log b ≤ δ + 2 * loss n := by
  have le : cut n U t ≤ exp δ * cut n V t := by
    rw [cut,cut,Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have ha' := hu d hd
    have hb' := hv d hd
    have h' := exp_le_exp.mpr (sub_le_iff_le_add.mp (h d hd))
    rw [exp_add,exp_log ha',exp_log hb'] at h'
    unfold term
    rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h' (by positivity)) (by positivity)
  have lo : (1 - loss n) * a ≤ cut n U t := by linarith
  have H := log_upper ha
    (by unfold loss; positivity) hs (lo.trans (le.trans
      (mul_le_mul_of_nonneg_left (sub_nonneg.mp hhi) (exp_pos δ).le)))
  rw [log_mul (exp_pos δ).ne' hb.ne', log_exp] at H
  linarith
theorem transfer (n : ℕ) (U V : ℕ → ℝ) (t a b δ : ℝ)
    (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (hu : ∀ d ∈ grid n, 0 < U d) (hv : ∀ d ∈ grid n, 0 < V d)
    (hu' : 0 ≤ a - cut n U t ∧ a - cut n U t ≤ loss n * a)
    (hv' : 0 ≤ b - cut n V t ∧ b - cut n V t ≤ loss n * b)
    (hs : loss n ≤ 1/2)
    (h : δ + 2 * loss n < |log (a/b)|) :
    ∃ d ∈ grid n, δ ≤ |log (U d / V d)| := by
  by_contra! H
  have z (d : ℕ) (hd : d ∈ grid n) : |log (U d) - log (V d)| ≤ δ := by
    rw [← log_div (hu d hd).ne' (hv d hd).ne']
    exact (H d hd).le
  have m := directed n U V t a b δ ht ha hb hu hv hu'.2 hv'.1 hs
    (fun d hd => (abs_le.mp (z d hd)).2)
  have v := directed n V U t b a δ ht hb ha hv hu hv'.2 hu'.1 hs
    (fun d hd => by linarith [(abs_le.mp (z d hd)).1])
  rw [log_div ha.ne' hb.ne'] at h
  exact h.not_ge (abs_le.mpr ⟨by linarith,m⟩)
end
end Coupon.WindowRatios
namespace Coupon.WindowPositive
open TailTrace TailOnto WindowMass TiltBounds
noncomputable section
theorem trace_ge (U : ℕ → ℝ) (h : ∀ k, 0 ≤ U k) (r j : ℕ) : 0 ≤ tr U r j := by
  have q := linear_trace U U 0 1 r j (fun k _ _ => by rw [zero_mul,one_mul]; exact h k)
  simpa only [zero_mul,one_mul] using q
theorem prod_ge (U : ℕ → ℝ) (h : ∀ k, 0 ≤ U k) (g : List ℕ) (j : ℕ) : 0 ≤ prod U g j := by
  have q := linear_prod U U 0 1 g j (fun k _ _ => by rw [zero_mul,one_mul]; exact h k)
  simpa only [zero_mul,one_mul] using q
theorem min_tr (U : ℕ → ℝ) (h : ∀ k, 0 ≤ U k) (r j : ℕ) (hr : r%2=0) :
    U (j+r/2) ≤ tr U r j := by
  induction r using Nat.strongRecOn generalizing j with
  | ind r ih =>
    match r with
    | 0 =>
      rw [tr,show j+0/2 = j by omega]
      exact le_add_of_nonneg_right (h j)
    | 1 => omega
    | r+2 =>
      rw [tr,show j+(r+2)/2 = j+1+r/2 by omega]
      exact le_add_of_nonneg_of_le (trace_ge U h _ _) (ih r (by omega) (j+1) (by omega))
theorem min_prod (U : ℕ → ℝ) (h : ∀ k, 0 ≤ U k) (g : List ℕ) (j : ℕ)
    (hg : ∀ i ∈ g, i%2=0) : U (j+g.sum/2) ≤ prod U g j := by
  induction g generalizing j with
  | nil => simp [prod]
  | cons r g ih =>
    have hr := hg r (by simp)
    rw [prod,List.sum_cons,show j+(r+g.sum)/2 = (j+r/2)+g.sum/2 by omega]
    exact (ih (j+r/2) (fun i hi => hg i (by simp [hi]))).trans
      (min_tr _ (prod_ge U h g) r j hr)
theorem in_grid (g : List ℕ) (j r n d : ℕ) (hn : 2 ≤ n) (he : n = 2*j+r+g.sum)
    (hg : ∀ i ∈ g, i%2=0) (hr : r%2=0) (hd : d ∈ grid n) :
    0 < K g j r d := by
  have he' : ∀ i ∈ rest g r, i%2=0 := by
    intro i hi
    by_cases h : r=0
    · exact hg i (by simpa [rest,h] using hi)
    · simp only [rest,ite_eq_right h,List.mem_cons] at hi
      exact hi.elim (fun e => e ▸ hr) (hg i)
  have m := min_prod (weight d) (fun k => by unfold weight; positivity) (rest g r) j he'
  rw [rest_sum,show j+(r+g.sum)/2=n/2 by omega] at m
  have hl := (member.mp hd).1
  have hs := stirling_pos (d := d) (k := n/2) (by omega) (by omega)
  exact lt_of_lt_of_le (by unfold weight; positivity) m
end
end Coupon.WindowPositive
namespace Coupon.TailWords
open TailKernel WordSeries WordBridgeTest Unions Real
noncomputable section
theorem law (g : List ℕ) :
    CountLaw g.sum g.sum (GraphVariation.m g) (successes g) := by
  intro d
  apply Int.ofNat_inj.mp
  rw [successes, Words.matching_formula List.nodup_range (left_mem g) (right_mem g),
      List.length_range]
  simp only [TailOnto.transfer, Nat.mul_assoc]
  exact GraphVariation.dot_as_sum (fun j => (g.sum-j).factorial * stirling d (g.sum-j))
    (GraphVariation.m g) _
theorem cutoff (g : List ℕ) (j : ℕ) (h : g.sum < j) : GraphVariation.m g j = 0 := by
  rw [← hist_good, hist, List.filter_eq_nil_iff.mpr]
  · rfl
  intro M hm
  have hl := ((good_mem g M).mp hm).1.length_le
  rw [List.length_range] at hl
  simp [show M.length ≠ j by omega]
theorem all_masks (g : List ℕ) (y : ℝ) :
    Q g.sum g.sum (GraphVariation.m g) y =
      ((CycleCount.words g.sum).map (wt g y)).sum := by
  classical
  have e := Words.masks_enum (List.range g.sum) List.nodup_range
  rw [List.length_range] at e
  rw [Q_by_support _ (good g) (hist_good g) (cutoff g),
    ← e, List.map_map]
  have z := List.map_congr_left (l := Words.subsets (List.range g.sum)) (wt_mask g y)
  change _ = ((Words.subsets (List.range g.sum)).map
      (fun M => wt g y (Words.mask (List.range g.sum) M))).sum
  rw [z, List.sum_map_ite, List.sum_map_zero, add_zero]
  rfl
theorem all_product (g : List ℕ) (hg : ∀ i ∈ g, 0 < i) (y : ℝ) :
    ((CycleCount.words g.sum).map (wt g y)).sum = LogSwitch.coverProduct y g := by
  induction g with
  | nil => simp [CycleCount.words, wt, ok, LogSwitch.coverProduct]
  | cons n g ih =>
    have hn := hg n (by simp)
    have htail : ∀ i ∈ g, 0 < i := fun i hi => hg i (by simp [hi])
    rw [List.sum_cons, words_block, block_sum _ _ _ _ _
      (fun u hu => (CycleCount.mem_words _ _).mp hu), same_words n, ih htail]
    cases n with
    | zero => omega
    | succ n =>
      rw [← LogSwitch.cycle_sum]
      simp [LogSwitch.coverProduct]
theorem same_cycle (y : ℝ) (r : ℕ) : LogSwitch.cycle y r = Coupon.cycle y r := by
  rw [LogSwitch.cycle_trace]
  induction r using Nat.strongRecOn with
  | ind r ih =>
    match r with
    | 0 => norm_num [LogSwitch.trace, LogSwitch.transfer, Coupon.cycle]
    | 1 => norm_num [LogSwitch.trace, LogSwitch.transfer, Coupon.cycle]
    | r+2 =>
      rw [LogSwitch.trace_step, Coupon.cycle, ih r (by omega), ih (r+1) (by omega)]
theorem same_product (g : List ℕ) (y : ℝ) :
    LogSwitch.coverProduct y g = Coupon.coverProduct y g := by
  induction g with
  | nil => simp [LogSwitch.coverProduct,Coupon.coverProduct]
  | cons r g ih => simp [LogSwitch.coverProduct,Coupon.coverProduct,same_cycle] at ih ⊢; simp [ih]
theorem series (g : List ℕ) (hg : ∀ i ∈ g, 0 < i) (t : ℝ) :
    egf (fun d => (successes g d : ℝ)) t (Coupon.coverProduct (exp t - 1) g) := by
  rw [← same_product, ← all_product g hg, ← all_masks]
  exact count_hasSum (law g) t
def blocks (g : List ℕ) (j r : ℕ) := List.replicate j 1 ++ TailTrace.rest g r
theorem block_length (g : List ℕ) (j r : ℕ) : (blocks g j r).sum = j + (r + g.sum) := by
  simp [blocks, TailTrace.rest_sum]
theorem block_pos {g : List ℕ} (hg : ∀ i ∈ g, 0 < i) (j r : ℕ) :
    ∀ i ∈ blocks g j r, 0 < i := by
  intro i hi
  rw [blocks,List.mem_append] at hi
  rcases hi with e|e
  · have := (List.mem_replicate.mp e).2
    omega
  by_cases h : r = 0
  · exact hg _ (by simpa [TailTrace.rest,h] using e)
  simp only [TailTrace.rest,ite_eq_right h,List.mem_cons] at e
  rcases e with e|e
  · omega
  · exact hg _ e
theorem required (y : ℝ) (g : List ℕ) (j : ℕ) :
    Coupon.coverProduct y (List.replicate j 1 ++ g) = y^j * Coupon.coverProduct y g := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,Coupon.coverProduct,Coupon.cycle,ih]
    ring
theorem block_product (g : List ℕ) (j r : ℕ) (t : ℝ) :
    Coupon.coverProduct (exp t-1) (blocks g j r) = Bfun g j r t := by
  rw [blocks, required]
  by_cases h : r=0
  · simp [Bfun,TailTrace.rest,h,mul_comm]
  · simp [Bfun,TailTrace.rest,h,Coupon.coverProduct]
    ring
theorem count_kernel {g : List ℕ} (hg : ∀ i ∈ g, 0 < i) (j r d : ℕ) :
    kernel g j r d = (successes (blocks g j r) d : ℝ) := by
  have he := SeriesCoefficient.taylor (f := Bfun g j r)
    (a := fun i => (successes (blocks g j r) i : ℝ)/i.factorial)
    (fun t => by
      have h := series _ (block_pos hg j r) t
      rw [block_product] at h
      unfold egf at h
      simpa only [div_mul_eq_mul_div] using h) d
  rw [kernel,he,mul_div_cancel₀ _ (by positivity : (d.factorial : ℝ) ≠ 0)]
def clauses (g : List ℕ) :=
  (List.finRange g.sum).map fun v => [left g v, right g v]
theorem cover (g w : List ℕ) :
    Deletion.covers (clauses g) w = true ↔ Words.covered (left g) (right g) (Words.seen w) := by
  simp [Deletion.covers_iff, clauses, Words.covered, Words.seen]
theorem words (A : List ℕ) (d : ℕ) : Deletion.words A d = Words.words A d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Deletion.words,Deletion.block,Words.words,ih]
theorem count_eq (g : List ℕ) (d : ℕ) :
    Deletion.count (List.range g.sum) (Deletion.covers (clauses g)) d = successes g d := by
  classical
  rw [Deletion.count, words, List.countP_eq_length_filter,successes,Words.successes,Words.count]
  congr 1
  apply List.filter_congr
  intro w _
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,cover])
theorem deletion {g : List ℕ} (hg : ∀ i ∈ g, 0 < i) (j r s : ℕ) :
    let N := j+(r+g.sum)
    ((s-N:ℕ):ℝ) * kernel g j r s ≤ s*(N:ℝ)*kernel g j r (s-1) := by
  intro N
  have h := Deletion.cover_deletion (List.range (blocks g j r).sum) (clauses (blocks g j r)) s
  rw [count_eq,count_eq,List.length_range,block_length] at h
  rw [count_kernel hg, count_kernel hg]
  exact_mod_cast h
def hits (g : List ℕ) (P : ℕ → Prop) := Words.covered (left g) (right g) P
theorem split (n : ℕ) (g : List ℕ) (P : ℕ → Prop) : hits (n::g) P ↔
    (∀ i : ℕ, i < n → P i ∨ P ((i+1)%n)) ∧ hits g (fun i => P (n+i)) := by
  unfold hits Words.covered left right
  constructor
  · intro h
    constructor
    · intro i hi
      have a := h ⟨i,by simp; omega⟩
      simpa only [following,ite_eq_left hi] using a
    · intro v
      have a := h ⟨n+v.val,by simp⟩
      simpa only [following_tail] using a
  · rintro ⟨a,b⟩ ⟨i,hi⟩
    change P i ∨ P (following _ i)
    rw [List.sum_cons] at hi
    by_cases e : i < n
    · rw [following,ite_eq_left e]
      exact a i e
    · rw [following,ite_eq_right e]
      simpa only [Nat.add_sub_of_le (by omega : n ≤ i)] using b ⟨i-n,by omega⟩
theorem one (g : List ℕ) (P : ℕ → Prop) :
    hits (1::g) P ↔ P 0 ∧ hits g (fun i => P (i+1)) := by
  rw [split]
  simp [Nat.add_comm]
theorem two (g : List ℕ) (P : ℕ → Prop) :
    hits (2::g) P ↔ (P 0 ∨ P 1) ∧ hits g (fun i => P (i+2)) := by
  rw [split]
  simp only [Nat.add_comm 2]
  apply and_congr_left
  intro _
  constructor
  · exact fun h => h 0 (by omega)
  · intro h i hi
    have e : i=0 ∨ i=1 := by omega
    rcases e with e|e
    · subst i; exact h
    · subst i; exact h.symm
open TailOnto
def renumber := codeLetter (codeLetter (id : ℕ → ℕ))
theorem range (n : ℕ) :
    (Deletion.extend (Deletion.extend (List.range n))).map renumber =
      List.range (n+2) := by
  have h (m : ℕ) : List.range (m+1) = 0 :: (List.range m).map Nat.succ := by
    induction m with
    | zero => rfl
    | succ m ih =>
      conv_lhs => rw [List.range_succ, ih]
      rw [List.range_succ, List.map_append]
      rfl
  rw [h (n+1), h n]
  simp [Deletion.extend,renumber,codeLetter,Function.comp_def]
theorem required_pair (g : List ℕ) (w : List (Option (Option ℕ))) :
    Deletion.required (Deletion.required (Deletion.covers (clauses g))) w = true ↔
      hits (1::1::g) (Words.seen (w.map renumber)) := by
  rw [Deletion.required_pair_iff,one,one]
  have z (a : Option (Option ℕ)) :
      Words.seen (w.map renumber) (renumber a) ↔ a ∈ w :=
    List.mem_map_of_injective (inj_codeLetter (inj_codeLetter Function.injective_id))
  change _ ↔ Words.seen _ (renumber none) ∧ Words.seen _ (renumber (some none)) ∧
    hits g (fun i => Words.seen _ (renumber (some (some i))))
  simp only [z,clauses,List.forall_mem_map,List.mem_finRange,forall_const,hits,Words.covered]
  simp
theorem pair_count (g : List ℕ) (d : ℕ) :
    Deletion.count (Deletion.extend (Deletion.extend (List.range g.sum)))
      (Deletion.required (Deletion.required (Deletion.covers (clauses g)))) d =
      successes (1::1::g) d := by
  classical
  rw [Deletion.count, List.countP_eq_length_filter, successes, Words.successes, Words.count]
  have he : (1::1::g).sum = g.sum+2 := by simp; omega
  rw [congrArg List.range he,← range,← map_words,List.filter_map,List.length_map]
  congr 1
  apply List.filter_congr
  intro w _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,decide_eq_true_eq]
  exact required_pair g w
theorem block_square (g : List ℕ) (hp : 0 < g.sum) {D d : ℕ} (hd : D ≤ d) (L : ℕ) :
    let z := D-2*L-g.sum
    let S := ∑ i ∈ Finset.Icc 1 L, ((z:ℝ)/g.sum)^i/i.factorial
    S^2*(successes g d : ℝ) ≤ successes (1::1::g) d := by
  have h := TailCounts.square (List.range g.sum) (clauses g) (by simpa using hp) hd L
  rw [count_eq, pair_count,List.length_range] at h
  exact h
theorem square {g : List ℕ} (hg : ∀ i ∈ g, 0 < i)
    (j r d D L : ℕ) (hd : D ≤ d) (hn : 2*j+(r+4)+g.sum ≤ d) :
    let N := j+2+(r+g.sum)
    let v := ((D-2*L-N : ℕ):ℝ)/N
    let S := ∑ i ∈ Finset.Icc 1 L, v^i/i.factorial
    S^2 * kernel g (j+2) r d ≤ kernel g j (r+4) d := by
  intro N v S
  have h := block_square (blocks g (j+2) r) (by rw [block_length]; omega) hd L
  rw [block_length,← count_kernel hg] at h
  have e : 1::1::blocks g (j+2) r = blocks g (j+4) r := by
    unfold blocks
    rw [show j+4=j+2+1+1 by omega, List.replicate_succ,List.replicate_succ]
    rfl
  rw [e,← count_kernel hg] at h
  apply le_trans h
  rw [coefficient, coefficient]
  exact TailTrace.compare g j r d hn
end
end Coupon.TailWords
namespace Coupon.ShortSignal
open Real Filter WindowMass WindowRatios TailTrace TailKernel ProbabilityBridge Unions
noncomputable section
theorem original {g : List ℕ} (hg : admissible g) {n : ℕ} (hn : 0 < n)
    (e : g.sum = n) (d : ℕ) :
    probability g d = K g 0 0 d / (n:ℝ)^d ∧ 0 < (n:ℝ)^d := by
  have eq := TailWords.count_kernel (Unions.positive g hg) 0 0 d
  rw [TailKernel.coefficient] at eq
  simp only [TailWords.blocks,List.replicate_zero,List.nil_append,rest,
    ite_true] at eq
  rw [probability,(GraphVariation.space g d).2,e,eq,Nat.cast_pow]
  exact ⟨rfl,by positivity⟩
theorem value (g : List ℕ) (t : ℝ) :
    Bfun g 0 0 t = LogSwitch.coverProduct (exp t-1) g := by
  simp [Bfun,TailWords.same_product]
theorem ratio {g h : List ℕ} (hg : admissible g) (hh : admissible h) {n : ℕ} (hn : 0 < n)
    (eg : g.sum = n) (eh : h.sum = n) (d : ℕ) :
    probability g d / probability h d = K g 0 0 d / K h 0 0 d := by
  obtain ⟨a,p⟩ := original hg hn eg d
  rw [a,(original hh hn eh d).1,div_div_div_cancel_right₀ p.ne']
theorem positive {g : List ℕ} (hg : admissible g) {n : ℕ} (hn : 2 ≤ n)
    (e : g.sum = n) (d : ℕ) (hd : d ∈ grid n) : 0 < K g 0 0 d := by
  exact WindowPositive.in_grid _ _ _ n d hn (by omega)
    (fun i hi => (hg i hi).1) rfl hd
theorem slack (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, loss n ≤ 1/2 ∧
    (n:ℝ)^(-(D+1)) + 2*loss n < (n:ℝ)^(-D) := by
  filter_upwards [small D (by norm_num : (0:ℝ)<1/8),small 0 (by norm_num : (0:ℝ)<1/2),
    eventually_ge_atTop 4] with n h u hn
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < (n:ℝ)^(-D) := Real.rpow_pos_of_pos np _
  refine ⟨by simpa using u,?_⟩
  have q : (n:ℝ)^(-(D+1)) ≤ (n:ℝ)^(-D)/4 := by
    rw [neg_add,Real.rpow_add np,Real.rpow_neg_one,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hp.le (by norm_num) (by exact_mod_cast hn)
  linarith
theorem short (L : ℝ) (hL : 0 ≤ L) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (A B : List ℕ) (k : ℕ), admissible A → admissible B →
      A.sum = n → B.sum = n → 0 < k → (k:ℝ) ≤ L * log n →
      (∀ i < k, A.count i = B.count i) → A.count k ≠ B.count k →
      ∃ d ∈ grid n, 0 < probability A d ∧ 0 < probability B d ∧
        (n:ℝ)^(-D) ≤ |log (probability A d / probability B d)| := by
  let P := 10 + L * log 32
  have pp : 0 < P := by
    have h : 0 ≤ log 32 := log_nonneg (by norm_num)
    unfold P
    positivity
  refine ⟨P+1, by positivity, ?_⟩
  filter_upwards [slack P, eventually_ge_atTop 8] with n h hn
  intro A B k ha hb ea eb hk hl hc hne
  have np : 0 < n := by omega
  have np' : 0 < (n:ℝ) := by exact_mod_cast np
  have hp : 2 ≤ n := by omega
  obtain ⟨t,h₁,h₂,_,pa,pb,bd,_⟩ :=
    ContrastLists.detect hn hk A B (fun i hi => (ha i hi).1) (fun i hi => (hb i hi).1)
      ea eb hc hne
  rw [← value A t] at pa bd
  rw [← value B t] at pb bd
  have tp := (log_pos (by norm_num : (1:ℝ) < 13)).trans_le h₁
  have lb : (n:ℝ)^(-P) ≤ |log (Bfun A 0 0 t/Bfun B 0 0 t)| :=
    (ContrastLists.short_scale np' L hl).trans bd
  obtain ⟨d,hd,eq⟩ := transfer n (K A 0 0) (K B 0 0) t _ _ ((n:ℝ)^(-(P+1))) tp pa pb
    (positive ha hp ea) (positive hb hp eb)
    (WindowMass.kernel A 0 0 n (by omega) h₁ h₂)
    (WindowMass.kernel B 0 0 n (by omega) h₁ h₂) h.1 (h.2.trans_le lb)
  refine ⟨d,hd,?_,?_,?_⟩
  · rw [(original ha np ea d).1]
    exact div_pos (positive ha hp ea d hd) (by positivity)
  · rw [(original hb np eb d).1]
    exact div_pos (positive hb hp eb d hd) (by positivity)
  · rw [ratio ha hb np ea eb d]
    exact eq
end
end Coupon.ShortSignal
namespace Coupon.IntegralGrowth
open Set Metric Real LogConjugate UniformSaddle SaddleArcs ContourAnalytic SaddleRelative
noncomputable section
theorem log_est {z : ℂ} (hz : z ≠ 0) :
    ‖Complex.log z‖ ≤ ‖z‖ + ‖z‖⁻¹ + π := by
  have hp := norm_pos_iff.mpr hz
  have a := log_le_sub_one_of_pos hp
  have b := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at b
  have c : |log ‖z‖| ≤ ‖z‖ + ‖z‖⁻¹ := abs_le.mpr ⟨by linarith,by linarith [inv_pos.mpr hp]⟩
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.log_re, Complex.log_im]
  exact add_le_add c (Complex.abs_arg_le_pi z)
theorem solve {z w : ℂ} {T : ℝ} (h : ‖z*w - 1‖ ≤ 1/2) (hl : 1 ≤ ‖w‖)
    (hu : ‖w‖ ≤ T) :
    z ≠ 0 ∧ ‖z‖ ≤ 2 ∧ ‖z‖⁻¹ ≤ 2*T ∧ ‖Complex.log z‖ ≤ 2+2*T+π := by
  have a := norm_sub_norm_le (z*w) 1
  have b := norm_sub_norm_le 1 (z*w)
  rw [norm_sub_rev] at b
  rw [norm_mul,norm_one] at a b
  have he : z ≠ 0 := by intro eq; simp [eq] at h; norm_num at h
  have hp := norm_pos_iff.mpr he
  have h₁ : ‖z‖ ≤ 2 := by nlinarith
  have h₂ : ‖z‖⁻¹ ≤ 2*T := by rw [inv_eq_one_div,div_le_iff₀ hp]; nlinarith
  exact ⟨he,h₁,h₂,(log_est he).trans (by linarith)⟩
variable {a C u c δ ε b : ℝ} {n l : ℕ} {g : List ℕ} {A : List ℝ}
    {x : Ici a → ℝ} {Z : ℂ → ℂ}
theorem gaussian_size (S : Settings C u c δ ε) (M : Model a u c δ n l g A x Z)
    (big : 1/(π*c) ≤ n) (i : Ici a) (hi : centers a i ≤ b)
    {α : ℂ} (ha : α ∈ ball (centers a i:ℂ) ε) :
    1 ≤ ‖gaussian (F A) Z α‖ ∧ ‖gaussian (F A) Z α‖ ≤ cap u * n * (1+b) := by
  have hc := S.cpos
  have pn := M.positive
  obtain ⟨hs,_,_,_,q⟩ := M.bounds.2 i
  obtain ⟨_,_,_,_,_,_,lo,up⟩ := q α (ball_subset_ball S.inverse ha)
  have e : ‖gaussian (F A) Z α‖^2 = 2*π*‖deriv (deriv (F A)) (Z α)‖ := by
    rw [← norm_pow,gaussian,root_sq,norm_mul,norm_mul,Complex.norm_ofNat,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
  have h₁ : 1 ≤ ‖gaussian (F A) Z α‖ := by
    have hl := lo.trans (Complex.re_le_norm _)
    have hn := (div_le_iff₀ (by positivity : 0 < π*c)).mp big
    have h' : 1 ≤ 2*π*‖deriv (deriv (F A)) (Z α)‖ := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*π))
      nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ π*c*n)]
    nlinarith [norm_nonneg (gaussian (F A) Z α)]
  refine ⟨h₁, ?_⟩
  calc
    _ ≤ ‖gaussian (F A) Z α‖^2 := by nlinarith
    _ ≤ 2*π*(coef u 2*n*size a i) := by rw [e]; exact mul_le_mul_of_nonneg_left up (by positivity)
    _ = cap u*n*size a i := by unfold cap; ring
    _ ≤ _ := by
      have h := coef_pos S.upos 2
      apply mul_le_mul_of_nonneg_left _ (by unfold cap; positivity)
      exact add_le_add_right hi _
theorem uniform (S : Settings C u c δ ε) (M : Model a u c δ n l g A x Z)
    (big : 1/(π*c) ≤ n) (large : 4 * constant C u c δ ^ 2 < n)
    (H : b ≤ C * log n) (i : Ici a) (hi : centers a i ≤ b)
    {α : ℂ} (ha : α ∈ ball (centers a i:ℂ) ε) :
    let z := IB (B A) (B A) n (Complex.exp ∘ Z) α
    z ≠ 0 ∧ ‖z‖ ≤ 2 ∧ ‖z‖⁻¹ ≤ 2 * (cap u * n * (1+b)) ∧
    ‖Complex.log z‖ ≤ 2+2*(cap u*n*(1+b))+π := by
  obtain ⟨lo,up⟩ := gaussian_size S M big i hi ha
  apply solve _ lo up
  have p := M.positive
  have h := (M.bounds.2 i).1
  have hs : 0 < (n:ℝ)*size a i := mul_pos (by positivity) (by linarith)
  apply (localized S M (by nlinarith [sq_nonneg (constant C u c δ)]) i (hi.trans H) ha).1.trans
  rw [div_le_iff₀ (sqrt_pos.mpr hs)]
  have hp := sqrt_pos.mpr hs
  have hq := Real.sq_sqrt hs.le
  nlinarith [show (n:ℝ) ≤ n*size a i from le_mul_of_one_le_right (by positivity) h]
theorem shifted (S : Settings C u c δ ε) (M : Model a u c δ n l g A x Z)
    (i : Ici a) (hi : centers a i ≤ b) {α : ℂ} (ha : α ∈ ball (centers a i:ℂ) ε) :
    ‖α‖ ≤ b+1 ∧ ‖Z α‖ ≤ |log u| + 2*(1+b) + 1 ∧
    ‖F A (Z α)‖ ≤ coef u 0*n*(1+b) := by
  obtain ⟨hs,lo,hu,_,q⟩ := M.bounds.2 i
  have h := (q α (ball_subset_ball S.inverse ha)).1
  have hc : 0 ≤ centers a i := by unfold centers; unfold size at hs; linarith
  have hb : size a i ≤ 1+b := add_le_add_right hi _
  have hd : ‖Z α-(x i:ℂ)‖ < 1/32 := by
    rw [mem_ball,dist_eq_norm] at h
    have le : δ / size a i ≤ δ := div_le_self S.dpos.le hs
    linarith [S.small]
  have hz : |x i| ≤ |log u| + 2*(1+b) := by
    have l := log_le_log S.upos lo
    rw [log_exp] at l
    have e := add_one_le_exp (x i)
    exact abs_le.mpr ⟨by linarith [neg_le_abs (log u)], by linarith [abs_nonneg (log u)]⟩
  refine ⟨?_,?_,?_⟩
  · rw [mem_ball,dist_eq_norm] at ha
    have le := norm_le_norm_sub_add α (centers a i:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc] at le
    linarith [S.half]
  · have le := norm_le_norm_sub_add (Z α) (x i:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at le
    linarith
  · have hl : A.length ≤ n := by rw [M.length]; omega
    simpa using majorant S.upos lo (hu.trans (by linarith : 2*size a i ≤ 2*(1+b)))
      A M.range hl hd 0
def amplitude (u b : ℝ) :=
  coef u 0 * (1+b) + (b+1) * (|log u|+2*(1+b)+1) + (2+2*cap u*(1+b)+π)
theorem log_growth (S : Settings C u c δ ε) (M : Model a u c δ n l g A x Z)
    (big : 1/(π*c) ≤ n) (large : 4 * constant C u c δ ^ 2 < n)
    (H : b ≤ C * log n) (i : Ici a) (hi : centers a i ≤ b)
    {α : ℂ} (ha : α ∈ ball (centers a i:ℂ) ε) :
    ‖LB (B A) (F A) Z n α‖ ≤ amplitude u b * n := by
  obtain ⟨v,w,h⟩ := shifted S M i hi ha
  have p := (uniform S M big large H i hi ha).2.2.2
  have pn : 1 ≤ (n:ℝ) := by exact_mod_cast M.positive
  have b₀ := (norm_nonneg α).trans v
  rw [LB]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_sub_le _ _).trans (add_le_add h le_rfl)) p).trans
  rw [norm_mul,norm_mul,Complex.norm_natCast]
  have u' := mul_le_mul (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg n)) w
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) b₀)
  unfold amplitude
  nlinarith [mul_le_mul_of_nonneg_left pn pi_pos.le]
end
end Coupon.IntegralGrowth
namespace Coupon.CompactPatch
open Set Metric Filter Real LogConjugate UniformSaddle SaddleArcs ContourAnalytic
open SaddleRelative TubeInterpolation ProbabilityBridge Unions
noncomputable section
def patch (a b ε : ℝ) : Set ℂ :=
  {z | ∃ i : Ici a, centers a i ≤ b ∧ z ∈ ball (centers a i:ℂ) ε}
variable {a b C u c δ ε : ℝ} {n : ℕ}
theorem opened (a b ε : ℝ) : IsOpen (patch a b ε) := by
  rw [isOpen_iff_mem_nhds]
  rintro α ⟨i,hi,h⟩
  exact Filter.mem_of_superset (isOpen_ball.mem_nhds h) (fun _ hm => ⟨i,hi,hm⟩)
theorem contains (he : 0 < ε) {t : ℝ} (h : t ∈ Icc a b) :
    (t:ℂ) ∈ patch a b ε := ⟨⟨t,h.1⟩,h.2,mem_ball_self he⟩
theorem subset (H : b ≤ C * log n) : patch a b ε ⊆ window a C ε n := by
  rintro z ⟨i,hi,h⟩
  exact ⟨i,hi.trans H,h⟩
theorem cycles {g : List ℕ} (hg : admissible g) : SaddleFamily.even g :=
  fun j hj => ⟨(hg j hj).1,le_trans (by decide) (hg j hj).2⟩
def Fits (a b D ε : ℝ) (n : ℕ) (g : List ℕ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (patch a b ε) ∧
  (∀ z ∈ patch a b ε, ‖f z‖ ≤ D*n) ∧
  (∀ t ∈ Icc a b, (f (t:ℂ)).im = 0) ∧
  ∀ d : ℕ, (d:ℝ)/n ∈ Icc a b → 0 < probability g d ∧
    (f ((d:ℂ)/n)).re = log (SeriesCoefficient.scale n d * probability g d)
theorem fit {g : List ℕ} {A : List ℝ} {x : Ici a → ℝ} {Z : ℂ → ℂ}
    (S : Settings C u c δ ε) (M : Model a u c δ n 0 g A x Z)
    (hg : admissible g) (big : 1/(π*c) ≤ n) (large : 4 * constant C u c δ ^ 2 < n)
    (H : b ≤ C * log n) :
    Fits a b (IntegralGrowth.amplitude u b) ε n g (LB (B A) (F A) Z n) := by
  have L : constant C u c δ ^ 2 < n := by nlinarith [sq_nonneg (constant C u c δ)]
  have h := conclude S M L
  have p := M.positive
  have e : g.sum = n := by have := M.count; omega
  have Bp := bridge g hg (by omega) h.entire (fun t => by simpa using h.product t)
  rw [e] at Bp
  refine ⟨((h.integrals _ h.entire).2.1.differentiableOn.mono (subset H)),?_,?_,?_⟩
  · rintro z ⟨i,hi,t⟩
    exact IntegralGrowth.log_growth S M big large H i hi t
  · intro t ht
    rw [(h.real_axis t (subset H (contains S.epos ht))).2.2.2, Complex.ofReal_im]
  · intro d hd
    obtain ⟨po,_,eq,_⟩ := h.grid _ h.entire d (subset H (contains S.epos hd))
    rw [SeriesCoefficient.coeff_re Bp] at eq po
    rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast] at eq
    rw [eq,Complex.ofReal_re]
    exact ⟨(mul_pos_iff_of_pos_left (SeriesCoefficient.scale_pos p d)).mp po,rfl⟩
theorem uniform (ha : 1/2 < a) (b : ℝ) :
    ∃ ε D : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ g : List ℕ,
      admissible g → g.sum=n → ∃ f, Fits a b D ε n g f := by
  obtain ⟨u,c,δ,ε,S,H⟩ := choose_settings ha (by norm_num : (0:ℝ)<1)
  refine ⟨ε,IntegralGrowth.amplitude u b,S.epos,?_⟩
  have grow := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [grow.eventually (eventually_ge_atTop (1/(π*c))),
    grow.eventually (eventually_gt_atTop (4 * constant 1 u c δ ^ 2)),
    (tendsto_log_atTop.comp grow).eventually (eventually_ge_atTop b),
    eventually_gt_atTop 0] with n h₁ h₂ h₃ hn
  intro g hg eq
  obtain ⟨A,x,Z,M⟩ := H 0 g (cycles hg) n hn (by omega)
  exact ⟨_,fit S M hg h₁ h₂ (by rw [one_mul]; exact h₃)⟩
theorem subtract {g h : List ℕ} {D : ℝ} {f q : ℂ → ℂ}
    (hn : 0 < n) (hf : Fits a b D ε n g f) (hq : Fits a b D ε n h q) :
    DifferentiableOn ℂ (f-q) (patch a b ε) ∧
    (∀ z ∈ patch a b ε, ‖(f-q) z‖ ≤ 2*D*n) ∧
    (∀ t ∈ Icc a b, ((f-q) (t:ℂ)).im = 0) ∧
    ∀ d : ℕ, (d:ℝ)/n ∈ Icc a b → 0 < probability g d ∧ 0 < probability h d ∧
      ((f-q) ((d:ℂ)/n)).re = log (probability g d / probability h d) := by
  refine ⟨hf.1.sub hq.1,?_,?_,?_⟩
  · intro z hz
    apply (norm_sub_le _ _).trans
    linarith [hf.2.1 z hz,hq.2.1 z hz]
  · intro t ht
    rw [Pi.sub_apply,Complex.sub_im,hf.2.2.1 t ht,hq.2.2.1 t ht,sub_zero]
  · intro d hd
    obtain ⟨p,e⟩ := hf.2.2.2 d hd
    obtain ⟨r,v⟩ := hq.2.2.2 d hd
    have u := SeriesCoefficient.scale_pos hn d
    refine ⟨p,r,?_⟩
    rw [Pi.sub_apply,Complex.sub_re,e,v,← log_div (mul_pos u p).ne' (mul_pos u r).ne',
      mul_div_mul_left _ _ u.ne']
end
end Coupon.CompactPatch
namespace Coupon.CompactShort
open Set Filter Real CompactDraw ProbabilityBridge Unions
noncomputable section
theorem sign {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ t : ℝ, 0 < t ∧ log (x/y) = t * (x-y) := by
  rw [log_div hx.ne' hy.ne']
  rcases lt_trichotomy x y with h|rfl|h
  · exact ⟨_,div_pos_of_neg_of_neg (sub_neg.mpr (log_lt_log hx h)) (sub_neg.mpr h),
      (div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne)).symm⟩
  · exact ⟨1,zero_lt_one, by ring⟩
  · exact ⟨_,div_pos (sub_pos.mpr (log_lt_log hy h)) (sub_pos.mpr h),
      (div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')).symm⟩
theorem restrict {s : ℕ → ℝ} {n : ℕ} {a b x y : ℝ} (hn : 0 < n)
    (hy : 0 ≤ y) (hl : x ≤ a) (hu : b ≤ y) :
    (reversals s n a b).ncard ≤ (reversals s n x y).ncard := by
  apply Set.ncard_le_ncard _ (CompactDraw.finite hn hy)
  rintro i ⟨j,h,v,w⟩
  exact ⟨j,h,Icc_subset_Icc hl hu v,Icc_subset_Icc hl hu w⟩
theorem density {n d : ℕ} {a b : ℝ} (hn : 0 < n)
    (ha : a ≤ 3/4) (hb : 8 ≤ b) (hd : d ∈ WindowMass.grid n) :
    (d:ℝ)/n ∈ Icc a b := by
  obtain ⟨hl,hu⟩ := WindowMass.member.mp hd
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨ha.trans ((le_div_iff₀ p).mpr ?_), ((div_le_iff₀ p).mpr ?_).trans hb⟩
  · linarith [show 3*(n:ℝ) ≤ 4*d by exact_mod_cast hl]
  · exact_mod_cast hu
theorem powers {n : ℕ} {D Q : ℝ} (hn : 2 ≤ n) (h : 2*D ≤ n) :
    2*D*n ≤ (n:ℝ)^(max 2 Q) ∧ (n:ℝ)^(-max 2 Q) ≤ (n:ℝ)^(-Q) := by
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  refine ⟨?_,Real.rpow_le_rpow_of_exponent_le p (neg_le_neg (le_max_right _ _))⟩
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le p (le_max_left _ _))
  rw [Real.rpow_two, sq]
  exact mul_le_mul_of_nonneg_right h (by positivity)
theorem short (a b L : ℝ) (ha : 1/2 < a) (hL : 0 ≤ L) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ (g h : List ℕ) (k : ℕ),
      admissible g → admissible h → g.sum = n → h.sum = n → 0 < k →
      (k:ℝ) ≤ L * log n → (∀ i < k, g.count i = h.count i) → g.count k ≠ h.count k →
      ((reversals (fun d => probability g d - probability h d) n a b).ncard:ℝ)
        ≤ B * log n := by
  let x := min a (3/4)
  let y := max b 8
  have hx : 1/2 < x := lt_min ha (by norm_num)
  have hx' : x ≤ 3/4 := min_le_right _ _
  have hy : 8 ≤ y := le_max_right _ _
  obtain ⟨ε,D,he,m⟩ := CompactPatch.uniform hx y
  obtain ⟨Q,_,u⟩ := ShortSignal.short L hL
  obtain ⟨B,hB,z⟩ := logarithmic x y (max 2 Q) ((by norm_num : (0:ℝ) ≤ 2).trans (le_max_left _ _))
    (CompactPatch.patch x y ε) (CompactPatch.opened _ _ _)
    (fun _ ht => CompactPatch.contains he ht)
  refine ⟨B,hB,?_⟩
  filter_upwards [m,u,eventually_ge_atTop 2,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (2*D))]
    with n H G hn hD
  intro g h k hg hh eg eh hk hl hc hne
  obtain ⟨f,hf⟩ := H g hg eg
  obtain ⟨q,hq⟩ := H h hh eh
  obtain ⟨d,hd,_,_,low⟩ := G g h k hg hh eg eh hk hl hc hne
  have np : 0 < n := by omega
  obtain ⟨hol,bd,im,eq⟩ := CompactPatch.subtract np hf hq
  obtain ⟨up,down⟩ := powers (Q:=Q) hn hD
  apply le_trans (Nat.cast_le.mpr (restrict (s:=fun i => probability g i - probability h i)
    np (by linarith : 0 ≤ y) (min_le_left a (3/4)) (le_max_left b 8)))
  refine z n hn _ (f-q) ⟨im,?_⟩ hol (fun w hw => (bd w hw).trans up) ?_
  · intro j hj
    obtain ⟨p,r,v⟩ := eq j hj
    obtain ⟨t,tp,e⟩ := sign p r
    exact ⟨t,tp,v.trans e⟩
  · have e := density np hx' hy hd
    refine ⟨(d:ℝ)/n,e,?_⟩
    rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
    apply le_trans _ (Complex.abs_re_le_norm _)
    rw [(eq d e).2.2]
    exact down.trans low
end
end Coupon.CompactShort
