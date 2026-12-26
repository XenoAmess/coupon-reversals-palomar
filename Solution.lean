module
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section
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
