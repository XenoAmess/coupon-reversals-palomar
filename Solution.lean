module
public import ProofLibrary
@[expose] public section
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
theorem inj_codeLetter {f : α → ℕ} (h : Function.Injective f) :
    Function.Injective (codeLetter f) := by
  intro a b e
  cases a <;> cases b <;> simp [codeLetter,h.eq_iff] at *
  assumption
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
theorem series (g : List ℕ) (j r : ℕ) (t : ℝ) :
    egf (K g j r) t (Bfun g j r t) := by
  have e : Bfun g j r t = (exp t-1)^j*coverProduct (exp t-1) (rest g r) := by
    by_cases h : r=0
    · simp [Bfun,rest,h,mul_comm]
    · simp [Bfun,rest,h,coverProduct]
      ring
  rw [e]
  exact prod_series (rest g r) t j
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
namespace Coupon.TailSign
open Finset Real Filter TailKernel TailWindow
noncomputable section
theorem geometric {e : ℝ} (hp : 0 ≤ e) (he : e ≤ 1/4) (q : ℕ) :
    (∑ i ∈ Finset.range q, 2 * e^(i+1)) ≤ 2/3 := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    rw [sum_range_succ']
    have h : (∑ i ∈ Finset.range q, 2 * e^(i+1+1)) =
        e * (∑ i ∈ Finset.range q, 2 * e^(i+1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ e (i+1)]
      ring
    rw [h,pow_one]
    linarith [mul_le_mul_of_nonneg_left ih hp]
theorem decay (n e : ℝ) (K : ℕ → ℝ) (q : ℕ)
    (hn : 0 < n) (hp : 0 ≤ e) (h : ∀ i, i < q → 0 < K i ∧ K (i+1)/K i ≤ e/n)
    (i : ℕ) (hi : i ≤ q) : n^i*K i ≤ e^i*K 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨p,l⟩ := h i hi
    have a := (div_le_div_iff₀ p hn).mp l
    calc
      _ = n^i * (K (i+1)*n) := by ring
      _ ≤ n^i * (e*K i) := mul_le_mul_of_nonneg_left a (by positivity)
      _ = e * (n^i*K i) := by ring
      _ ≤ e * (e^i*K 0) := mul_le_mul_of_nonneg_left (ih (by omega)) hp
      _ = _ := by ring
theorem leading (n e : ℝ) (K b : ℕ → ℝ) (q : ℕ)
    (hn : 0 < n) (hp : 0 ≤ e) (he : e ≤ 1/4) (hk : ∀ i, i ≤ q → 0 < K i)
    (h : ∀ i, i < q → K (i+1)/K i ≤ e/n) (h₀ : 1 ≤ b 0)
    (hb : ∀ i, 0 < i → i ≤ q → |b i| ≤ 2*n^i) :
    0 < ∑ i ∈ Finset.range (q+1), b i * K i := by
  have hK := hk 0 (by omega)
  have est : (∑ i ∈ Finset.range q, -(b (i+1)*K (i+1))) ≤ (2/3)*K 0 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (geometric hp he q) hK.le)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have l := Finset.mem_range.mp hi
    have d := decay n e K q hn hp (fun j p => ⟨hk j p.le,h j p⟩) (i+1) l
    rw [← neg_mul, mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_right
      ((neg_le_abs _).trans (hb (i+1) (by omega) l)) (hk (i+1) l).le)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left d (by norm_num)
  rw [Finset.sum_neg_distrib] at est
  rw [sum_range_succ']
  linarith [mul_le_mul_of_nonneg_right h₀ hK.le]
theorem sign :
    ∀ᶠ n : ℕ in atTop, ∀ (g : List ℕ) (m k d : ℕ) (b : ℕ → ℝ),
      n = m+g.sum → 2*k ≤ m → start n 20 ≤ d → 1 ≤ b 0 →
      (∀ i : ℕ, 0 < i → i ≤ (m-2*k)/4 → |b i| ≤ 2*(n:ℝ)^i) →
      0 < ∑ i ∈ Finset.range ((m-2*k)/4+1), b i * sequence g m k d i := by
  filter_upwards [ratio 20, TailWindow.numeric 20] with n hn ho
  intro g m k d b e hk hd h₀ hb
  have np := ho.2.1
  have nd : n ≤ d := by
    by_contra! h
    have lo := (ho.2.2 n (by omega) le_rfl).1
    unfold rate at lo
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,zero_div] at lo
    exact lt_irrefl _ lo
  have small : 4*exp (3-20) ≤ 1/4 := by
    rw [show (3:ℝ)-20 = -17 by norm_num,exp_neg,← div_eq_mul_inv]
    rw [div_le_iff₀ (exp_pos 17)]
    linarith [add_one_le_exp 17]
  refine leading n _ _ _ _ (by positivity) (by positivity) small ?_ ?_ h₀ hb
  · intro i hi
    exact kernel_pos g m (k+2*i) d (by omega) (by omega) (by omega)
  · intro i hi
    unfold sequence
    rw [show k+2*(i+1)=k+2*i+2 by omega]
    exact (hn g m (k+2*i) d e (by omega) hd).2.2
end
end Coupon.TailSign
namespace Coupon.TailSubsets
open Finset Filter
noncomputable section
theorem nil (j : ℕ) : choices [] j = if j=0 then 1 else 0 := by
  simp [choices,pairs,eq_comm]
theorem cons (g : List ℕ) (r j : ℕ) :
    choices (r::g) j = choices g j + if r ≤ j then choices g (j-r) else 0 := by
  unfold choices
  rw [pairs,List.countP_append,List.countP_map,List.countP_map]
  by_cases h : r ≤ j
  · rw [ite_eq_left h]
    congr 1
    apply List.countP_congr
    intro p _
    change decide (r+p.2 = j) = true ↔ decide (p.2 = j-r) = true
    simp [show r+p.2=j ↔ p.2=j-r by omega]
  · rw [ite_eq_right h]
    congr 1
    apply List.countP_eq_zero.mpr
    intro p _
    change ¬ decide (r+p.2 = j) = true
    simp [show r+p.2 ≠ j by omega]
theorem max_count (k s j : ℕ) (g : List ℕ)
    (hg : ∀ r ∈ g, k ≤ r) (hj : j < (s+1)*k) :
    choices g j ≤ (g.length+1)^s := by
  induction g generalizing s j with
  | nil =>
    simp only [List.length_nil,zero_add,one_pow,nil]
    split <;> omega
  | cons r g ih =>
    have hr := hg r (by simp)
    have ht : ∀ t ∈ g, k ≤ t := fun t h => hg t (by simp [h])
    rw [cons,List.length_cons]
    have a := ih s j ht hj
    split
    next h =>
      cases s with
      | zero => simp only [zero_add,one_mul] at hj; omega
      | succ s =>
        rw [Nat.succ_mul] at hj
        have b := ih s (j-r) ht (by omega)
        apply (Nat.add_le_add a b).trans
        rw [pow_succ, pow_succ, ← Nat.mul_succ]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) s)
    next =>
      rw [add_zero]
      exact a.trans (Nat.pow_le_pow_left (by omega) s)
theorem empty (g : List ℕ) (hg : ∀ i ∈ g, 0 < i) : choices g 0 = 1 := by
  induction g with
  | nil => rfl
  | cons r g ih =>
    have h := hg r (by simp)
    rw [cons,ite_eq_right (by omega),add_zero]
    exact ih fun i hi => hg i (by simp [hi])
theorem below (g : List ℕ) (k j : ℕ) (hg : ∀ i ∈ g, k ≤ i)
    (p : 0 < j) (l : j < k) : choices g j = 0 := by
  induction g with
  | nil => rw [nil, ite_eq_right (by omega)]
  | cons r g ih =>
    have h := hg r (by simp)
    rw [cons,ite_eq_right (by omega),add_zero]
    exact ih fun i hi => hg i (by simp [hi])
theorem first (g : List ℕ) (k : ℕ) (hk : 0 < k) (hg : ∀ i ∈ g, k ≤ i) :
    choices g k = g.count k := by
  induction g with
  | nil => simp [nil, hk.ne']
  | cons r g ih =>
    have h := hg r (by simp)
    have ht : ∀ i ∈ g, k ≤ i := fun i hi => hg i (by simp [hi])
    rw [cons,ih ht,List.count_cons]
    by_cases e : r=k
    · subst r
      simp [empty g (fun i hi => hk.trans_le (ht i hi))]
    · simp [show ¬ r ≤ k by omega,e]
theorem coarse (g : List ℕ) (k : ℕ) (hk : 4 ≤ k) (hg : ∀ i ∈ g, k ≤ i) :
    4*g.length ≤ g.sum := by
  induction g with
  | nil => simp
  | cons r g ih =>
    have h := hg r (by simp)
    have t := ih fun i hi => hg i (by simp [hi])
    rw [List.sum_cons,List.length_cons]
    omega
theorem bound (g : List ℕ) (k n i : ℕ) (hk : 4 ≤ k)
    (hg : ∀ r ∈ g, k ≤ r) (hu : g.sum ≤ n) (hn : 0 < n) (hi : 0 < i) :
    choices g (k+2*i) ≤ n^i := by
  have h := coarse g k hk hg
  apply (max_count k i _ g hg ?_).trans (Nat.pow_le_pow_left (by omega) _)
  rw [Nat.add_mul i 1 k,one_mul]
  have := Nat.mul_le_mul_left i hk
  omega
theorem diff_bound (l r : List ℕ) (k n i : ℕ) (hk : 4 ≤ k)
    (hl : ∀ a ∈ l, k ≤ a) (hr : ∀ a ∈ r, k ≤ a)
    (ul : l.sum ≤ n) (ur : r.sum ≤ n) (hn : 0 < n) (hi : 0 < i) :
    |diff l r (k+2*i)| ≤ 2*(n:ℝ)^i := by
  have a : (choices l (k+2*i):ℝ) ≤ (n:ℝ)^i := by exact_mod_cast bound l k n i hk hl ul hn hi
  have b : (choices r (k+2*i):ℝ) ≤ (n:ℝ)^i := by exact_mod_cast bound r k n i hk hr ur hn hi
  unfold diff
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (choices r (k+2*i)), Nat.cast_nonneg (α:=ℝ) (choices l (k+2*i))]
theorem dominant :
    ∀ᶠ n : ℕ in atTop, ∀ (g l r : List ℕ) (k d : ℕ),
      n = l.sum+g.sum → r.sum = l.sum → 4 ≤ k → 2*k ≤ l.sum →
      (∀ a ∈ l, k ≤ a) → (∀ a ∈ r, k ≤ a) → r.count k < l.count k →
      TailWindow.start n 20 ≤ d →
      0 < ∑ i ∈ Finset.range ((l.sum-2*k)/4+1),
        diff l r (k+2*i) * TailSign.sequence g l.sum k d i := by
  filter_upwards [TailSign.sign] with n h
  intro g l r k d e eq hk hk' hl hr hc hd
  apply h g l.sum k d (fun i => diff l r (k+2*i)) e hk' hd
  · simp only [mul_zero,add_zero,diff,first l k (by omega) hl, first r k (by omega) hr]
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 1+r.count k ≤ l.count k by omega)
  · intro i hi _
    exact diff_bound _ _ _ _ _ hk hl hr (by omega) (by omega) (by omega) hi
theorem sharp (g : List ℕ) (k n i : ℕ) (hk : 4 ≤ k)
    (hg : ∀ r ∈ g, k ≤ r) (hu : g.sum ≤ n) (hn : 0 < n) :
    choices g (k+2*i) ≤ n^(1+2*i/k) := by
  have h := coarse g k hk hg
  apply (max_count k (1+2*i/k) _ g hg ?_).trans (Nat.pow_le_pow_left (by omega) _)
  have a := Nat.mod_lt (2*i) (show 0 < k by omega)
  have b := Nat.mod_add_div (2*i) k
  rw [Nat.add_mul, Nat.add_mul, one_mul, Nat.mul_comm (2*i/k)]
  omega
theorem sum_small {e : ℝ} (hp : 0 ≤ e) (he : e ≤ 1/4) :
    2 * (∑' i : ℕ, e^(i+1)) < 1 := by
  have h := hasSum_geometric_of_lt_one hp (by linarith : e < 1)
  simp only [pow_succ]
  rw [(h.mul_right e).tsum_eq, inv_mul_eq_div,← mul_div_assoc,div_lt_iff₀ (by linarith : 0 < 1-e)]
  linarith
end
end Coupon.TailSubsets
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
namespace Coupon.TailPair
open Finset TailSubsets
noncomputable section
theorem member (g : List ℕ) (p : ℕ × ℕ) (h : p ∈ pairs g) :
    p.1+p.2 = g.sum := by
  induction g generalizing p with
  | nil => simp [pairs] at h; simp [h]
  | cons r g ih =>
    rw [pairs, List.mem_append] at h
    rw [List.sum_cons]
    rcases h with h|h <;>
      obtain ⟨⟨a,b⟩,hp,rfl⟩ := List.mem_map.mp h <;>
      have := ih _ hp <;> simp only at this ⊢ <;> omega
theorem flipped (g : List ℕ) :
    ((pairs g).map Prod.swap).Perm (pairs g) := by
  induction g with
  | nil => exact List.Perm.refl _
  | cons r g ih =>
    rw [pairs, List.map_append, List.map_map, List.map_map]
    apply List.Perm.trans _ List.perm_append_comm
    apply List.Perm.append
    · have a := ih.map (fun p : ℕ × ℕ => (p.1,r+p.2))
      rw [List.map_map] at a
      exact a
    · have a := ih.map (fun p : ℕ × ℕ => (r+p.1,p.2))
      rw [List.map_map] at a
      exact a
theorem mirror (g : List ℕ) (j : ℕ) (h : j ≤ g.sum) :
    choices g (g.sum-j) = choices g j := by
  unfold choices
  rw [← (flipped g).countP_eq (p:=fun p => decide (p.2 = j)), List.countP_map]
  apply List.countP_congr
  intro p hp
  have := member g p hp
  change decide (p.2=g.sum-j) = true ↔ decide (p.1=j) = true
  simp only [decide_eq_true_eq]
  omega
theorem parity (g : List ℕ) (hg : ∀ r ∈ g, r%2=0) (j : ℕ) (hj : j%2 ≠ 0) :
    choices g j = 0 := by
  induction g generalizing j with
  | nil => rw [nil,ite_eq_right (by omega)]
  | cons r g ih =>
    have e := hg r (by simp)
    have h : ∀ a ∈ g, a%2=0 := fun a ha => hg a (by simp [ha])
    rw [TailSubsets.cons, ih h j hj]
    split
    · rw [ih h (j-r) (by omega),zero_add]
    · rfl
theorem group (u v : ℂ) (m : ℕ) (l : List (ℕ × ℕ))
    (h : ∀ p ∈ l, p.1+p.2 = m) :
    termSum (fun p => u^p.1*v^p.2) l =
      ∑ j ∈ Finset.range (m+1), (l.countP fun p => decide (p.2=j) : ℂ)*(u^(m-j)*v^j) := by
  induction l with
  | nil => simp [termSum]
  | cons p l ih =>
    have e := h p (by simp)
    rw [termSum, ih (fun q hq => h q (by simp [hq]))]
    simp only [List.countP_cons, decide_eq_true_eq, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    simp only [Nat.cast_ite, Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq]
    rw [ite_eq_left (by simp;omega),show m-p.2=p.1 by omega,add_comm]
theorem product (g : List ℕ) (y u v : ℂ) (a : u+v=y) (b : u*v= -y) :
    coverProduct y g =
      ∑ j ∈ Finset.range (g.sum+1), (choices g j:ℂ)*(u^(g.sum-j)*v^j) := by
  rw [Coupon.expand y u v a b g]
  exact group u v _ _ (member g)
theorem pack (F : ℕ → ℂ) (m : ℕ) :
    ∑ j ∈ Finset.range (m+1), F j = ∑ j ∈ Finset.range (m+1), fold m F j := by
  unfold fold
  rw [Finset.sum_add_distrib,← Finset.sum_range_reflect (fun j => if 2*j<m then F (m-j) else 0)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [show m+1-1=m by omega, Nat.sub_sub_self (by omega : i ≤ m)]
  split_ifs <;> first | omega | simp
theorem roots (y : ℝ) : ∃ u v : ℂ, u+v=y ∧ u*v= -(y:ℂ) := by
  let D := y^2+4*y
  have ex : ∃ z : ℂ, z^2 = D := by
    by_cases h : 0 ≤ D
    · refine ⟨(Real.sqrt D:ℂ),?_⟩
      exact_mod_cast Real.sq_sqrt h
    · refine ⟨Complex.I*(Real.sqrt (-D):ℂ),?_⟩
      rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow, Real.sq_sqrt (by linarith),Complex.ofReal_neg]
      ring
  obtain ⟨z,hz⟩ := ex
  refine ⟨((y:ℂ)+z)/2,((y:ℂ)-z)/2,by ring,?_⟩
  unfold D at hz
  push_cast at hz
  linear_combination -hz/4
theorem signed (l r : List ℕ) (e : r.sum = l.sum)
    (y u v : ℂ) (a : u+v=y) (b : u*v= -y) :
    coverProduct y l - coverProduct y r =
      ∑ i ∈ Finset.range (l.sum+1), fold l.sum (part l r u v) i := by
  rw [product _ _ _ _ a b,product _ _ _ _ a b,e, ← Finset.sum_sub_distrib,← pack]
  simp [part,diff,sub_mul]
theorem even_term (l r : List ℕ) (e : r.sum = l.sum)
    (y u v : ℂ) (a : u+v=y) (b : u*v= -y) (i : ℕ) (p : i%2=0) (hi : 2*i ≤ l.sum) :
    fold l.sum (part l r u v) i = (diff l r i:ℂ)*y^i*
      (if l.sum-2*i = 0 then 1 else Coupon.cycle y (l.sum-2*i)) := by
  have f : diff l r (l.sum-i) = diff l r i := by
    unfold diff
    rw [mirror l i (by omega),← e,mirror r i (by omega)]
  unfold fold part
  rw [ite_eq_left hi,f,Nat.sub_sub_self (by omega : i ≤ l.sum)]
  by_cases z : 2*i = l.sum
  · rw [ite_eq_right (by omega),ite_eq_left (by omega),show l.sum-i=i by omega]
    have q := Coupon.midpoint y u v b (i/2)
    rw [show i/2+i/2=i by omega] at q
    rw [q,add_zero,mul_one]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega),← mul_add]
    have q := Coupon.paired y u v a b (i/2) (l.sum-2*i)
    rw [show i/2+i/2=i by omega, show l.sum-2*i+i=l.sum-i by omega,mul_comm (v^i)] at q
    rw [q,mul_assoc]
theorem vanish (l r : List ℕ) (k j : ℕ) (e : r.sum = l.sum)
    (hk : 0 < k) (hl : ∀ i ∈ l, k ≤ i) (hr : ∀ i ∈ r, k ≤ i)
    (el : ∀ i ∈ l, i%2=0) (er : ∀ i ∈ r, i%2=0)
    (h : j < k ∨ j%2 ≠ 0) (hj : 2*j ≤ l.sum) (u v : ℂ) :
    fold l.sum (part l r u v) j = 0 := by
  have z : diff l r j = 0 := by
    unfold diff
    rcases h with h|h
    · by_cases p : 0 < j
      · rw [below l k j hl p h, below r k j hr p h]; simp
      · rw [show j=0 by omega, TailSubsets.empty l (fun i hi => hk.trans_le (hl i hi)),
          TailSubsets.empty r (fun i hi => hk.trans_le (hr i hi))]
        simp
    · rw [parity l el j h, parity r er j h]
      simp
  have z' : diff l r (l.sum-j) = 0 := by
    unfold diff
    rw [mirror l j (by omega),← e, mirror r j (by omega)]
    exact z
  simp [fold, part, z, z']
theorem restrict (l r : List ℕ) (k : ℕ) (e : r.sum = l.sum)
    (hk : 0 < k) (ek : k%2=0) (sk : 2*k ≤ l.sum)
    (hl : ∀ i ∈ l, k ≤ i) (hr : ∀ i ∈ r, k ≤ i)
    (el : ∀ i ∈ l, i%2=0) (er : ∀ i ∈ r, i%2=0) (u v : ℂ) :
    ∑ j ∈ Finset.range (l.sum+1), fold l.sum (part l r u v) j =
      ∑ i ∈ Finset.range ((l.sum-2*k)/4+1), fold l.sum (part l r u v) (k+2*i) := by
  let s := Finset.range ((l.sum-2*k)/4+1)
  let f := fun i => k+2*i
  have inj : Set.InjOn f ↑s := by intro i _ j _ h; unfold f at h; omega
  have sub : s.image f ⊆ Finset.range (l.sum+1) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_range]
    have := Finset.mem_range.mp hi
    unfold f
    omega
  rw [← Finset.sum_image (f := fold l.sum (part l r u v)) inj]
  symm
  apply Finset.sum_subset sub
  intro j _ hj
  by_cases h : 2*j ≤ l.sum
  · apply vanish l r k j e hk hl hr el er _ h
    by_contra! hn
    apply hj
    exact Finset.mem_image.mpr ⟨(j-k)/2,Finset.mem_range.mpr (by omega),by unfold f;omega⟩
  · simp [fold,h,show ¬2*j<l.sum by omega]
theorem coe_cycle (y : ℝ) (r : ℕ) : ((Coupon.cycle y r:ℝ):ℂ) = Coupon.cycle (y:ℂ) r := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    match r with
    | 0 => simp [Coupon.cycle]
    | 1 => rfl
    | r+2 =>
      rw [Coupon.cycle,Coupon.cycle,Complex.ofReal_mul,Complex.ofReal_add,ih r (by omega),
        ih (r+1) (by omega)]
theorem coe_product (y : ℝ) (g : List ℕ) :
    ((Coupon.coverProduct y g:ℝ):ℂ) = Coupon.coverProduct (y:ℂ) g := by
  induction g with
  | nil => simp [Coupon.coverProduct]
  | cons r g ih =>
    rw [Coupon.coverProduct,Coupon.coverProduct,Complex.ofReal_mul,coe_cycle,ih]
theorem real_difference (l r : List ℕ) (k : ℕ) (e : r.sum = l.sum)
    (hk : 0 < k) (ek : k%2=0) (sk : 2*k ≤ l.sum)
    (hl : ∀ i ∈ l, k ≤ i) (hr : ∀ i ∈ r, k ≤ i)
    (el : ∀ i ∈ l, i%2=0) (er : ∀ i ∈ r, i%2=0) (y : ℝ) :
    coverProduct y l - coverProduct y r =
      ∑ i ∈ Finset.range ((l.sum-2*k)/4+1),
        diff l r (k+2*i) * y^(k+2*i) *
          (if l.sum-2*(k+2*i) = 0 then 1 else Coupon.cycle y (l.sum-2*(k+2*i))) := by
  obtain ⟨u,v,a,b⟩ := roots y
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,coe_product,coe_product,signed l r e _ _ _ a b,
    restrict l r k e hk ek sk hl hr el er u v,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [even_term l r e _ _ _ a b _ (by omega) (by omega)]
  split <;> simp [coe_cycle]
end
end Coupon.TailPair
namespace Coupon.PairContour
open Metric Set UniformSaddle LogConjugate ContourAnalytic SaddleArcs SaddleRelative
open scoped Real
noncomputable section
theorem central_decay {a u c δ : ℝ} (hu : 0 < u)
    (hd : 0 < δ) (hr : δ ≤ 1/64) (hs : 2 * coef u 3 * δ ≤ c)
    {n : ℕ} (hn : 0 < n) {A : List ℝ} (hA : ∀ j ∈ A, -1 ≤ j ∧ j ≤ 3)
    (hl : A.length ≤ n) {x : Ici a → ℝ} {Z : ℂ → ℂ} (h : Estimates a u c δ n A x Z)
    (i : Ici a) {α : ℂ} (hα : α ∈ ball (centers a i:ℂ) (δ*c/2)) :
    let D := δ / size a i / 4
    let R := (n:ℝ) * size a i
    ∀ θ : ℝ, |θ| ≤ D →
    ‖integrand (B A) (B A) (fun β => Complex.exp (Z β)) n α θ‖ ≤
      Real.exp (-((c/2)*R)*θ^2/4) := by
  intro D R
  obtain ⟨s,hx,hx',_,q⟩ := h.2 i
  obtain ⟨m,eq,_,_,_,_,lo,_⟩ := q α hα
  have hH : 0 < size a i := by linarith
  have hp := coef_pos hu 3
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
  intro θ ht
  rw [exact_phase A hA hZ eq θ (ht.trans_lt dr)]
  apply LocalGaussian.perturbed_decay (by unfold R; positivity) low _
    ((mul_le_mul_of_nonneg_left ht hp.le).trans sm)
  apply CubicTaylor.arc_remainder hf (ht.trans_lt dr)
  intro w hw
  apply third
  rw [mem_closedBall,dist_eq_norm]
  have hw' := norm_sub_le_of_mem_segment hw
  rw [add_sub_cancel_left,CubicTaylor.norm_shift] at hw'
  exact hw'.trans ht
variable {a b C u c δ ε : ℝ} {n l : ℕ} {g : List ℕ} {A : List ℝ}
    {x : Ici a → ℝ} {Z : ℂ → ℂ}
theorem inner (S : Settings C u c δ ε) (M : Model a u c δ n l g A x Z)
    (i : Ici a) (hi : centers a i ≤ b) {α : ℂ} (ha : α ∈ ball (centers a i:ℂ) ε)
    {θ : ℝ} (ht : |θ| ≤ δ / (1+b) / 4) :
    ‖integrand (B A) (B A) (Complex.exp ∘ Z) n α θ‖ ≤ 1 := by
  have hp := (M.bounds.2 i).1
  have h : size a i ≤ 1+b := add_le_add_right hi _
  have t : |θ| ≤ δ / size a i / 4 := ht.trans
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left S.dpos.le (by linarith) h) (by norm_num))
  have lA : A.length ≤ n := by rw [M.length]; omega
  apply (central_decay S.upos S.dpos S.small S.third M.positive M.range lA M.bounds i
    (ball_subset_ball S.inverse ha) θ t).trans
  have hc := S.cpos
  apply Real.exp_le_one_iff.mpr
  have q : 0 ≤ (c/2*((n:ℝ)*size a i))*θ^2 := by
    have : 0 < size a i := by linarith
    positivity
  linarith
theorem representation (M : Model a u c δ n l g A x Z) :
    ∃ (s : Finset ℕ) (p : ℕ → ℝ), (∀ j ∈ s, 0 ≤ p j) ∧
      (∀ j ∈ s, n ≤ 2*j) ∧ B A = OuterIntegral.sumExp s p := by
  obtain ⟨m,hm⟩ := even_count M
  obtain ⟨s,p,hp,hj,e⟩ := OuterIntegral.representation l g M.cycles
    (show 0 < m by have := M.positive; omega) (M.count.trans hm) M.product
  exact ⟨s,p,hp,fun j h => by have := hj j h; omega,e⟩
theorem radial {s : Finset ℕ} {p : ℕ → ℝ} (hp : ∀ j ∈ s, 0 ≤ p j)
    {w : ℝ} (hw : 0 ≤ w) :
    (∑ j ∈ s, p j * (Real.exp w-1)^j) = ‖OuterIntegral.sumExp s p w‖ := by
  have h : 0 ≤ Real.exp w-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hw)
  have e : OuterIntegral.sumExp s p w = ((∑ j ∈ s, p j * (Real.exp w-1)^j : ℝ):ℂ) := by
    unfold OuterIntegral.sumExp
    push_cast
    rfl
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact Finset.sum_nonneg fun j hj => mul_nonneg (hp j hj) (pow_nonneg h j)
theorem outer (S : Settings C u c δ ε) {D : ℝ} (hd : 0 < D) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧
    ∀ {n l j : ℕ} {g h : List ℕ} {A P : List ℝ} {x y : Ici a → ℝ} {Z Y : ℂ → ℂ},
    Model a u c δ n l g A x Z → Model a u c δ n j h P y Y →
    ∀ α ∈ window a C η n, ∀ θ : ℝ, D ≤ |θ| → |θ| ≤ π →
    ‖integrand (B A) (B P) (Complex.exp ∘ Z) n α θ‖ ≤
      ‖B P (‖Complex.exp (Z α)‖:ℂ)‖ / ‖B A (‖Complex.exp (Z α)‖:ℂ)‖ := by
  obtain ⟨η,hη,le,H⟩ := OuterUniform.outside (a:=a) S (half_pos hd)
  refine ⟨η,hη,le,?_⟩
  intro n l j g h A P x y Z Y M N α ha θ ht tt
  obtain ⟨s,p,hp,hj,e⟩ := representation N
  have ha' : α ∈ window a C ε n := by
    obtain ⟨i,hi,v⟩ := ha
    exact ⟨i,hi,ball_subset_ball le v⟩
  have b := (curvature S M ha').1
  have f : D/2 ≤ (1+α.re)*|θ| := by nlinarith [abs_nonneg θ]
  have z := H M α ha θ f tt s p hp hj
  dsimp only at z
  rw [radial hp (norm_nonneg _),← e] at z
  apply z.trans
  apply mul_le_of_le_one_right (by positivity)
  apply Real.exp_le_one_iff.mpr
  have r : 0 ≤ beta u := by have := S.upos; unfold beta; positivity
  have s₀ : 0 ≤ 1+α.re := by linarith
  have q : 0 ≤ (n:ℝ)*(beta u/4)*(1+α.re)*θ^2 := by positivity
  linarith
theorem replace_factor (P Q t : ℂ → ℂ) (n : ℕ) (α : ℂ) (θ : ℝ) {L : ℝ} (hl : 0 ≤ L)
    (h : ‖Q (t α * rotation θ)‖ ≤ L * ‖P (t α * rotation θ)‖)
    (hp : ‖integrand P P t n α θ‖ ≤ 1) :
    ‖integrand P Q t n α θ‖ ≤ L := by
  rw [integrand,norm_mul,norm_div] at hp ⊢
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (norm_nonneg _))
    (norm_nonneg _)).trans
  rw [mul_div_assoc,mul_assoc]
  exact mul_le_of_le_one_right hl hp
theorem integral (P Q t : ℂ → ℂ) (n : ℕ) (α : ℂ) {L : ℝ}
    (h : ∀ θ : ℝ, |θ| ≤ π → ‖integrand P Q t n α θ‖ ≤ L) :
    ‖IB P Q n t α‖ ≤ L := by
  have hh : ‖∫ θ in -π..π, integrand P Q t n α θ‖ ≤ L * |π - -π| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ ht
    rw [uIoc_of_le (by linarith [Real.pi_pos] : -π ≤ π)] at ht
    exact h θ (abs_le.mpr ⟨ht.1.le,ht.2⟩)
  rw [IB,norm_mul,norm_div,norm_one,norm_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq
  rw [abs_of_pos (by linarith [Real.pi_pos] : 0 < π - -π)]
  field_simp
  ring
theorem transfer (S : Settings C u c δ ε) {D : ℝ}
    (hd : 0 < D) (hD : D ≤ δ / (1+b) / 4) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧
    ∀ {n l j : ℕ} {g h : List ℕ} {A P : List ℝ} {x y : Ici a → ℝ} {Z Y : ℂ → ℂ},
    Model a u c δ n l g A x Z → Model a u c δ n j h P y Y →
    b ≤ C * Real.log n → ∀ i : Ici a, centers a i ≤ b →
    ∀ α ∈ ball (centers a i:ℂ) η, ∀ L : ℝ, 0 ≤ L →
    (∀ θ : ℝ, |θ| ≤ D →
      ‖B P (Complex.exp (Z α + Complex.I*θ))‖ ≤ L * ‖B A (Complex.exp (Z α + Complex.I*θ))‖) →
    ‖B P (‖Complex.exp (Z α)‖:ℂ)‖ ≤ L * ‖B A (‖Complex.exp (Z α)‖:ℂ)‖ →
    ‖IB (B A) (B P) n (Complex.exp ∘ Z) α‖ ≤ L := by
  obtain ⟨η,hη,le,H⟩ := outer (a:=a) S hd
  refine ⟨η,hη,le,?_⟩
  intro n l j g h A P x y Z Y M N big i hi α ha L hl hb hr
  apply integral
  intro θ ht
  rcases le_total |θ| D with v|v
  · apply replace_factor _ _ _ _ _ _ hl _ (inner S M i hi (ball_subset_ball le ha) (v.trans hD))
    simpa only [Function.comp_apply,rotation,Complex.exp_add,mul_comm Complex.I] using hb θ v
  · apply (H M N α ⟨i,hi.trans big,ha⟩ θ v ht).trans
    by_cases z : B A (‖Complex.exp (Z α)‖:ℂ) = 0
    · rw [z,norm_zero,div_zero]; exact hl
    · exact (div_le_iff₀ (norm_pos_iff.mpr z)).mpr hr
end
end Coupon.PairContour
namespace Coupon.RootTube
open Set Metric RemoteRoots Real SaddleArcs LogSwitch ContourAnalytic UniformSaddle SaddleRelative
noncomputable section
theorem real_bounds {t : ℝ} (ht : 0 < t) :
    largeRoot t ≠ 0 ∧ ‖ratio t‖ < 1 := by
  obtain ⟨a,_,b⟩ := real_axis ht
  have p : 0 < exp t-1 := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  obtain ⟨h,k,_,_⟩ := root_bounds p
  have e := (root_relations p).1
  rw [a,b, Complex.norm_real, Real.norm_eq_abs,abs_of_pos (div_pos (neg_pos.mpr k) h)]
  exact ⟨Complex.ofReal_ne_zero.mpr h.ne', (div_lt_one h).mpr (by linarith)⟩
theorem smooth {t : ℝ} (ht : 0 < t) :
    ContinuousAt largeRoot (t:ℂ) ∧ ContinuousAt ratio (t:ℂ) := by
  have d : disc (Complex.exp (-(t:ℂ))) ∈ Complex.slitPlane := by
    have h : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
    have p : 0 < (1-exp (-t))*(1+3*exp (-t)) := by
      have := sub_pos.mpr h
      positivity
    have e : disc (Complex.exp (-(t:ℂ))) =
        (((1-exp (-t))*(1+3*exp (-t)):ℝ):ℂ) := by unfold disc; push_cast; rfl
    rw [e]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl p)
  have q : ContinuousAt (fun z => principalRoot (disc (Complex.exp (-z)))) (t:ℂ) := by
    unfold principalRoot
    have c : ContinuousAt (fun z => disc (Complex.exp (-z))) (t:ℂ) := by
      unfold disc
      fun_prop
    have v : ContinuousAt principalRoot (disc (Complex.exp (-(t:ℂ)))) := by
      apply (((Complex.differentiableAt_log d).mul_const (1/2:ℂ)).cexp.continuousAt).congr
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds d] with z hz
      exact (Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hz) (1/2:ℂ)).symm
    exact v.comp (f := fun z => disc (Complex.exp (-z))) c
  have u : ContinuousAt largeRoot (t:ℂ) := by
    unfold largeRoot RemoteRoots.up
    fun_prop
  have v : ContinuousAt smallRoot (t:ℂ) := by
    unfold smallRoot down
    fun_prop
  exact ⟨u,v.neg.div u (real_bounds ht).1⟩
theorem neighborhood (l r : ℝ) (he : l ≤ r) :
    ∃ v d : ℝ, 0 < v ∧ v < 1 ∧ 0 < d ∧ ∀ x ∈ Icc l r, ∀ z : ℂ, ‖z-x‖ ≤ d →
    largeRoot (Complex.exp z) ≠ 0 ∧ sizeRatio z ≤ v := by
  let K : Set ℂ := Complex.ofReal '' Icc l r
  have compact : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have regular (z : ℂ) (hz : z ∈ K) :
      ContinuousAt (fun w => largeRoot (Complex.exp w)) z ∧ ContinuousAt sizeRatio z ∧
      largeRoot (Complex.exp z) ≠ 0 ∧ sizeRatio z < 1 := by
    obtain ⟨x,_,rfl⟩ := hz
    have a := smooth (exp_pos x)
    have b := real_bounds (exp_pos x)
    rw [Complex.ofReal_exp] at a b
    exact ⟨a.1.comp Complex.continuous_exp.continuousAt,
      (a.2.comp Complex.continuous_exp.continuousAt).norm,b⟩
  obtain ⟨y,hy,m⟩ := compact.exists_isMaxOn (f := sizeRatio)
    ⟨l,l,left_mem_Icc.mpr he,rfl⟩ (fun z hz => (regular z hz).2.1.continuousWithinAt)
  let v := (1 + sizeRatio y)/2
  have lo : 0 ≤ sizeRatio y := norm_nonneg _
  have hi := (regular y hy).2.2.2
  have vp : 0 < v := by unfold v; linarith
  have vu : v < 1 := by unfold v; linarith
  let U := {z : ℂ | largeRoot (Complex.exp z) ≠ 0 ∧ sizeRatio z < v}
  have sub : K ⊆ interior U := by
    intro z hz
    have a := regular z hz
    have h : sizeRatio z ≤ sizeRatio y := m hz
    have e : sizeRatio z < v := by unfold v; linarith
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.inter_mem (a.1.eventually_ne a.2.2.1)
      (a.2.1.eventually (gt_mem_nhds e))
  obtain ⟨d,dp,h⟩ := compact.exists_cthickening_subset_open isOpen_interior sub
  refine ⟨v,d,vp,vu,dp,?_⟩
  intro x hx z hz
  have p : z ∈ U := interior_subset (h (mem_cthickening_of_dist_le z (x:ℂ) d K
    ⟨x,hx,rfl⟩ (by rwa [dist_eq_norm])))
  exact ⟨p.1,p.2.le⟩
theorem compact (a b : ℝ) (hb : 0 ≤ b) {C u c δ ε : ℝ} (S : Settings C u c δ ε) :
    ∃ v η : ℝ, 0 < v ∧ v < 1 ∧ 0 < η ∧ η ≤ ε ∧
    ∀ {n l j : ℕ} {g h : List ℕ} {A P : List ℝ} {x y : Ici a → ℝ} {Z Y : ℂ → ℂ},
    Model a u c δ n l g A x Z → Model a u c δ n j h P y Y →
    b ≤ C * log n → ∀ i : Ici a, centers a i ≤ b →
    ∀ α ∈ ball (centers a i:ℂ) η, ∀ L : ℝ, 0 ≤ L →
    (∀ w : ℂ, Good v w → ‖B P w‖ ≤ L * ‖B A w‖) →
    ‖IB (B A) (B P) n (Complex.exp ∘ Z) α‖ ≤ L := by
  obtain ⟨v,d,hv,hu,hd,H⟩ := neighborhood (log u) (max (log u) (2*(1+b))) (le_max_left _ _)
  let D := min (d/2) (δ / (1+b) / 4)
  have hp := S.dpos
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨η,hη,hε,T⟩ := PairContour.transfer (a:=a) S hD (min_le_right _ _)
  have hc := S.cpos
  refine ⟨v,min η (d*c/4),hv,hu,by positivity,(min_le_left _ _).trans hε,?_⟩
  intro n l j g g₂ A P x y Z Y M N big i hi α ha L hL h
  have z := ball_subset_ball (min_le_left _ _) ha
  have z' : α ∈ ball (centers a i:ℂ) ε := ball_subset_ball hε z
  obtain ⟨hs,lo,up,_,q⟩ := M.bounds.2 i
  have hx : x i ∈ Icc (log u) (max (log u) (2*(1+b))) := by
    have low := log_le_log S.upos lo
    rw [log_exp] at low
    have t : size a i ≤ 1+b := add_le_add_right hi _
    exact ⟨low,le_max_of_le_right (by linarith [add_one_le_exp (x i)])⟩
  have hZ : ‖Z α - (x i:ℂ)‖ ≤ d/2 := by
    apply (q α (ball_subset_ball S.inverse z')).2.2.2.1.trans
    rw [div_le_iff₀ (mul_pos hc (by linarith : 0 < size a i))]
    rw [mem_ball,dist_eq_norm] at ha
    have e := ha.trans_le (min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left hs (mul_pos hd hc).le]
  apply T M N big i hi α z L hL
  · intro θ ht
    apply h
    apply H _ hx
    rw [add_sub_right_comm]
    apply (norm_add_le _ _).trans
    rw [CubicTaylor.norm_shift]
    have h₀ : |θ| ≤ d/2 := ht.trans (min_le_left _ _)
    linarith
  · rw [Complex.norm_exp,Complex.ofReal_exp]
    apply h
    apply H _ hx
    have p := (Complex.abs_re_le_norm _).trans hZ
    simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      Complex.sub_re,Complex.ofReal_re] using p.trans (half_le_self hd.le)
end
end Coupon.RootTube
namespace Coupon.PairedExtension
open Set Filter SaddleArcs SaddleRelative RemoteRoots RootTube TailTrace
open scoped Topology
noncomputable section
theorem hol_cycle (i : ℕ) : Differentiable ℂ (fun z : ℂ => Coupon.cycle z i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    match i with
    | 0 => simp only [Coupon.cycle]; exact differentiable_const _
    | 1 => simp only [Coupon.cycle]; exact differentiable_id
    | i+2 =>
      simp only [Coupon.cycle]
      exact differentiable_id.mul ((ih (i+1) (by omega)).add (ih i (by omega)))
theorem hol_product (g : List ℕ) : Differentiable ℂ (fun z : ℂ => Coupon.coverProduct z g) := by
  induction g with
  | nil => simp only [Coupon.coverProduct]; exact differentiable_const _
  | cons i g ih =>
    simp only [Coupon.coverProduct]
    exact (hol_cycle i).mul ih
theorem actual {a u c δ : ℝ} {n l : ℕ} {g : List ℕ} {A : List ℝ}
    {x : Ici a → ℝ} {Z : ℂ → ℂ} (M : Model a u c δ n l g A x Z) :
    B A = fun t => (Complex.exp t-1)^l * Coupon.coverProduct (Complex.exp t-1) g := by
  let P := fun t => (Complex.exp t-1)^l * Coupon.coverProduct (Complex.exp t-1) g
  have en : Differentiable ℂ P := by
    have h : Differentiable ℂ (fun t => Complex.exp t-1) := by fun_prop
    exact (h.pow l).mul ((hol_product g).comp h)
  have real (t : ℝ) : B A t = P t := by
    rw [TubeInterpolation.real_product M, TailWords.same_product,Complex.ofReal_mul,
        TailPair.coe_product,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_exp,
        Complex.ofReal_one]
  apply AnalyticOnNhd.eq_of_frequently_eq (z₀ := ((0:ℝ):ℂ))
    ((entire A).differentiableOn.analyticOnNhd isOpen_univ)
    (en.differentiableOn.analyticOnNhd isOpen_univ)
  by_contra hn
  have hm : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] ((0:ℝ):ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun t ht => by simpa using ht
  obtain ⟨t,h⟩ := (hm.eventually (not_frequently.mp hn)).exists
  exact h (real t)
theorem control {v : ℝ} {z : ℂ} (hz : Good v z) (hv : v < 1) (r : ℕ) :
    1-v ≤ ‖remFactor z r‖ ∧ ‖remFactor z r‖ ≤ 2 := by
  have h := hz.2
  have p := (norm_nonneg _).trans h
  unfold remFactor
  split
  · rw [norm_one]; constructor <;> linarith
  next hn =>
    have b : ‖(-ratio z)^r‖ ≤ v := by
      rw [norm_pow,norm_neg]
      exact (pow_le_of_le_one (norm_nonneg _) (h.trans hv.le) hn).trans h
    have l := norm_sub_norm_le (1:ℂ) (-(-ratio z)^r)
    have u := norm_add_le (1:ℂ) ((-ratio z)^r)
    rw [norm_one,norm_neg,sub_neg_eq_add] at l
    rw [norm_one] at u
    constructor <;> linarith
theorem expand {a u c δ : ℝ} {n j m : ℕ} {g : List ℕ} {A : List ℝ}
    {x : Ici a → ℝ} {Z : ℂ → ℂ}
    (M : Model a u c δ n j (rest g (m-2*j)) A x Z) (hs : 2*j ≤ m)
    {z : ℂ} (hz : largeRoot z ≠ 0) :
    B A z = Coupon.coverProduct (Complex.exp z-1) g * largeRoot z^m *
      ratio z^j * remFactor z (m-2*j) := by
  let y := Complex.exp z-1
  obtain ⟨su,pr⟩ := identities z
  have eq : smallRoot z = largeRoot z * (-ratio z) := by
    unfold ratio
    field_simp
  have p : y = largeRoot z^2 * ratio z := by
    rw [eq] at pr
    unfold y
    apply neg_injective
    rw [← pr]
    ring
  have q (r : ℕ) : Coupon.coverProduct y (rest g r) =
      largeRoot z^r * remFactor z r * Coupon.coverProduct y g := by
    by_cases hr : r=0
    · simp [hr,rest,remFactor]
    rw [rest,ite_eq_right hr,Coupon.coverProduct,Coupon.trace y _ _ su pr,eq,
      remFactor,ite_eq_right hr,mul_pow]
    ring
  have e : largeRoot z^m = largeRoot z^(2*j) * largeRoot z^(m-2*j) := by
    rw [← pow_add,Nat.add_sub_of_le hs]
  rw [actual M]
  change y^j * Coupon.coverProduct y (rest g (m-2*j)) = _
  rw [q,show y^j = largeRoot z^(2*j)*ratio z^j by rw [p,mul_pow,pow_mul],e]
  unfold y
  ring
theorem compare {a u c δ : ℝ} {n k i m : ℕ} {g : List ℕ} {A P : List ℝ}
    {x y : Ici a → ℝ} {Z Y : ℂ → ℂ}
    (M : Model a u c δ n k (rest g (m-2*k)) A x Z)
    (N : Model a u c δ n (k+2*i) (rest g (m-2*(k+2*i))) P y Y)
    (hs : 2*(k+2*i) ≤ m) {z : ℂ} {v : ℝ} (hz : Good v z) (hv : v < 1) :
    ‖B P z‖ ≤ (2/(1-v)*v^(2*i)) * ‖B A z‖ := by
  have h₀ : 0 < 1-v := by linarith
  have p := (norm_nonneg _).trans hz.2
  have h₁ : 2 ≤ 2/(1-v)*‖remFactor z (m-2*k)‖ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (control hz hv _).1
      (show 0 ≤ 2/(1-v) by positivity))
    rw [div_mul_cancel₀ _ h₀.ne']
  have h₂ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz.2 (2*i))
    ((control hz hv (m-2*(k+2*i))).2.trans h₁) (norm_nonneg _) (by positivity)
  rw [expand N hs hz.1, expand M (by omega) hz.1, pow_add]
  let r := Coupon.coverProduct (Complex.exp z-1) g * largeRoot z^m
  have h := mul_le_mul_of_nonneg_left h₂ (norm_nonneg (r*ratio z^k))
  simp only [norm_mul,norm_pow,r] at h ⊢
  nlinarith only [h]
end
end Coupon.PairedExtension
namespace Coupon.KernelPatch
open Set Metric Filter Real LogConjugate UniformSaddle SaddleArcs ContourAnalytic
open SaddleRelative TubeInterpolation TailTrace TailKernel
open scoped ComplexConjugate
noncomputable section
variable {a b C u c δ ε : ℝ} {n l j r k i m : ℕ} {g h : List ℕ} {A P : List ℝ}
    {x y : Ici a → ℝ} {Z Y : ℂ → ℂ}
theorem coefficient (M : Model a u c δ n j (rest g r) A x Z) (d : ℕ) :
    ExactInterpolation.coeff (B A) d = ((K g j r d / d.factorial:ℝ):ℂ) := by
  refine SeriesCoefficient.coeff_of_extension (entire A) (series g j r) ?_ d
  intro t
  rw [real_product M,TailWords.same_product]
  by_cases h : r = 0
  · simp [Bfun,rest,h,mul_comm]
  · simp [Bfun,rest,h,Coupon.coverProduct]
    ring
theorem real (S : Settings C u c δ ε) (M : Model a u c δ n l g A x Z)
    (P : List ℝ) {t : ℝ} (ht : (t:ℂ) ∈ window a C ε n) :
    (ratio A P n Z t).im = 0 := by
  obtain ⟨z,e⟩ := axis S M ht
  have q : (Complex.exp ∘ Z) (t:ℂ) = (exp z:ℂ) := by
    rw [Function.comp_apply,e,Complex.ofReal_exp]
  have h : conj (ratio A P n Z t) = ratio A P n Z t := by
    rw [ratio,map_div₀,IB_conj (conjugate A) (conjugate P) (entire P).continuous n q,
      IB_conj (conjugate A) (conjugate A) (entire A).continuous n q]
  have e' := congrArg Complex.im h
  rw [Complex.conj_im] at e'
  linarith
theorem grid (S : Settings C u c δ ε) (M : Model a u c δ n k (rest g (m-2*k)) A x Z)
    (N : Model a u c δ n j (rest g (m-2*j)) P y Y)
    (large : constant C u c δ ^ 2 < n) (d : ℕ) (hd : (((d:ℝ)/n:ℝ):ℂ) ∈ window a C ε n) :
    0 < K g k (m-2*k) d ∧ (ratio A P n Z ((d:ℂ)/n)).re =
      K g j (m-2*j) d / K g k (m-2*k) d := by
  obtain ⟨p,_,_,e⟩ := TubeInterpolation.grid S M large _ (entire P) d hd
  rw [coefficient M,Complex.ofReal_re] at p
  rw [coefficient M,coefficient N,← Complex.ofReal_div,div_div_div_cancel_right₀
    (by positivity : (d.factorial:ℝ) ≠ 0),
    Complex.ofReal_div (d:ℝ) n,Complex.ofReal_natCast,Complex.ofReal_natCast] at e
  rw [ratio,e,Complex.ofReal_re]
  exact ⟨(div_pos_iff_of_pos_right (by positivity : 0 < (d.factorial:ℝ))).mp p,rfl⟩
theorem uniform (ha : 1/2 < a) (hb : 0 ≤ b) :
    ∃ v η D : ℝ, 0 < v ∧ v < 1 ∧ 0 < η ∧ 0 < D ∧
    ∀ᶠ n : ℕ in atTop, ∀ (g : List ℕ) (m k i : ℕ),
      SaddleFamily.even g → m%2=0 → 2*(k+2*i) ≤ m → n = m+g.sum →
      ∃ f, fit a b η D v n k m i g f := by
  obtain ⟨u,c,δ,ε,S,H⟩ := choose_settings ha (by norm_num : (0:ℝ)<1)
  obtain ⟨v,η,vp,vu,ep,eu,h⟩ := RootTube.compact a b hb S
  let J := 2/(1-v)
  have jp : 0 < J := div_pos (by norm_num) (by linarith)
  have cp : 0 < cap u := by have := coef_pos S.upos 2; unfold cap; positivity
  refine ⟨v,η,J * (2*cap u*(1+b)),vp,vu,ep,by positivity,?_⟩
  have grow := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [grow.eventually (eventually_ge_atTop (1/(π*c))),
    grow.eventually (eventually_gt_atTop (4 * constant 1 u c δ ^ 2)),
    (tendsto_log_atTop.comp grow).eventually (eventually_ge_atTop b),
    eventually_gt_atTop 0] with n h₁ h₂ h₃ hn
  intro g m k i hg he hs eq
  have valid (j : ℕ) (hj : 2*j ≤ m) :
      ∃ A x Z, Model a u c δ n j (rest g (m-2*j)) A x Z := by
    refine H j _ ?_ n hn (by rw [rest_sum]; omega)
    intro r hr
    unfold rest at hr
    split at hr
    · exact hg r hr
    · rcases List.mem_cons.mp hr with rfl|hr
      · constructor <;> omega
      · exact hg r hr
  obtain ⟨A,x,Z,M⟩ := valid k (by omega)
  obtain ⟨P,y,Y,N⟩ := valid (k+2*i) hs
  have big : b ≤ 1 * log n := by rw [one_mul]; exact h₃
  have large : 4 * constant 1 u c δ ^ 2 < n := h₂
  have lt : constant 1 u c δ ^ 2 < n := by nlinarith [sq_nonneg (constant 1 u c δ)]
  have sub : CompactPatch.patch a b η ⊆ window a 1 ε n := by
    rintro z ⟨j,e,w⟩
    exact ⟨j,e.trans big,ball_subset_ball eu w⟩
  have hol := (holomorphic S M lt _ (entire P)).2.2
  refine ⟨ratio A P n Z,hol.differentiableOn.mono sub,?_,?_,?_⟩
  · rintro z ⟨j,e,w⟩
    have up := h M N big j e z w (J*v^(2*i)) (by positivity)
      (fun _ hz => PairedExtension.compare M N hs hz vu)
    have bound := (IntegralGrowth.uniform S M h₁ large big j e (ball_subset_ball eu w)).2.2.1
    rw [ratio,norm_div,div_eq_mul_inv]
    exact (mul_le_mul up bound (by positivity) (by positivity)).trans_eq (by ring)
  · exact fun t ht => real S M P (sub (CompactPatch.contains ep ht))
  · exact fun d hd => grid S M N lt d (sub (CompactPatch.contains ep hd))
end
end Coupon.KernelPatch
