module
public import ProofLibrary
@[expose] public section
namespace Coupon.Deletion
variable {α : Type}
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
theorem covers_iff [DecidableEq α] (clauses : List (List α)) (w : List α) :
    covers clauses w = true ↔ ∀ C ∈ clauses, ∃ a ∈ C, a ∈ w := by
  simp [covers, List.all_eq_true, List.any_eq_true]
theorem covers_support [DecidableEq α] (clauses : List (List α)) :
    SupportOnly (covers clauses) := by
  intro u v h
  rw [Bool.eq_iff_iff, covers_iff, covers_iff]
  simp only [h]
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
theorem extend_nodup {A : List α} (h : A.Nodup) : (extend A).Nodup := by
  refine List.nodup_cons.mpr ⟨by simp, ?_⟩
  unfold List.Nodup
  rw [List.pairwise_map]
  exact h.imp (by simp)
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
theorem cap (g : List ℕ) (hg : admissible g) (t : ℝ) (ht : 0 < t) :
    exp (-(g.sum:ℝ)*t) * LogSwitch.coverProduct (exp t-1) g ≤ (1-exp (-2*t))^(g.sum/2) := by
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
      (g.sum:ℝ)^d * prob g d * t^d / d.factorial ≤ LogSwitch.coverProduct (exp t-1) g := by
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
namespace Coupon.TailDifference
open TailKernel TailSubsets TailPair Finset Unions Real Filter
noncomputable section
theorem append (y : ℝ) (g a : List ℕ) :
    Coupon.coverProduct y (g++a) = Coupon.coverProduct y g * Coupon.coverProduct y a := by
  induction g with
  | nil => simp [Coupon.coverProduct]
  | cons r g ih => rw [List.cons_append,Coupon.coverProduct,ih,Coupon.coverProduct,mul_assoc]
theorem perm (y : ℝ) {g h : List ℕ} (e : g.Perm h) :
    Coupon.coverProduct y g = Coupon.coverProduct y h := by
  rw [← TailWords.same_product,← TailWords.same_product]
  exact (e.map (LogSwitch.cycle y)).prod_eq
theorem series (g l r : List ℕ) (k : ℕ) (e : r.sum = l.sum)
    (hk : 0 < k) (ek : k%2 = 0) (sk : 2*k ≤ l.sum) (hl : good l k) (hr : good r k)
    (t : ℝ) :
    egf (sum g l r k) t (value g l r t) := by
  let M := Finset.range ((l.sum-2*k)/4+1)
  let a := fun i => diff l r (k+2*i)
  let j := fun i => k+2*i
  let z := fun i => l.sum-2*j i
  have h (i : ℕ) : HasSum
      (fun d => a i * TailSign.sequence g l.sum k d i * t^d / d.factorial)
      (a i * Bfun g (j i) (z i) t) := by
    have ht := TailKernel.series g (j i) (z i) t
    unfold egf at ht
    apply (ht.mul_left (a i)).congr_fun
    intro d
    simp only [TailSign.sequence,← coefficient,j,z]
    ring
  have hs := hasSum_sum (s:=M) (fun i _ => h i)
  have ev : value g l r t =
      ∑ i ∈ M, a i * Bfun g (j i) (z i) t := by
    dsimp only [value]
    rw [real_difference l r k e hk ek sk (fun i p => (hl i p).1) (fun i p => (hr i p).1)
      (fun i p => (hl i p).2) (fun i p => (hr i p).2), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [a,j,z,Bfun]
    ring
  rw [ev]
  apply hs.congr_fun
  intro d
  simp only [sum,Finset.sum_mul,Finset.sum_div,M,a]
theorem unique {U V : ℕ → ℝ} {f : ℝ → ℝ}
    (a : ∀ t, egf U t (f t)) (b : ∀ t, egf V t (f t)) (d : ℕ) : U d = V d := by
  have h (W : ℕ → ℝ) (e : ∀ t, egf W t (f t)) :
      iteratedDeriv d f 0 / d.factorial = W d/d.factorial := by
    exact SeriesCoefficient.taylor (a := fun j => W j/j.factorial) (f := f)
      (fun t => by simpa only [egf,div_mul_eq_mul_div] using e t) d
  exact (div_left_inj₀ (by positivity : (d.factorial:ℝ) ≠ 0)).mp ((h U a).symm.trans (h V b))
theorem actual (A B g l r : List ℕ) (k d : ℕ) (e : r.sum = l.sum)
    (ha : admissible A) (hb : admissible B)
    (pa : A.Perm (g++l)) (pb : B.Perm (g++r))
    (hk : 0 < k) (ek : k%2 = 0) (sk : 2*k ≤ l.sum) (hl : good l k) (hr : good r k) :
    (successes A d:ℝ) - successes B d = sum g l r k d := by
  refine unique (U := fun d => (successes A d : ℝ) - successes B d)
    (f := value g l r) ?_ (series g l r k e hk ek sk hl hr) d
  intro t
  have a := TailWords.series A (Unions.positive A ha) t
  have b := TailWords.series B (Unions.positive B hb) t
  rw [perm _ pa, append] at a
  rw [perm _ pb, append] at b
  unfold egf at *
  simpa only [value,mul_sub,sub_mul,sub_div] using a.sub b
end
end Coupon.TailDifference
namespace Coupon.TailFinish
open TailDifference TailSubsets ProbabilityBridge Unions Filter
noncomputable section
theorem cancel (A B : List ℕ) :
    A.Perm (common A B ++ A.diff B) ∧ B.Perm (common A B ++ B.diff A) := by
  constructor <;> rw [List.perm_iff_count] <;> intro i <;>
    simp only [List.count_append,common,List.count_diff] <;> omega
theorem at_least (g : List ℕ) (k : ℕ) (h : ∀ i ∈ g, k ≤ i) :
    k*g.length ≤ g.sum := by
  induction g with
  | nil => simp
  | cons i g ih =>
    have a := ih fun j hj => h j (by simp [hj])
    have b := h i (by simp)
    rw [List.length_cons,Nat.mul_succ,List.sum_cons]
    omega
theorem lower (A B : List ℕ) (k : ℕ) (ha : admissible A)
    (h : ∀ i < k, A.count i = B.count i) : good (A.diff B) k := by
  intro i hi
  refine ⟨?_,(ha i (List.diff_subset _ _ hi)).1⟩
  by_contra! p
  have w : 0 < (A.diff B).count i := List.count_pos_iff.mpr hi
  rw [List.count_diff,h i p,Nat.sub_self] at w
  omega
theorem size (l r : List ℕ) (k : ℕ) (e : r.sum = l.sum)
    (hk : 0 < k) (hl : good l k) (hr : good r k) (cl : 0 < l.count k) (cr : r.count k = 0) :
    2*k ≤ l.sum := by
  have bound := at_least l k fun i hi => (hl i hi).1
  have big : ∀ i ∈ r, k+1 ≤ i := by
    intro i hi
    have a := (hr i hi).1
    have b : 0 < r.count i := List.count_pos_iff.mpr hi
    by_cases eq : i=k
    · subst i; omega
    · omega
  have t := at_least r (k+1) big
  by_cases h : 2 ≤ l.length
  · have := Nat.mul_le_mul_left k h
    omega
  have hmem := List.count_pos_iff.mp cl
  have le : l.sum = k := by
    match l with
    | [] => simp at hmem
    | [a] => simp at hmem; simp [hmem]
    | _::_::_ => simp at h
  by_cases z : r = []
  · simp [z,le] at e; omega
  · have p : 1 ≤ r.length := List.length_pos_iff.mpr z
    have a := Nat.mul_le_mul_left (k+1) p
    omega
theorem finish :
    ∀ᶠ n : ℕ in atTop, ∀ (A B : List ℕ) (k d : ℕ),
      admissible A → admissible B → A.sum = n → B.sum = n →
      (∀ i < k, A.count i = B.count i) → B.count k < A.count k →
      TailWindow.start n 20 ≤ d → probability B d < probability A d := by
  filter_upwards [dominant, eventually_gt_atTop 0] with n hn np
  intro A B k d ha hb ea eb h c hd
  obtain ⟨pa,pb⟩ := cancel A B
  have a := pa.sum_eq
  have b := pb.sum_eq
  rw [List.sum_append] at a b
  have e : (B.diff A).sum = (A.diff B).sum := by omega
  have hl := lower A B k ha h
  have hr := lower B A k hb fun i hi => (h i hi).symm
  obtain ⟨ek,hk⟩ := ha k (List.count_pos_iff.mp (by omega))
  have cl : 0 < (A.diff B).count k := by rw [List.count_diff]; omega
  have cr : (B.diff A).count k = 0 := by rw [List.count_diff]; omega
  have sk := size _ _ k e (by omega) hl hr cl cr
  have pos := hn (common A B) (A.diff B) (B.diff A) k d (by omega) e hk sk
    (fun i hi => (hl i hi).1) (fun i hi => (hr i hi).1) (by omega) hd
  have win : (successes B d : ℝ) < successes A d := by
    rw [← sub_pos,actual A B _ _ _ k d e ha hb pa pb (by omega) ek sk hl hr]
    exact pos
  rw [probability,probability,(GraphVariation.space B d).2,(GraphVariation.space A d).2,ea,eb]
  exact div_lt_div_of_pos_right win (by positivity)
theorem equal {A B : List ℕ} (ha : admissible A) (hb : admissible B)
    (h : ∀ i, A.count i = B.count i) (d : ℕ) : probability A d = probability B d := by
  have p := List.perm_iff_count.mpr h
  have e : (successes A d:ℝ) = successes B d := by
    refine unique (U := fun s => (successes A s : ℝ)) (V := fun s => (successes B s : ℝ))
      (f := fun t => Coupon.coverProduct (Real.exp t-1) B) ?_ ?_ d
    · intro t
      rw [← perm _ p]
      exact TailWords.series A (Unions.positive A ha) t
    · exact TailWords.series B (Unions.positive B hb)
  rw [probability,probability,e,(GraphVariation.space B d).2,(GraphVariation.space A d).2,p.sum_eq]
theorem direction :
    ∀ᶠ n : ℕ in atTop, ∀ (A B : List ℕ),
      admissible A → admissible B → A.sum = n → B.sum = n →
      (∀ d : ℕ, probability A d = probability B d) ∨
      ∃ k : ℕ, (∀ i < k, A.count i = B.count i) ∧ A.count k ≠ B.count k ∧
        ∀ d : ℕ, TailWindow.start n 20 ≤ d →
        ((B.count k < A.count k ∧ probability B d < probability A d) ∨
         (A.count k < B.count k ∧ probability A d < probability B d)) := by
  filter_upwards [finish] with n hn
  intro A B ha hb ea eb
  by_cases h : ∀ i, A.count i = B.count i
  · exact .inl (equal ha hb h)
  push Not at h
  let k := Nat.find h
  have w : A.count k ≠ B.count k := Nat.find_spec h
  have m : ∀ i < k, A.count i = B.count i := fun i hi => not_not.mp (Nat.find_min h hi)
  refine .inr ⟨k,m,w,?_⟩
  intro d hd
  rcases lt_or_gt_of_ne w with c|c
  · exact .inr ⟨c,hn B A k d hb ha eb ea (fun i hi => (m i hi).symm) c hd⟩
  · exact .inl ⟨c,hn A B k d ha hb ea eb m c hd⟩
end
end Coupon.TailFinish
namespace Coupon.SubsetMass
open Finset Real TailSubsets
noncomputable section
theorem shift (g : List ℕ) (r q : ℕ) (w : ℝ) :
    partialSum (r::g) w q = partialSum g w q + w^r * partialSum g w (q-r) := by
  unfold partialSum
  simp_rw [TailSubsets.cons, Nat.cast_add,add_mul]
  rw [sum_add_distrib]
  congr 1
  by_cases le : r ≤ q
  · nth_rw 1 [← Nat.add_sub_of_le le]
    rw [sum_range_add]
    have z : (∑ j ∈ range r, ((if r ≤ j then choices g (j-r) else 0 : ℕ):ℝ) * w^j) = 0 := by
      exact sum_eq_zero (fun j hj => by rw [ite_eq_right (not_le.mpr (mem_range.mp hj))]; simp)
    rw [z, zero_add, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left,pow_add]
    ring
  · rw [Nat.sub_eq_zero_of_le (by omega), range_zero, sum_empty,mul_zero]
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [ite_eq_right (by omega)]
    simp
theorem bound (g : List ℕ) (q k : ℕ) (hg : ∀ r ∈ g, k ≤ r) {w : ℝ}
    (hp : 0 < w) (hw : w ≤ 1) :
    partialSum g w q ≤ (1+w^k)^g.length := by
  induction g generalizing q with
  | nil =>
    cases q with
    | zero => simp [partialSum]
    | succ q => simp [partialSum,nil]
  | cons r g ih =>
    have hl := hg r (by simp)
    have h (i : ℕ) (hi : i ∈ g) := hg i (by simp [hi])
    rw [shift,List.length_cons,pow_succ']
    have p := pow_le_pow_of_le_one hp.le hw hl
    have n : 0 ≤ partialSum g w (q-r) := sum_nonneg fun i _ => by positivity
    have t := mul_le_mul p (ih (q-r) h) n (pow_nonneg hp.le _)
    linarith [ih q h]
theorem image (g : List ℕ) (s : Finset ℕ) (k q : ℕ) (hk : 0 < k)
    (hq : 0 < q) (hs : ∀ i ∈ s, k+2*i < q) (hg : ∀ r ∈ g, k ≤ r) {w : ℝ} (hp : 0 < w) :
    1 + w^k * (∑ i ∈ s, (choices g (k+2*i):ℝ) * w^(2*i)) ≤ partialSum g w q := by
  let b (j : ℕ) := (choices g j:ℝ) * w^j
  let t := s.image (fun i => k+2*i)
  have hn : 0 ∉ t := by
    intro h
    obtain ⟨i,_,e⟩ := mem_image.mp h
    omega
  have h₀ : b 0 = 1 := by
    simp only [b, TailSubsets.empty g (fun r hr => hk.trans_le (hg r hr)), Nat.cast_one,
      pow_zero, mul_one]
  have e : ∑ j ∈ insert 0 t, b j =
      1 + w^k * (∑ i ∈ s, (choices g (k+2*i):ℝ) * w^(2*i)) := by
    rw [sum_insert hn,h₀,mul_sum]
    congr 1
    unfold t
    rw [sum_image (by intro i _ j _ he; dsimp at he; omega)]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [b]
    rw [pow_add]
    ring
  rw [← e]
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj
    rw [mem_range]
    rcases mem_insert.mp hj with rfl | hj
    · omega
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact hs i hi
  · intro j _ _
    dsimp only [b]
    positivity
theorem one_side (g : List ℕ) (p k n : ℕ) (hk : 0 < k)
    (hg : ∀ r ∈ g, k ≤ r) (hn : g.length ≤ n) {w : ℝ}
    (hp : 0 < w) (hw : w ≤ 1) :
    w^k * (∑ i ∈ range p, (choices g (k+2*i):ℝ) * w^(2*i)) ≤ exp (n*w^k)-1 := by
  have hi := image g (range p) k (k+2*p+1) hk (by omega)
    (fun i h => by have := mem_range.mp h; omega) hg hp
  have b := hi.trans (bound g _ k hg hp hw)
  have h : (1+w^k)^g.length ≤ exp (n*w^k) := by
    calc
      _ ≤ (exp (w^k))^g.length := pow_le_pow_left₀ (by positivity)
        (by linarith [add_one_le_exp (w^k)]) _
      _ ≤ _ := by
        rw [← exp_natCast_mul]
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity))
  linarith
theorem both (l r : List ℕ) (p k n : ℕ) (hk : 0 < k)
    (hl : ∀ i ∈ l, k ≤ i) (hr : ∀ i ∈ r, k ≤ i)
    (h₁ : l.length ≤ n) (h₂ : r.length ≤ n) {w : ℝ}
    (hp : 0 < w) (hw : w ≤ 1) :
    (∑ i ∈ range p, |diff l r (k+2*i)| * w^(2*i)) ≤ 2*(exp (n*w^k)-1)/w^k := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  have b : (∑ i ∈ range p, |diff l r (k+2*i)| * w^(2*i)) ≤
      ∑ i ∈ range p, ((choices l (k+2*i):ℝ)*w^(2*i) + (choices r (k+2*i):ℝ)*w^(2*i)) := by
    apply sum_le_sum
    intro i _
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold diff
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg _)])
  rw [sum_add_distrib] at b
  apply (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ w^k)).trans
  rw [mul_add,two_mul]
  exact add_le_add (one_side l p k n hk hl h₁ hp hw) (one_side r p k n hk hr h₂ hp hw)
theorem linear (l r : List ℕ) (p k n : ℕ) (hk : 0 < k)
    (hl : ∀ i ∈ l, k ≤ i) (hr : ∀ i ∈ r, k ≤ i)
    (h₁ : l.length ≤ n) (h₂ : r.length ≤ n) {w : ℝ}
    (hp : 0 < w) (hw : w ≤ 1) (hs : (n:ℝ)*w^k ≤ 1) :
    (∑ i ∈ range p, |diff l r (k+2*i)| * w^(2*i)) ≤ 2 * exp 1 * n := by
  apply (both l r p k n hk hl hr h₁ h₂ hp hw).trans
  let x := (n:ℝ)*w^k
  have h₃ : exp x - 1 ≤ x * exp 1 := by
    have v := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
    rw [← exp_add, neg_add_cancel, exp_zero] at v
    have b : 0 ≤ x := by unfold x; positivity
    have u := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show x ≤ 1 from hs)) b
    linarith
  rw [div_le_iff₀ (by positivity)]
  dsimp only [x] at h₃
  linarith
theorem length_scale {v : ℝ} (hp : 0 < v) (hv : v < 1)
    {n k : ℕ} (hn : 0 < n) (hl : log n / (-log v) ≤ k)
    {w : ℝ} (hw : 0 < w) (hle : w ≤ v) :
    (n:ℝ)*w^k ≤ 1 := by
  have e := (div_le_iff₀ (neg_pos.mpr (log_neg hp hv))).mp hl
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hle k) p.le).trans
  have h := exp_le_exp.mpr (show log n + (k:ℝ)*log v ≤ 0 by linarith)
  rwa [exp_add,exp_natCast_mul,exp_log hp,exp_log p,exp_zero] at h
end
end Coupon.SubsetMass
namespace Coupon.LongBounds
open Real Filter LogSwitch ContrastField TailKernel TailTrace WindowMass
noncomputable section
theorem parameter {t : ℝ} (ht : log 13 ≤ t) :
    let y := exp t-1
    0 < y ∧ ∃ w : ℝ, 0 < w ∧ w ≤ 1/8 ∧ V y = -w * U y ∧ y = U y^2*w := by
  have hp : 13 ≤ exp t := by simpa only [exp_log (by norm_num : (0:ℝ)<13)] using exp_le_exp.mpr ht
  let y := exp t-1
  have hy : 12 ≤ y := by dsimp [y]; linarith
  have p : 0 < y := by linarith
  obtain ⟨a,b,_⟩ := root_bounds p
  obtain ⟨s,e,_⟩ := root_relations p
  have h : y ≤ U y := by linarith
  refine ⟨p,y/U y^2,by positivity,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · change V y = -(y/U y^2) * U y
    field_simp
    linarith
  · change y = U y^2*(y/U y^2)
    field_simp
theorem normalized (g : List ℕ) (m j : ℕ) (hs : 2*j ≤ m) (he : m%2 = 0)
    {w t : ℝ} (hy : 0 < exp t-1) (hv : V (exp t-1) = -w * U (exp t-1))
    (hu : exp t-1 = U (exp t-1)^2*w) :
    Bfun g j (m-2*j) t =
    (Coupon.coverProduct (exp t-1) g * U (exp t-1)^m) * w^j * extra w (m-2*j) := by
  have h := base_eq g m j hs he hy hv hu
  simp only [ContrastField.base,TailWords.same_product,TailWords.same_cycle] at h
  exact h
theorem local_bound (g : List ℕ) (m k i : ℕ) (hs : 2*(k+2*i) ≤ m) (he : m%2=0)
    (hg : ∀ j ∈ g, j%2=0) {w t : ℝ} (hy : 0 < exp t-1)
    (hp : 0 < w) (hw : w ≤ 1) (hv : V (exp t-1) = -w * U (exp t-1))
    (hu : exp t-1 = U (exp t-1)^2*w) :
    Bfun g (k+2*i) (m-2*(k+2*i)) t ≤
      w^(2*i) * (2 * Bfun g k (m-2*k) t) := by
  have p := scale hy hp.le hv g hg m
  rw [TailWords.same_product] at p
  have e (d : ℕ) : 1 ≤ extra w d ∧ extra w d ≤ 2 := by
    unfold extra
    split
    · norm_num
    · have a := pow_le_one₀ hp.le hw (n:=d)
      have b := pow_nonneg hp.le d
      constructor <;> linarith
  rw [normalized g m (k+2*i) hs he hy hv hu, normalized g m k (by omega) he hy hv hu,pow_add]
  have q : extra w (m-2*(k+2*i)) ≤ 2*extra w (m-2*k) :=
    (e _).2.trans (by linarith [(e (m-2*k)).1])
  exact (mul_le_mul_of_nonneg_left q (by positivity)).trans_eq (by ring)
theorem total (n k : ℕ) (g l r : List ℕ) (hg : ∀ i ∈ g, i%2=0)
    (hl : ∀ i ∈ l, k ≤ i) (hr : ∀ i ∈ r, k ≤ i)
    (h₁ : l.length ≤ n) (h₂ : r.length ≤ n)
    (hn : 0 < n) (hk : 0 < k) (hs : 2*k ≤ l.sum) (he : l.sum%2=0)
    {t : ℝ} (ht : log 13 ≤ t) (hL : log n / (-log (1/8)) ≤ k) :
    (∑ i ∈ Finset.range ((l.sum-2*k)/4+1),
      |TailSubsets.diff l r (k+2*i)| * Bfun g (k+2*i) (l.sum-2*(k+2*i)) t) ≤
    4 * exp 1 * n * Bfun g k (l.sum-2*k) t := by
  obtain ⟨hy,w,hp,hw,hv,hu⟩ := parameter ht
  have h := SubsetMass.length_scale (by norm_num : (0:ℝ)<1/8) (by norm_num) hn hL hp hw
  have q := SubsetMass.linear l r ((l.sum-2*k)/4+1) k n hk hl hr h₁ h₂ hp
    (by linarith) h
  have tp : 0 < t := (log_pos (by norm_num : (1:ℝ) < 13)).trans_le ht
  have bp := TiltBounds.positive g k (l.sum-2*k) tp
  have u := mul_le_mul_of_nonneg_right q
    (by positivity : 0 ≤ 2*Bfun g k (l.sum-2*k) t)
  rw [Finset.sum_mul] at u
  apply le_trans _ (u.trans_eq (by ring))
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_assoc]
  have hi' := Finset.mem_range.mp hi
  exact mul_le_mul_of_nonneg_left (local_bound g l.sum k i (by omega) he hg hy hp
    (by linarith) hv hu) (abs_nonneg _)
end
end Coupon.LongBounds
namespace Coupon.LongCut
open Real Finset TailTrace TailKernel WindowMass WindowRatios TailSubsets
noncomputable section
theorem expand (n p : ℕ) (U : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (t : ℝ) :
    cut n (fun d => ∑ i ∈ range p, a i * U i d) t =
      ∑ i ∈ range p, a i * cut n (U i) t := by
  unfold cut term
  simp_rw [sum_mul,Finset.sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro d _
  ring
theorem signed (n p : ℕ) (U : ℕ → ℕ → ℝ) (a E : ℕ → ℝ) (t : ℝ)
    (h : ∀ i ∈ range p, 0 ≤ E i - cut n (U i) t ∧ E i - cut n (U i) t ≤ loss n * E i) :
    |(∑ i ∈ range p, a i * E i) - cut n (fun d => ∑ i ∈ range p, a i * U i d) t| ≤
      loss n * (∑ i ∈ range p, |a i| * E i) := by
  rw [expand,← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (h i hi).1,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i hi).2 (abs_nonneg _)
theorem difference (n k : ℕ) (g l r : List ℕ) (hg : ∀ i ∈ g, i%2=0)
    (hl : TailDifference.good l k) (hr : TailDifference.good r k)
    (h₁ : l.length ≤ n) (h₂ : r.length ≤ n)
    (hn : 0 < n) (hk : 0 < k) (hs : 2*k ≤ l.sum) (he : l.sum%2=0)
    (eq : n = l.sum+g.sum) (eq' : r.sum=l.sum) (ek : k%2=0)
    {t : ℝ} (ht : log 13 ≤ t) (ht' : t ≤ log 33) (hL : log n / (-log (1/8)) ≤ k) :
    |TailDifference.value g l r t - cut n (TailDifference.sum g l r k) t| ≤
      loss n * (4 * exp 1 * n * Bfun g k (l.sum-2*k) t) := by
  let j (i : ℕ) := k+2*i
  let z (i : ℕ) := l.sum-2*j i
  let a (i : ℕ) := diff l r (j i)
  let M := (l.sum-2*k)/4+1
  let U (i : ℕ) := K g (j i) (z i)
  let E (i : ℕ) := Bfun g (j i) (z i) t
  have ev : TailDifference.value g l r t = ∑ i ∈ range M, a i * E i := by
    dsimp only [TailDifference.value]
    rw [TailPair.real_difference l r k eq' hk ek hs (fun i hi => (hl i hi).1)
      (fun i hi => (hr i hi).1) (fun i hi => (hl i hi).2) (fun i hi => (hr i hi).2), mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp only [E,a,z,j,Bfun]
    ring
  have ec : TailDifference.sum g l r k = fun d => ∑ i ∈ range M, a i * U i d := by
    funext d
    simp only [TailDifference.sum,TailSign.sequence,TailKernel.coefficient,M,a,U,z,j]
  rw [ev,ec]
  apply (signed n M U a E t ?_).trans
  · exact mul_le_mul_of_nonneg_left
      (LongBounds.total n k g l r hg (fun i hi => (hl i hi).1)
        (fun i hi => (hr i hi).1) h₁ h₂ hn hk hs he ht hL) (by unfold loss; positivity)
  intro i hi
  have h := mem_range.mp hi
  dsimp only [M] at h
  exact WindowMass.kernel g (j i) (z i) n (by unfold z j; omega) ht ht'
theorem extract (n : ℕ) (W Z : ℕ → ℝ) (t A B δ ε : ℝ) (ht : 0 < t)
    (hb : 0 < B) (hd : 0 ≤ δ) (hz : ∀ d ∈ grid n, 0 < Z d) (hu : cut n Z t ≤ B)
    (he : |A - cut n W t| ≤ ε * B) (h : δ + ε < |A|/B) :
    ∃ d ∈ grid n, δ ≤ |W d|/Z d := by
  by_contra! H
  have le : |cut n W t| ≤ δ * cut n Z t := by
    rw [cut,cut,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun d h₁ => ?_
    have q := (div_lt_iff₀ (hz d h₁)).mp (H d h₁)
    rw [term,term,abs_div,abs_mul,abs_of_pos (by positivity : 0 < t^d),
      abs_of_pos (by positivity : 0 < (d.factorial:ℝ)),← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right q.le (by positivity)) (by positivity)
  have ll := le.trans (mul_le_mul_of_nonneg_left hu hd)
  have v := (lt_div_iff₀ hb).mp h
  have u : |A| ≤ |A-cut n W t| + |cut n W t| := by
    simpa only [sub_add_cancel] using abs_add_le (A-cut n W t) (cut n W t)
  nlinarith
theorem slack :
    ∀ᶠ n : ℕ in Filter.atTop,
    1/(n:ℝ)^11 + loss n * (4*exp 1*n) < 1/(2*(n:ℝ)^10) := by
  have hp : 0 < 1/(16*exp 1) := by positivity
  filter_upwards [small 11 hp, Filter.eventually_ge_atTop 8] with n h hn
  have np : (8:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  rw [Real.rpow_neg p.le, show (11:ℝ) = (11:ℕ) by norm_num,Real.rpow_natCast] at h
  apply lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ 4*exp 1*n)))
  field_simp
  linarith
end
end Coupon.LongCut
namespace Coupon.LongSignal
open Filter Real TailTrace TailKernel WindowMass Unions
noncomputable section
theorem enough (A B : List ℕ) (k : ℕ) (hk : 0 < k) (h : A.count k ≠ B.count k)
    (ha : TailDifference.good (A.diff B) k) (hb : TailDifference.good (B.diff A) k)
    (e : (B.diff A).sum=(A.diff B).sum) : 2*k ≤ (A.diff B).sum := by
  rcases lt_or_gt_of_ne h with l | l
  · rw [← e]
    exact TailFinish.size _ _ k e.symm hk hb ha (by rw [List.count_diff]; omega)
      (by rw [List.count_diff]; omega)
  · exact TailFinish.size _ _ k e hk ha hb (by rw [List.count_diff]; omega)
      (by rw [List.count_diff]; omega)
theorem even_index (A B : List ℕ) (k : ℕ) (ha : admissible A) (hb : admissible B)
    (h : A.count k ≠ B.count k) : k%2=0 := by
  rcases lt_or_gt_of_ne h with l | l
  · exact (hb k (List.count_pos_iff.mp (by omega))).1
  · exact (ha k (List.count_pos_iff.mp (by omega))).1
theorem long :
    ∀ᶠ n : ℕ in atTop, ∀ (A B : List ℕ) (k : ℕ), admissible A → admissible B →
      A.sum = n → B.sum = n → 0 < k → log n / (-log (1/8)) ≤ k →
      (∀ i < k, A.count i = B.count i) → A.count k ≠ B.count k →
      ∃ d ∈ grid n,
        let C := K (ContrastLists.common A B) k ((A.diff B).sum-2*k) d
        0 < C ∧ 1/(n:ℝ)^11 ≤ |(successes A d : ℝ) - successes B d| / C := by
  filter_upwards [LongCut.slack,eventually_ge_atTop 8] with n hδ hn
  intro A B k ha hb ea eb hk hL hc hne
  have np : 0 < n := by omega
  let g := ContrastLists.common A B
  let l := A.diff B
  let r := B.diff A
  obtain ⟨pa,pb⟩ := ContrastLists.split A B
  have hg (i : ℕ) (hi : i ∈ g) := (ha i (List.diff_subset _ _ hi)).1
  have hl := TailFinish.lower A B k ha hc
  have hr := TailFinish.lower B A k hb (fun i hi => (hc i hi).symm)
  have e₁ : n = l.sum + g.sum := by
    rw [← ea,pa.sum_eq,List.sum_append,add_comm]
  have e₂ : r.sum = l.sum := by
    have x : n = r.sum+g.sum := by rw [← eb,pb.sum_eq,List.sum_append,add_comm]
    omega
  have hs := enough A B k hk hne hl hr e₂
  have ek := even_index A B k ha hb hne
  have a := ContrastLists.length_bound l k hl
  have b := ContrastLists.length_bound r k hr
  have h₁ : l.length ≤ n := (Nat.le_mul_of_pos_left _ hk).trans (a.1.trans (by omega))
  have h₂ : r.length ≤ n := (Nat.le_mul_of_pos_left _ hk).trans (b.1.trans (by omega))
  obtain ⟨t,ht,ht',_,_,_,_,bd⟩ :=
    ContrastLists.detect hn hk A B (fun i hi => (ha i hi).1) (fun i hi => (hb i hi).1)
      ea eb hc hne
  let q := l.sum-2*k
  have eq : n = 2*k+q+g.sum := by
    change 2*k ≤ l.sum at hs
    unfold q
    omega
  have te : 0 < t := (log_pos (by norm_num : (1:ℝ)<13)).trans_le ht
  have v : 1/(2*(n:ℝ)^10) ≤ |TailDifference.value g l r t| / Bfun g k q t := by
    simp only [ContrastField.base,TailWords.same_product,TailWords.same_cycle] at bd
    rw [TailDifference.perm _ pa,TailDifference.perm _ pb,TailDifference.append,
      TailDifference.append, ← mul_sub] at bd
    exact bd
  have eq' : q%2=0 := by unfold q; omega
  have pos (d : ℕ) (hd : d ∈ grid n) := WindowPositive.in_grid g k q n d
    (by omega) eq hg eq' hd
  have herr := LongCut.difference n k g l r hg hl hr h₁ h₂ np hk hs a.2 e₁ e₂ ek ht ht' hL
  have he : |TailDifference.value g l r t - cut n (TailDifference.sum g l r k) t| ≤
      WindowRatios.loss n * (4 * exp 1 * n) * Bfun g k q t := herr.trans_eq (mul_assoc _ _ _).symm
  obtain ⟨d,hd,u⟩ := LongCut.extract n (TailDifference.sum g l r k) (K g k q) t
    _ _ (1/(n:ℝ)^11) _ te (TiltBounds.positive g k q te) (by positivity) pos
    (sub_nonneg.mp (WindowMass.kernel g k q n eq ht ht').1) he (hδ.trans_le v)
  refine ⟨d,hd,pos d hd,?_⟩
  rw [TailDifference.actual A B g l r k d e₂ ha hb pa pb hk ek hs hl hr]
  exact u
end
end Coupon.LongSignal
namespace Coupon.ChebRows
open Real Finset
noncomputable section
variable {i n : ℕ} (A D E : ℤ)
theorem outside (h : n < i) : row A D E n i = 0 := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero => simp [row,show i ≠ 0 by omega]
  | one => simp [row,show i ≠ 0 by omega,show i ≠ 1 by omega]
  | more n h0 h1 =>
    cases i with
    | zero => omega
    | succ i =>
      simp only [row,shift]
      rw [h1 (by omega),h1 (by omega),h0 (by omega)]
      ring
theorem move (b : ℕ → ℤ) (n : ℕ) (x : ℝ) :
    val (shift b) (n+1) x = x * val b n x := by
  unfold val
  rw [sum_range_succ',mul_sum]
  simp only [shift, Int.cast_zero,zero_mul,add_zero]
  apply sum_congr rfl
  intro j _
  rw [pow_succ]
  ring
theorem more (b : ℕ → ℤ) (n : ℕ) (x : ℝ) (z : b (n+1) = 0) :
    val b (n+1) x = val b n x := by simp [val,sum_range_succ _ (n+1),z]
theorem recurrence (n : ℕ) (x : ℝ) :
    val (row A D E (n+2)) (n+2) x =
      2*((A:ℝ)*x+D)*val (row A D E (n+1)) (n+1) x - (E:ℝ)^2 * val (row A D E n) n x := by
  have f : val (row A D E (n+2)) (n+2) x =
      2*((A:ℝ)*val (shift (row A D E (n+1))) (n+2) x + (D:ℝ)*val (row A D E (n+1)) (n+2) x)
        - (E:ℝ)^2 * val (row A D E n) (n+2) x := by
    unfold val
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [row]
    push_cast
    ring
  rw [f,move,more _ (n+1) x (outside A D E (by omega)),
    more _ (n+1) x (outside A D E (by omega)),more (row A D E n) n x (outside A D E (by omega))]
  ring
theorem cosine (n : ℕ) {x θ : ℝ} (h : (A:ℝ)*x+D = (E:ℝ)*cos θ) :
    val (row A D E n) n x = (E:ℝ)^n * cos (n*θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [val,row]
  | one => simpa [val,row,sum_range_succ,add_comm] using h
  | more n h0 h1 =>
    have cs : cos (((n:ℝ)+2)*θ) = 2*cos θ*cos (((n:ℝ)+1)*θ)-cos (n*θ) := by
      rw [show ((n:ℝ)+2)*θ = (n*θ+θ)+θ by ring,
          show ((n:ℝ)+1)*θ = n*θ+θ by ring,cos_add,sin_add,cos_add]
      linear_combination -(cos (n*θ)) * (Real.sin_sq_add_cos_sq θ)
    rw [recurrence, h0,h1,h]
    push_cast
    rw [cs,pow_succ,pow_add]
    ring
theorem shift_mass (b : ℕ → ℤ) (n : ℕ) : mass (shift b) (n+1) = mass b n := by
  unfold mass
  rw [sum_range_succ']
  simp [shift]
theorem extra (b : ℕ → ℤ) (n : ℕ) (z : b (n+1) = 0) : mass b (n+1) = mass b n := by
  simp [mass,sum_range_succ _ (n+1),z]
theorem cost (n : ℕ) :
    mass (row A D E (n+2)) (n+2) ≤
      2*(|(A:ℝ)|+|(D:ℝ)|)*mass (row A D E (n+1)) (n+1)
        + (E:ℝ)^2*mass (row A D E n) n := by
  have f : mass (row A D E (n+2)) (n+2) ≤
      2*(|(A:ℝ)| * mass (shift (row A D E (n+1))) (n+2)
        + |(D:ℝ)| * mass (row A D E (n+1)) (n+2))
        + (E:ℝ)^2 * mass (row A D E n) (n+2) := by
    unfold mass
    simp only [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [row]
    push_cast
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul (↑E^2:ℝ),abs_of_nonneg (sq_nonneg (E:ℝ))]
    refine add_le_add_left ?_ _
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [abs_mul] using abs_add_le ((A:ℝ)*(shift (row A D E (n+1)) i:ℝ))
      ((D:ℝ)*(row A D E (n+1) i:ℝ))
  rw [shift_mass,extra (row A D E (n+1)) (n+1) (outside A D E (by omega)),
    extra (row A D E n) (n+1) (outside A D E (by omega)),
    extra (row A D E n) n (outside A D E (by omega))] at f
  linarith
theorem growth : ∃ L : ℝ, 1 < L ∧ ∀ n, mass (row A D E n) n ≤ L^n := by
  let L := 2*(|(A:ℝ)|+|(D:ℝ)|)+(E:ℝ)^2+2
  have l : 1 < L := by unfold L; linarith [abs_nonneg (A:ℝ),abs_nonneg (D:ℝ),sq_nonneg (E:ℝ)]
  refine ⟨L,l,?_⟩
  intro j
  induction j using Nat.twoStepInduction with
  | zero => simp [mass,row]
  | one =>
    simp [mass,row,sum_range_succ]
    unfold L
    linarith [abs_nonneg (A:ℝ),abs_nonneg (D:ℝ),sq_nonneg (E:ℝ)]
  | more n h0 h1 =>
    apply (cost A D E n).trans
    have q := h0.trans (pow_le_pow_right₀ l.le (show n ≤ n+1 by omega))
    apply (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
      (mul_le_mul_of_nonneg_left q (sq_nonneg (E:ℝ)))).trans
    rw [← add_mul,pow_succ _ (n+1),mul_comm (L^(n+1))]
    exact mul_le_mul_of_nonneg_right (by unfold L; linarith) (pow_nonneg (zero_le_one.trans l.le) _)
end
end Coupon.ChebRows
namespace Coupon.ChebNodes
open Real Set ChebRows
noncomputable section
theorem interval {x y : ℝ} (lt : x < y) :
    ∃ A D : ℤ, 0 < A ∧ x < cut A D (-1) ∧ cut A D 1 < y := by
  obtain ⟨m,l⟩ := exists_nat_gt (4/(y-x))
  have t : 0 < (m:ℝ) := lt_trans (by positivity) l
  have g := (div_lt_iff₀ (sub_pos.mpr lt)).mp l
  let i := ⌊(m:ℝ)*x⌋
  have a : (i:ℝ) ≤ m*x := Int.floor_le _
  have b : (m:ℝ)*x < i+1 := Int.lt_floor_add_one _
  refine ⟨m,-(i+2),by exact_mod_cast t,?_,?_⟩
  · unfold cut
    push_cast
    rw [lt_div_iff₀ t]
    linarith
  · unfold cut
    push_cast
    rw [div_lt_iff₀ t]
    linarith
variable {A : ℤ} (D : ℤ) {r j k : ℕ}
theorem increasing (p : 0 < A) : StrictMono (cut A D) :=
  fun _ _ lt => div_lt_div_of_pos_right (sub_lt_sub_right lt _) (by exact_mod_cast p)
theorem inside (p : 0 < A) (r j : ℕ) :
    node A D r j ∈ Icc (cut A D (-1)) (cut A D 1) :=
  ⟨(increasing D p).monotone (neg_one_le_cos _),(increasing D p).monotone (cos_le_one _)⟩
theorem order (p : 0 < A) (lt : j < k) (l : k ≤ r) : node A D r k < node A D r j := by
  have z : 0 < r := by omega
  have a : 0 < (r:ℝ) := by positivity
  have b : (j:ℝ)*π/r < k*π/r := div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (by exact_mod_cast lt) pi_pos) a
  have c : (k:ℝ)*π/r ≤ π := by
    rw [div_le_iff₀ a,mul_comm π]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast l) pi_pos.le
  exact increasing D p (strictAntiOn_cos ⟨by positivity,b.le.trans c⟩ ⟨by positivity,c⟩ b)
theorem peak (p : 0 < A) (l : 0 < r) (j : ℕ) :
    val (ChebRows.row A D 1 r) r (node A D r j) = (-1:ℝ)^j := by
  have pos : 0 < (A:ℝ) := by exact_mod_cast p
  have e : (A:ℝ)*node A D r j + D = ((1:ℤ):ℝ)*cos ((j:ℝ)*π/r) := by
    unfold node cut
    push_cast
    field_simp
    ring
  rw [cosine A D 1 r e,Int.cast_one,one_pow,one_mul,
    mul_div_cancel₀ _ (show (r:ℝ) ≠ 0 by positivity),cos_nat_mul_pi]
end
end Coupon.ChebNodes
namespace Coupon.ChebGraphs
open Real Finset ChebRows ChebNodes LogSwitch
noncomputable section
theorem width_exact (b : ℕ → ℤ) (i : ℕ) : width (pair b) i = (b i).natAbs := by
  have hi : high (pair b) i ∈ (univ.image fun s => pair b s i) := max'_mem _ _
  have lo : low (pair b) i ∈ (univ.image fun s => pair b s i) := min'_mem _ _
  obtain ⟨s,_,e⟩ := mem_image.mp hi
  obtain ⟨t,_,f⟩ := mem_image.mp lo
  have u := between (pair b) true i
  have v := between (pair b) false i
  unfold width
  cases s <;> cases t <;> simp only [pair,Bool.false_eq_true,ite_false,ite_true] at e f u v ⊢ <;> omega
theorem volume (b : ℕ → ℤ) (r K : ℕ) :
    ((∑ i ∈ range (r+1), (8*(K+i)+4)*width (pair b) i : ℕ):ℝ) ≤
      (8*((K:ℝ)+r)+4)*mass b r := by
  rw [Nat.cast_sum,mass,mul_sum]
  apply sum_le_sum
  intro i hi
  have h : (i:ℝ) ≤ r := by exact_mod_cast (show i ≤ r from Nat.le_of_lt_succ (mem_range.mp hi))
  rw [width_exact,Nat.cast_mul, ← Int.cast_natCast (b i).natAbs,Int.natCast_natAbs,Int.cast_abs]
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
theorem build (b : ℕ → ℤ) (r : ℕ) {K h : ℕ} (hk : h ≤ K) :
    ∃ G H : List ℕ, Legal h G ∧ Legal h H ∧ G.sum = H.sum ∧ G.length = H.length ∧
      (G.sum:ℝ) ≤ (8*((K:ℝ)+r)+4)*mass b r ∧
      ∀ y : ℝ, 0 < y →
      |gap G H y - 2*(1-X y)*X y^K * val b r (X y)| ≤ 4*X y^(2*K) * mass b r := by
  obtain ⟨W,v,u⟩ := lemma5 (pair b) K h r hk
  refine ⟨W true,W false,(v true).1,(v false).1,
    (v true).2.1.trans (v false).2.1.symm,(v true).2.2.trans (v false).2.2.symm,?_,?_⟩
  · rw [(v true).2.1]
    exact volume b r K
  · intro y hy
    simpa [gap,poly,pair,ChebRows.val,distance,mass] using u y hy true false
theorem signal {x l u M z : ℝ} {K : ℕ} (j : ℕ) (pl : 0 < l) (lx : l ≤ x)
    (xu : x ≤ u) (hu : u < 1) (pm : 0 ≤ M) (budget : 4*u^K*M ≤ 1-u)
    (e : |z - 2*(1-x)*x^K * (-1:ℝ)^j| ≤ 4*x^(2*K) * M) :
    (1-u)*l^K ≤ (-1:ℝ)^j*z := by
  have xp : 0 < x := pl.trans_le lx
  have xk : 0 < x^K := by positivity
  have t : 4*x^K*M ≤ 1-u :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ xp.le xu K) (by norm_num)) pm).trans budget
  have q : |(-1:ℝ)^j*z - 2*(1-x)*x^K| ≤ (1-u)*x^K := by
    have sq : (-1:ℝ)^j * (-1:ℝ)^j = 1 := by rw [← mul_pow];simp
    rw [show (-1:ℝ)^j*z - 2*(1-x)*x^K =
        (-1:ℝ)^j*(z-2*(1-x)*x^K*(-1:ℝ)^j) by
          linear_combination (2*(1-x)*x^K)*sq,
        abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    rw [two_mul K,pow_add] at e
    exact e.trans (by linarith [mul_le_mul_of_nonneg_right t xk.le])
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pl.le lx K) (sub_nonneg.mpr hu.le)
  linarith [(abs_le.mp q).1,mul_le_mul_of_nonneg_right xu xk.le]
theorem choose_cost {L u : ℝ} (h : ℕ) (hl : 1 < L) (hu : 0 < u) (lt : u < 1) :
    ∃ C ≥ h, ∀ r : ℕ, 0 < r → 4*u^(C*r)*L^r ≤ 1-u := by
  have lp : 0 < L := zero_lt_one.trans hl
  obtain ⟨m,t⟩ := exists_pow_lt_of_lt_one
    (show 0 < (1-u)/(4*L) by exact div_pos (sub_pos.mpr lt) (by positivity)) lt
  let C := max h m
  have e := (lt_div_iff₀ (by positivity : 0 < 4*L)).mp
    ((pow_le_pow_of_le_one hu.le lt.le (le_max_right h m)).trans_lt t)
  have a : u^C*L ≤ (1-u)/4 := by unfold C;linarith
  refine ⟨C,le_max_left _ _,?_⟩
  intro r p
  have b := pow_le_of_le_one (show 0 ≤ u^C*L by positivity) (by linarith) p.ne'
  rw [pow_mul,mul_assoc,← mul_pow]
  linarith
theorem overhead (C r : ℕ) (hr : 0 < r) :
    8*(((C*r:ℕ):ℝ)+r)+4 ≤ (2*(8*((C:ℝ)+1)+4))^r := by
  let F := 8*((C:ℝ)+1)+4
  have a : 1 ≤ F := by unfold F;linarith [show (0:ℝ) ≤ C by positivity]
  have b : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have e : (r:ℝ) ≤ 2^r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
  have g : F ≤ F^r := by simpa only [pow_one] using pow_le_pow_right₀ a hr
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul e g (zero_le_one.trans a) (by positivity))
  rw [Nat.cast_mul]
  unfold F
  linarith
theorem common {L l u : ℝ} (h : ℕ) (hl : 1 < L) (pl : 0 < l) (pu : 0 < u) (hu : u < 1) :
    ∃ (C : ℕ) (B : ℝ), h ≤ C ∧ 1 < B ∧ ∀ r : ℕ, 0 < r →
      4*u^(C*r)*L^r ≤ 1-u ∧
      (8*(((C*r:ℕ):ℝ)+r)+4)*L^r ≤ B^r ∧
      (B^r)⁻¹ ≤ (1-u)*l^(C*r) := by
  obtain ⟨C,hc,e⟩ := choose_cost h hl pu hu
  let F := 2*(8*((C:ℝ)+1)+4)
  let δ := (1-u)*l^C
  have f : 1 < F := by unfold F;linarith [show (0:ℝ) ≤ C by positivity]
  have lp : 0 < L := zero_lt_one.trans hl
  have sub := sub_pos.mpr hu
  have z : 0 < δ := by unfold δ;positivity
  let B := max (F*L) δ⁻¹
  have b : 1 < B := lt_of_lt_of_le (one_lt_mul_of_lt_of_le f hl.le) (le_max_left _ _)
  refine ⟨C,B,hc,b,?_⟩
  intro r p
  refine ⟨e r p,?_,?_⟩
  · have fp : 0 < F := zero_lt_one.trans f
    refine le_trans ?_ (pow_le_pow_left₀ (mul_pos fp lp).le (le_max_left (F*L) δ⁻¹) r)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (overhead C r p) (by positivity)
  · have q : B⁻¹ ≤ δ := by
      have u := one_div_le_one_div_of_le (inv_pos.mpr z) (show δ⁻¹ ≤ B from le_max_right _ _)
      simpa only [one_div,inv_inv] using u
    rw [← inv_pow]
    refine (pow_le_pow_left₀ (inv_pos.mpr (zero_lt_one.trans b)).le q r).trans ?_
    rw [show δ = (1-u)*l^C from rfl,mul_pow,pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one sub.le (by linarith) p.ne') (by positivity)
theorem alternating {x y : ℝ} (px : 0 < x) (lt : x < y) (ly : y < 1) (h : ℕ) :
    ∃ B : ℝ, 1 < B ∧ ∀ r : ℕ, 0 < r →
      ∃ (G H : List ℕ) (w : ℕ → ℝ), Legal h G ∧ Legal h H ∧ G.sum = H.sum ∧
        G.length = H.length ∧ (G.sum:ℝ) ≤ B^r ∧
        (∀ j, w j ∈ Set.Ioo x y) ∧ (∀ j k, j < k → k ≤ r → w k < w j) ∧
        ∀ j, ∀ z : ℝ, 0 < z → X z = w j → (B^r)⁻¹ ≤ (-1:ℝ)^j*gap G H z := by
  obtain ⟨A,D,p,l,u⟩ := ChebNodes.interval lt
  obtain ⟨L,hl,g⟩ := growth A D 1
  have pl := px.trans l
  have pu := pl.trans (increasing D p (by norm_num : (-1:ℝ)<1))
  obtain ⟨C,B,hc,b,t⟩ := common h hl pl pu (u.trans ly)
  refine ⟨B,b,?_⟩
  intro r hr
  have hk := hc.trans (Nat.le_mul_of_pos_right C hr)
  obtain ⟨G,H,a1,a2,v,costs,sz,e⟩ := build (ChebRows.row A D 1 r) r hk
  obtain ⟨bd,vol,lower⟩ := t r hr
  refine ⟨G,H,node A D r,a1,a2,v,costs,?_,?_,?_,?_⟩
  · exact sz.trans ((mul_le_mul_of_nonneg_left (g r) (by positivity)).trans vol)
  · exact fun j => ⟨l.trans_le (inside D p r j).1,lt_of_le_of_lt (inside D p r j).2 u⟩
  · exact fun _ _ a b => order D p a b
  · intro j z hz w
    have q := e z hz
    rw [w,peak D p hr j] at q
    exact lower.trans (signal j pl (inside D p r j).1 (inside D p r j).2 (u.trans ly)
      (by unfold mass;positivity)
      ((mul_le_mul_of_nonneg_left (g r) (by positivity)).trans bd) q)
end
end Coupon.ChebGraphs
namespace Coupon.ChebAxis
open Real Set GraphField RankWindow RootParam SaddleFamily ChebGraphs
open LogSwitch (Legal)
noncomputable section
theorem anti : StrictAnti point :=
  fun _ _ h => param_strict (exp_pos _) (exp_pos _) (exp_lt_exp.mpr h)
theorem onto {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : ∃ z, point z = t := by
  obtain ⟨p,u⟩ := param_preimage ht
  exact ⟨log (log (back t + 1)),by rw [point,exp_log p,u]⟩
variable {h : ℕ} {a b : ℝ}
theorem legal (hh : 2 ≤ h) : even (base h) ∧ 0 < (base h).sum := by
  constructor
  · intro i hi
    simp only [base,List.mem_singleton] at hi
    omega
  · simp [base];omega
theorem real_gap {G H : List ℕ} (hh : 2 ≤ h) (g : Legal h G) (k : Legal h H) (z : ℝ) :
    gap G H (exp (exp z)-1) = f G z - f H z := by
  have mk {L : List ℕ} (u : Legal h L) : even L :=
    fun i hi => ⟨(u i hi).2,by linarith [(u i hi).1]⟩
  have p := exp_sub_pos (exp_pos z)
  rw [gap,← LogSwitch.cover_eq_F p,← LogSwitch.cover_eq_F p,
    Real.log_div (positive (mk g) z).ne' (positive (mk k) z).ne']
  simp only [f,field,pow_zero,one_mul]
theorem inc (hh : 2 ≤ h) : StrictMono (density h) := by
  obtain ⟨e,p⟩ := legal hh
  exact fun _ _ l => div_lt_div_of_pos_right (strict e p l) (by positivity)
theorem exact_saddle (hh : 2 ≤ h) (z : ℝ) :
    deriv (f (base h)) z = (base h).sum*density h z := by
  have p := (legal hh).2
  rw [density,mul_div_cancel₀ _ (by positivity)]
theorem value (hh : 2 ≤ h) (ha : 1/2 < a) : ∃ z, density h z = a := by
  obtain ⟨e,p⟩ := legal hh
  obtain ⟨z,q⟩ := (saddle e p ha).exists
  exact ⟨z,by rw [density,q,mul_div_cancel_left₀ _ (by positivity)]⟩
theorem reflect {x y : ℝ} (h : point y < point x) : x < y :=
  lt_of_not_ge fun k => h.not_ge (anti.antitone k)
theorem samples (hh : 2 ≤ h) (ha : 1/2 < a) (lt : a < b) :
    ∃ B : ℝ, 1 < B ∧ ∀ r : ℕ, 0 < r →
      ∃ (G H : List ℕ) (α : ℕ → ℝ), Legal h G ∧ Legal h H ∧ G.sum = H.sum ∧
        G.length = H.length ∧ (G.sum:ℝ) ≤ B^r ∧
        (∀ j, α j ∈ Ioo a b) ∧ (∀ j k, j < k → k ≤ r → α j < α k) ∧
        ∀ j z, deriv (f (base h)) z = (base h).sum*α j →
          (B^r)⁻¹ ≤ (-1:ℝ)^j*(f G z - f H z) := by
  obtain ⟨x,hx⟩ := value hh ha
  obtain ⟨y,hy⟩ := value hh (ha.trans lt)
  have xl : x < y := (inc hh).lt_iff_lt.mp (by rw [hx,hy];exact lt)
  have l : 0 < point y := (param_mem (exp_pos y)).1
  have u : point x < 1 := (param_mem (exp_pos x)).2
  obtain ⟨B,p,t⟩ := alternating l (anti xl) u h
  refine ⟨B,p,?_⟩
  intro r hr
  obtain ⟨G,H,w,g,k,e1,e2,sz,m,q,v⟩ := t r hr
  choose Z eq using fun j => onto (show w j ∈ Ioo (0:ℝ) 1 from
    ⟨l.trans (m j).1,(m j).2.trans u⟩)
  refine ⟨G,H,fun j => density h (Z j),g,k,e1,e2,sz,?_,?_,?_⟩
  · intro j
    rw [← hx,← hy]
    apply And.intro
    · exact inc hh (reflect (by rw [eq]; exact (m j).2))
    · exact inc hh (reflect (by rw [eq]; exact (m j).1))
  · intro j i ji ir
    exact inc hh (reflect (by rw [eq,eq]; exact q j i ji ir))
  · intro j z hz
    obtain ⟨ew,bp⟩ := legal hh
    have elim := (strict ew bp).injective (hz.trans (exact_saddle hh (Z j)).symm)
    rw [elim,← real_gap hh g k]
    exact v j _ (exp_sub_pos (exp_pos _)) (eq j)
end
end Coupon.ChebAxis
namespace Coupon.ChebScale
open Real Filter Asymptotics
open scoped Topology Classical
noncomputable section
variable {B : ℝ}
theorem pos (b : 1 < B) : 0 < rate B := by
  have := Real.log_pos b
  unfold rate
  positivity
theorem growth (b : 1 < B) :
    Tendsto (fun n : ℕ => rate B*log n) atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (pos b)
theorem exact_floor (b : 1 < B) : ∀ᶠ n : ℕ in atTop, steps B n = ⌊rate B*log n⌋₊ :=
  ((growth b).eventually (eventually_ge_atTop 1)).mono fun n l =>
    max_eq_right (Nat.le_floor (by simpa using l))
theorem many (b : 1 < B) :
    ∀ᶠ n : ℕ in atTop, (rate B/2)*log n ≤ steps B n := by
  filter_upwards [(growth b).eventually (eventually_ge_atTop 2),exact_floor b] with n h e
  rw [e]
  linarith [Nat.lt_floor_add_one (rate B*log n)]
theorem large (b : 1 < B) : Tendsto (size B) atTop atTop := by
  have g : Tendsto (steps B) atTop atTop :=
    (tendsto_nat_floor_atTop.comp (growth b)).congr' ((exact_floor b).mono fun _ h => h.symm)
  exact (tendsto_pow_atTop_atTop_of_one_lt b).comp g
theorem bounded (b : 1 < B) : ∀ᶠ n : ℕ in atTop, size B n ^ 8 ≤ (n:ℝ) := by
  filter_upwards [eventually_ge_atTop 1,exact_floor b] with n h e
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have u : 0 < B := zero_lt_one.trans b
  have l := log_pos b
  have m := Nat.floor_le (mul_nonneg (pos b).le (Real.log_nonneg p))
  apply (Real.log_le_log_iff (by unfold size;positivity) (by positivity)).mp
  rw [size,e,log_pow,log_pow]
  have eq : 8*(rate B*log n*log B) = log n := by unfold rate;field_simp
  push_cast
  linarith [mul_le_mul_of_nonneg_right m l.le]
theorem spare (b : 1 < B) (w : ℝ) (p : 1 ≤ w) :
    ∀ᶠ n : ℕ in atTop, size B n + 2*w + w * size B n ^ 4 ≤ (n:ℝ) := by
  filter_upwards [bounded b,(large b).eventually (eventually_ge_atTop (4*w))] with n h l
  have a : 1 ≤ size B n := by linarith
  have g : size B n ≤ size B n^4 := by simpa using pow_le_pow_right₀ a (by decide : 1 ≤ 4)
  have e : 1 ≤ size B n^4 := a.trans g
  have q : 4*w * size B n^4 ≤ (size B n^4)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (l.trans g) (zero_le_one.trans e)
  rw [← pow_mul] at q
  norm_num at q
  linarith [mul_le_mul_of_nonneg_left e (zero_le_one.trans p),
    mul_le_mul_of_nonneg_right p (zero_le_one.trans e)]
theorem little {m q : ℕ → ℕ} {W : ℝ} (b : 1 < B) (w : 0 < W)
    (u : ∀ᶠ n : ℕ in atTop, (q n:ℝ)+1 ≤ W*size B n)
    (l : ∀ᶠ n : ℕ in atTop, size B n^4 ≤ (m n:ℝ)) :
    Tendsto (fun i => (m i:ℝ)) atTop atTop ∧
    (fun i => (q i:ℝ)) =o[atTop] (fun i => √(m i:ℝ)) := by
  constructor
  · exact tendsto_atTop_mono' atTop l ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp (large b))
  · apply isLittleO_iff.mpr
    intro c pc
    filter_upwards [u,l,(large b).eventually (eventually_ge_atTop (W/c))] with n h z k
    have t := (div_le_iff₀ pc).mp k
    have a : 0 < size B n := (div_pos w pc).trans_le k
    have sqr : size B n^2 ≤ √(m n:ℝ) := by
      apply Real.le_sqrt_of_sq_le
      rwa [← pow_mul]
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (q n:ℝ)), Real.norm_of_nonneg (sqrt_nonneg _)]
    linarith [mul_le_mul_of_nonneg_right t a.le,mul_le_mul_of_nonneg_left sqr pc.le]
theorem negligible {m q : ℕ → ℕ} {W Q L : ℝ} (b : 1 < B) (_w : 0 < W)
    (u : ∀ᶠ n : ℕ in atTop, (q n:ℝ)+1 ≤ W*size B n)
    (l : ∀ᶠ n : ℕ in atTop, size B n^4 ≤ (m n:ℝ)) (pq : 0 ≤ Q) (pl : 0 ≤ L) :
    ∀ᶠ n : ℕ in atTop, 2*(Q*((q n:ℝ)+1)^2/m n+2*L/√(m n:ℝ)) < (size B n)⁻¹ := by
  filter_upwards [u,l,(large b).eventually (eventually_gt_atTop (2*(Q*W^2+2*L)))] with n h z t
  have p : 0 < size B n := lt_of_le_of_lt (by positivity) t
  have pm := lt_of_lt_of_le (pow_pos p 4) z
  have a : Q*((q n:ℝ)+1)^2/m n ≤ Q*(W*size B n)^2/(size B n)^4 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) h 2) pq) pm.le).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) z)
  have sqr : size B n^2 ≤ √(m n:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rwa [← pow_mul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add a
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*L) (by positivity) sqr))
    (by norm_num : (0:ℝ) ≤ 2)) ?_
  field_simp
  linarith
end
end Coupon.ChebScale
namespace Coupon.ChebFill
open Real Filter Set GraphField ChebAxis ChebScale SaddleFamily
open EventualPadding (coeff uniform_padding)
open LogSwitch (Legal legal_append legal_copies)
open scoped Topology Classical
noncomputable section
variable {B : ℝ} {h n : ℕ}
theorem split (_hh : 2 ≤ h) (s : ℕ) (en : n % 2 = 0) (es : s%2 = 0)
    (hs : s+2*h ≤ n) :
    blocks h s n*(base h).sum + (s + rest h s n) = n ∧ Legal h [rest h s n] := by
  have eq : blocks h s n*(base h).sum + (s + rest h s n) = n := by
    simp only [blocks,base,List.sum_singleton,rest]
    rw [Nat.mul_comm]
    have := Nat.div_add_mod (n-s-2*h) (2*h)
    omega
  have e : blocks h s n*(base h).sum = 2*(blocks h s n*h) := by simp [base,mul_left_comm]
  refine ⟨eq,?_⟩
  rw [e] at eq
  have a : 2*h ≤ rest h s n := by unfold rest; omega
  simpa [Legal] using And.intro a (show rest h s n % 2 = 0 by omega)
theorem budgets (b : 1 < B) (hh : 2 ≤ h) {s : ℕ → ℕ}
    (sz : ∀ n, (s n:ℝ) ≤ size B n) :
    ∀ᶠ n : ℕ in atTop, s n+2*h ≤ n ∧
      (((s n + rest h (s n) n:ℕ):ℝ)+1 ≤ (4*(h:ℝ)+2)*size B n) ∧
        size B n ^ 4 ≤ (blocks h (s n) n:ℝ) := by
  let w := 2*h
  have wp : 0 < w := by unfold w;omega
  have a : 1 ≤ (w:ℝ) := by exact_mod_cast wp
  filter_upwards [spare b _ a,(large b).eventually (eventually_ge_atTop 1)] with n l z
  have t : (s n:ℝ)+w ≤ n := by linarith [sz n,show 0 ≤ (w:ℝ)*size B n^4 by positivity]
  have q : s n + w ≤ n := by exact_mod_cast t
  have m := Nat.div_add_mod (n-s n-w) w
  have e := Nat.mod_lt (n-s n-w) wp
  have xr : rest h (s n) n < 2*w := by unfold rest;change (n-s n-w) % w + w < _;omega
  have eq : w*blocks h (s n) n + (s n + rest h (s n) n) = n := by
    change w*((n-s n-w)/w) + (s n + ((n-s n-w)%w+w)) = n
    omega
  have ex : (rest h (s n) n:ℝ) < 2*w := by exact_mod_cast xr
  have ef : (w:ℝ)*blocks h (s n) n + (s n + (rest h (s n) n:ℝ)) = n := by exact_mod_cast eq
  refine ⟨q,?_,?_⟩
  · have wp' : (w:ℝ) = 2*h := by unfold w;push_cast;rfl
    rw [wp'] at ex
    rw [Nat.cast_add]
    nlinarith [sz n, mul_le_mul_of_nonneg_left z (show 0 ≤ (h:ℝ) by positivity)]
  · apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le a)
    linarith [sz n]
theorem floor_error {a b α : ℝ} {m r w : ℕ} (p : 1/2 < a) (x : α ∈ Icc a b)
    (eq : m*w+r = n) :
    |(⌊(n:ℝ)*α⌋₊:ℝ) - m*w*α| ≤ (b+1)*(r+1:ℝ) := by
  have h := x.1
  have t : 0 < α := by linarith
  have e : (m:ℝ)*w+r=n := by exact_mod_cast eq
  have u := Nat.floor_le (by positivity : 0 ≤ (n:ℝ)*α)
  have v := Nat.lt_floor_add_one ((n:ℝ)*α)
  rw [← e] at u v ⊢
  apply abs_le.mpr
  constructor <;> nlinarith [x.2,mul_le_mul_of_nonneg_left x.2 (show (0:ℝ) ≤ r by positivity),
    mul_nonneg (show (0:ℝ) ≤ r by positivity) t.le]
theorem approximation {a b : ℝ} {s : ℕ → ℕ}
    (hb : 1 < B) (hh : 2 ≤ h) (ha : 1/2 < a) (hab : a ≤ b)
    (sz : ∀ n, (s n:ℝ) ≤ size B n) :
    ∀ᶠ n in atTop,
      let m := blocks h (s n) n
      let e := rest h (s n) n
      s n+2*h ≤ n ∧
      ∀ v : List ℕ, even v → v.sum = s n + e → m*(base h).sum+v.sum = n →
      ∀ α ∈ Icc a b, ∀ z : ℝ, deriv (f (base h)) z = (base h).sum*α →
        let d := ⌊(n:ℝ)*α⌋₊
        0 < coeff (pad (base h) v m) d ∧
        2*|log (coeff (pad (base h) v m) d) -
          PaddingError.mainTerm (f (base h)) (f v) m d z| < (size B n)⁻¹ := by
  let m := fun n => blocks h (s n) n
  let q := fun n => s n + rest h (s n) n
  have u := budgets hb hh sz
  have small : ∀ᶠ n in atTop, (q n:ℝ)+1 ≤ (4*(h:ℝ)+2)*size B n := u.mono fun _ e => e.2.1
  have low : ∀ᶠ n in atTop, size B n^4 ≤ (m n:ℝ) := u.mono fun _ e => e.2.2
  obtain ⟨tm,l⟩ := little hb (by positivity) small low
  obtain ⟨ew,pw⟩ := legal hh
  obtain ⟨P,Q,L,_,pq,pl,t⟩ := uniform_padding ha hab
    (by linarith : 0 ≤ b+1) ew pw
  filter_upwards [u,(t (m := m) (r := q) tm l).2,
    negligible hb (by positivity) small low pq pl] with n hn hq en
  refine ⟨hn.1,?_⟩
  intro v ev sum eq α hα z hz
  have d := floor_error ha hα eq
  rw [sum] at d
  obtain ⟨x,_,hx,_,_,p,e⟩ := hq v ev sum α hα _ d
  obtain rfl : x = z := (RankWindow.strict ew pw).injective (hx.trans hz.symm)
  exact ⟨p,lt_of_le_of_lt (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2)) en⟩
end
end Coupon.ChebFill
namespace Coupon.ChebSign
open Real Filter Set GraphField ChebAxis ChebScale ChebFill SaddleFamily
open LogSwitch (Legal legal_append legal_copies)
open EventualPadding (coeff)
open scoped Topology Classical
noncomputable section
theorem stable {x y t u v δ : ℝ} {j : ℕ}
    (e : 2*|x-(u+t)| < δ) (f : 2*|y-(v+t)| < δ)
    (h : δ ≤ (-1:ℝ)^j*(u-v)) : 0 < (-1:ℝ)^j*(x-y) := by
  have g : |(-1:ℝ)^j * ((x-(u+t))-(y-(v+t)))| < δ := by
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    apply (abs_sub _ _).trans_lt
    linarith
  linarith [(abs_lt.mp g).1]
theorem even_of_legal {h : ℕ} {g : List ℕ} (hh : 2 ≤ h) (hg : Legal h g) : even g :=
  fun i hi => ⟨(hg _ hi).2, by have := (hg _ hi).1; omega⟩
theorem translated {h m d : ℕ} {g e : List ℕ} (eg : even g) (ee : even e) (z : ℝ) :
    PaddingError.mainTerm (f (base h)) (f (g++e)) m d z =
      f g z + PaddingError.mainTerm (f (base h)) (f e) m d z := by
  rw [PaddingError.mainTerm,PaddingError.mainTerm,PaddingError.value,PaddingError.value,
    append_field eg ee]
  ring
theorem padded {h : ℕ} {a b : ℝ} (hh : 2 ≤ h) (ha : 1/2 < a) (lt : a < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, n%2 = 0 →
      ∃ (G H : List ℕ) (r : ℕ) (α : ℕ → ℝ), c*log n ≤ r ∧ Legal h G ∧ Legal h H ∧
        G.sum = n ∧ H.sum = n ∧ G.length = H.length ∧
        (∀ j, α j ∈ Ioo a b) ∧ (∀ j k, j < k → k ≤ r → α j < α k) ∧
        ∀ j, 0 < coeff G (draws n (α j)) ∧ 0 < coeff H (draws n (α j)) ∧
          0 < (-1:ℝ)^j * (log (coeff G (draws n (α j))) - log (coeff H (draws n (α j)))) := by
  obtain ⟨B,hb,t⟩ := samples hh ha lt
  choose G H α v using fun n => t (steps B n)
    (show 0 < steps B n by unfold steps;omega)
  let s := fun n => (G n).sum
  have sz : ∀ n, (s n:ℝ) ≤ size B n := fun n => (v n).2.2.2.2.1
  refine ⟨rate B/2,div_pos (pos hb) (by norm_num),?_⟩
  filter_upwards [approximation hb hh ha lt.le sz,many hb] with n hn r
  intro en
  obtain ⟨lg,lh,eq,len,_,mem,mono,win⟩ := v n
  have eg := even_of_legal hh lg
  have eh := even_of_legal hh lh
  let m := blocks h (s n) n
  let e := rest h (s n) n
  obtain ⟨q,le⟩ := ChebFill.split hh (s n) en (factors_shape _ eg).1 hn.1
  have ee := even_of_legal hh le
  have lb : Legal h (base h) := by simp [Legal,base]
  have prep {w : List ℕ} (lw : Legal h w) (sw : w.sum = s n) :
      Legal h (pad (base h) (w++[e]) m) ∧ (w++[e]).sum = s n+e ∧
      m*(base h).sum + (w++[e]).sum = n := by
    refine ⟨legal_append (legal_copies lb m) (legal_append lw le),?_,?_⟩
    · rw [List.sum_append,sw,List.sum_singleton]
    · rw [List.sum_append,sw,List.sum_singleton]
      exact q
  obtain ⟨p₁,g₁,s₁⟩ := prep lg rfl
  obtain ⟨p₂,g₂,s₂⟩ := prep lh eq.symm
  refine ⟨_,_,steps B n,α n,r,p₁,p₂,(size_pad _ _ _).trans s₁,(size_pad _ _ _).trans s₂,
    ?_,mem,mono,?_⟩
  · simp only [pad,List.length_append,len]
  intro j
  have ma := Ioo_subset_Icc_self (mem j)
  obtain ⟨ew,pw⟩ := legal hh
  obtain ⟨z,hz⟩ := (RankWindow.saddle ew pw (ha.trans_le ma.1)).exists
  obtain ⟨pg,ug⟩ := hn.2 _ (append_even eg ee) g₁ s₁ _ ma z hz
  obtain ⟨ph,uh⟩ := hn.2 _ (append_even eh ee) g₂ s₂ _ ma z hz
  rw [translated eg ee] at ug
  rw [translated eh ee] at uh
  exact ⟨pg,ph,stable ug uh (win j _ hz)⟩
end
end Coupon.ChebSign
namespace Coupon.ChebLower
open Filter Real Set DrawGrid CompactDraw ChebSign ProbabilityBridge
open EventualPadding (coeff)
open LogSwitch (Legal)
open scoped Topology Classical
noncomputable section
variable {h n r : ℕ} {a b : ℝ} {G H : List ℕ}
theorem in_range {x : ℝ} (ha : a+1/n ≤ x) (hb : x < b)
    (p : 0 < n) : ⌈a*n⌉₊ ≤ draws n x ∧ draws n x ≤ ⌊b*n⌋₊ := by
  have q : 0 < (n:ℝ) := by positivity
  constructor
  · apply Nat.ceil_le.mpr
    have z := mul_le_mul_of_nonneg_right ha q.le
    rw [add_mul,div_mul_cancel₀ _ q.ne'] at z
    unfold draws
    linarith [Nat.lt_floor_add_one ((n:ℝ)*x)]
  · exact Nat.floor_mono (by linarith [mul_lt_mul_of_pos_right hb q])
theorem pairs {s : ℕ → ℝ} {d : ℕ → ℕ} (p : 0 < n) (q : 0 ≤ b)
    (bounds : ∀ j, ⌈a*n⌉₊ ≤ d j ∧ d j ≤ ⌊b*n⌋₊)
    (inc : ∀ i k, i ≤ k → k ≤ r → d i ≤ d k)
    (alt : ∀ j, 0 < (-1:ℝ)^j * s (d j)) :
    r ≤ (reversals s n a b).ncard := by
  have step (i : ℕ) (l : i < r) :
      ∃ y, y ∈ reversals s n a b ∧ d i < y ∧ y ≤ d (i+1) := by
    have neg : s (d i)*s (d (i+1)) < 0 := by
      have t := mul_pos (alt i) (alt (i+1))
      rw [pow_succ,mul_mul_mul_comm,← mul_assoc ((-1:ℝ)^i) ((-1:ℝ)^i),← mul_pow,neg_mul_neg,one_mul,one_pow] at t
      linarith
    have u := inc i (i+1) (by omega) l
    have lt : d i < d (i+1) := lt_of_le_of_ne u (by
      intro e
      rw [e] at neg
      exact (mul_self_nonneg _).not_gt neg)
    obtain ⟨x,y,z,c,m⟩ := detect lt neg
    exact ⟨y,(discrete p q y).mpr ⟨x,(bounds i).1.trans z,c,m.trans (bounds (i+1)).2⟩,
      z.trans_lt c.1,m⟩
  choose! y hy using step
  have card : (Iio r).ncard = r := by
    rw [← Finset.coe_range,ncard_coe_finset,Finset.card_range]
  rw [← card]
  apply Set.ncard_le_ncard_of_injOn y (fun i hi => (hy i hi).1) _ (CompactDraw.finite p q)
  apply StrictMonoOn.injOn
  intro i hi j hj l
  exact ((hy i hi).2.2.trans (inc _ _ l (le_of_lt hj))).trans_lt (hy j hj).2.1
theorem transfer (hh : 2 ≤ h) (g : Legal h G) (k : Legal h H)
    (p : 0 < G.sum) (e : H.sum = G.sum) (d j : ℕ)
    (u : 0 < coeff G d) (v : 0 < coeff H d)
    (q : 0 < (-1:ℝ)^j * (log (coeff G d) - log (coeff H d))) :
    0 < (-1:ℝ)^j * (probability G d - probability H d) := by
  have mk {w : List ℕ} (l : Legal h w) : Unions.admissible w :=
    fun i hi => ⟨(l i hi).2,by have := (l i hi).1;omega⟩
  have cv : coeff H d < coeff G d ↔ probability H d < probability G d := by
    have t := exponential_comparison (mk g) (mk k) p e d 0
    rw [exp_zero,one_mul,one_mul] at t
    exact t
  have cu : coeff G d < coeff H d ↔ probability G d < probability H d := by
    have t := exponential_comparison (mk k) (mk g) (by omega) e.symm d 0
    rw [exp_zero,one_mul,one_mul] at t
    exact t
  rcases mul_pos_iff.mp q with a|a
  · exact mul_pos a.1 (sub_pos.mpr (cv.mp ((log_lt_log_iff v u).mp (sub_pos.mp a.2))))
  · exact mul_pos_of_neg_of_neg a.1 (sub_neg.mpr (cu.mp ((log_lt_log_iff u v).mp (sub_neg.mp a.2))))
theorem lower (hh : 2 ≤ h) (ha : 1/2 < a) (lt : a < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, n%2 = 0 →
      ∃ G H : List ℕ, Legal h G ∧ Legal h H ∧ G.sum = n ∧ H.sum = n ∧ G.length = H.length ∧
        c * log n ≤ ((reversals (fun d => probability G d - probability H d) n a b).ncard:ℝ) := by
  let x := (a+b)/2
  have l : a < x := by unfold x;linarith
  have u : x < b := by unfold x;linarith
  obtain ⟨c,pc,v⟩ := padded hh (ha.trans l) u
  have t : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨c,pc,?_⟩
  filter_upwards [v,t.eventually (gt_mem_nhds (sub_pos.mpr l)),eventually_gt_atTop 0] with n w y pn
  intro en
  obtain ⟨G,H,r,α,z,g,k,vg,vh,len,m,mon,s⟩ := w en
  refine ⟨G,H,g,k,vg,vh,len,z.trans ?_⟩
  apply Nat.cast_le.mpr
  apply pairs (d := fun i => draws n (α i)) pn (by linarith)
  · intro j
    exact in_range (by linarith [(m j).1]) (m j).2 pn
  · intro i j hij hj
    apply Nat.floor_mono
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases hij.eq_or_lt with eq|ne
    · rw [eq]
    · exact (mon i j ne hj).le
  · intro i
    obtain ⟨p,q,hz⟩ := s i
    exact transfer hh g k (by omega) (vh.trans vg.symm) _ _ p q hz
end
end Coupon.ChebLower
namespace Coupon.KernelSum
open Set Filter Real TailTrace TailSubsets CompactDraw Unions ProbabilityBridge
noncomputable section
variable {a b η D v : ℝ} {g l r : List ℕ} {n p k : ℕ}
theorem growth {f : ℕ → ℂ → ℂ}
    (hd : 0 < D) (w : (∑ i ∈ Finset.range p, |diff l r (k+2*i)| * v^(2*i)) ≤ 2*exp 1*n)
    (fit : ∀ i < p, KernelPatch.fit a b η D v n k l.sum i g (f i)) :
    DifferentiableOn ℂ (combine l r p k f) (CompactPatch.patch a b η) ∧
    (∀ z ∈ CompactPatch.patch a b η, ‖combine l r p k f z‖ ≤ 2*exp 1*n*(D*n)) ∧
    (∀ t ∈ Icc a b, (combine l r p k f (t:ℂ)).im = 0) := by
  refine ⟨?_,?_,?_⟩
  · exact DifferentiableOn.fun_sum fun i hi =>
      ((fit i (Finset.mem_range.mp hi)).1).const_mul _
  · intro z hz
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ D*n))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((fit i (Finset.mem_range.mp hi)).2.1 z hz) (abs_nonneg _)
  · intro t ht
    rw [combine,Complex.im_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Complex.mul_im,Complex.ofReal_im,(fit i (Finset.mem_range.mp hi)).2.2.1 t ht]
    ring
theorem grid {f : ℕ → ℂ → ℂ}
    (fit : ∀ i < (l.sum-2*k)/4+1, KernelPatch.fit a b η D v n k l.sum i g (f i))
    (d : ℕ) (h : (d:ℝ)/n ∈ Icc a b) :
    0 < K g k (l.sum-2*k) d ∧
      (combine l r ((l.sum-2*k)/4+1) k f ((d:ℂ)/n)).re =
        TailDifference.sum g l r k d / K g k (l.sum-2*k) d := by
  refine ⟨((fit 0 (by omega)).2.2.2 d h).1,?_⟩
  rw [combine,Complex.re_sum,TailDifference.sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,
    ((fit i (Finset.mem_range.mp hi)).2.2.2 d h).2,TailSign.sequence,TailKernel.coefficient,
    mul_div_assoc]
theorem scale (A B : List ℕ) (ea : A.sum = n) (eb : B.sum = n) (hn : 0 < n) (d : ℕ)
    {C : ℝ} (hp : 0 < C) :
    ∃ t : ℝ, 0 < t ∧ ((successes A d:ℝ)-successes B d)/C =
      t * (probability A d - probability B d) := by
  have np : 0 < (n:ℝ) := by positivity
  refine ⟨(n:ℝ)^d / C,by positivity,?_⟩
  rw [probability,probability,(GraphVariation.space A d).2,(GraphVariation.space B d).2,
    ea,eb,Nat.cast_pow,← sub_div]
  field_simp
theorem bounds (hn : 2 ≤ n) (hg : 2 * exp 1 * D ≤ n) :
    2*exp 1*n*(D*n) ≤ (n:ℝ)^(11:ℝ) ∧ (n:ℝ)^(-(11:ℝ)) = 1/(n:ℝ)^11 := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨?_,?_⟩
  · rw [show (11:ℝ) = (11:ℕ) by norm_num,Real.rpow_natCast]
    apply le_trans _ (pow_le_pow_right₀ h (show 3 ≤ 11 by decide))
    convert mul_le_mul_of_nonneg_right hg (sq_nonneg (n:ℝ)) using 1 <;> ring
  · rw [Real.rpow_neg (by positivity),one_div,show (11:ℝ) = (11:ℕ) by norm_num,
      Real.rpow_natCast]
end
end Coupon.KernelSum
namespace Coupon.CompactLong
open Set Real Filter TailTrace CompactDraw Unions ProbabilityBridge
noncomputable section
theorem long (a b : ℝ) (ha : 1/2 < a) :
    ∃ L B : ℝ, 0 ≤ L ∧ 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ (A B' : List ℕ) (k : ℕ),
      admissible A → admissible B' → A.sum = n → B'.sum = n → 0 < k →
      L * log n ≤ (k:ℝ) → (∀ i < k, A.count i = B'.count i) → A.count k ≠ B'.count k →
      ((reversals (fun d => probability A d - probability B' d) n a b).ncard:ℝ)
        ≤ B * log n := by
  let x := min a (3/4)
  let y := max b 8
  have hx : 1/2 < x := lt_min ha (by norm_num)
  have hx' : x ≤ 3/4 := min_le_right _ _
  have hy : 8 ≤ y := le_max_right _ _
  have yp : 0 ≤ y := by linarith
  obtain ⟨v,η,D,vp,vu,ep,dp,u⟩ := KernelPatch.uniform hx yp
  let L := max (1 / (-log (1/8))) (1 / (-log v))
  have hL : 0 ≤ L := le_max_of_le_right (div_nonneg zero_le_one (neg_pos.mpr (log_neg vp vu)).le)
  obtain ⟨M,hM,z⟩ := logarithmic x y 11 (by norm_num)
    (CompactPatch.patch x y η) (CompactPatch.opened _ _ _)
    (fun _ ht => CompactPatch.contains ep ht)
  refine ⟨L,M,hL,hM,?_⟩
  filter_upwards [u,LongSignal.long,eventually_ge_atTop 2,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (2*exp 1*D))]
    with n H G hn hD
  intro A B k ha hb ea eb hk hl hc hne
  have np : 0 < n := by omega
  have hlog : 0 ≤ log n := log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have threshold (w : ℝ) (hw : 1 / (-log w) ≤ L) : log n / (-log w) ≤ k := by
    rw [show log n / (-log w) = (1 / (-log w)) * log n by ring]
    exact (mul_le_mul_of_nonneg_right hw hlog).trans hl
  obtain ⟨d,hd,_,low⟩ := G A B k ha hb ea eb hk (threshold _ (le_max_left _ _)) hc hne
  let g := ContrastLists.common A B
  let l := A.diff B
  let r := B.diff A
  obtain ⟨pa,pb⟩ := ContrastLists.split A B
  have hg : SaddleFamily.even g := CompactPatch.cycles (fun i hi => ha i (List.diff_subset _ _ hi))
  have hl := TailFinish.lower A B k ha hc
  have hr := TailFinish.lower B A k hb (fun i hi => (hc i hi).symm)
  have e₁ : n = l.sum + g.sum := by
    rw [← ea,pa.sum_eq,List.sum_append,add_comm]
  have e₂ : r.sum = l.sum := by
    have x : n = r.sum+g.sum := by rw [← eb,pb.sum_eq,List.sum_append,add_comm]
    omega
  have hs := LongSignal.enough A B k hk hne hl hr e₂
  have ek := LongSignal.even_index A B k ha hb hne
  have al := ContrastLists.length_bound l k hl
  have br := ContrastLists.length_bound r k hr
  have h₁ : l.length ≤ n := (Nat.le_mul_of_pos_left _ hk).trans (al.1.trans (by omega))
  have h₂ : r.length ≤ n := (Nat.le_mul_of_pos_left _ hk).trans (br.1.trans (by omega))
  let p := (l.sum-2*k)/4+1
  have w := SubsetMass.linear l r p k n hk (fun i hi => (hl i hi).1)
    (fun i hi => (hr i hi).1) h₁ h₂ vp vu.le
    (SubsetMass.length_scale vp vu np (threshold _ (le_max_right _ _)) vp le_rfl)
  have get (i : ℕ) (hi : i < p) : ∃ f, KernelPatch.fit x y η D v n k l.sum i g f := by
    apply H g l.sum k i hg al.2 _ e₁
    change 2*k ≤ l.sum at hs
    unfold p at hi
    omega
  choose! f fit using get
  obtain ⟨hol,bd,im⟩ := KernelSum.growth dp w fit
  obtain ⟨up,down⟩ := KernelSum.bounds hn hD
  have eq (j : ℕ) (hj : (j:ℝ)/n ∈ Icc x y) :
      0 < K g k (l.sum-2*k) j ∧
      (KernelSum.combine l r p k f ((j:ℂ)/n)).re =
        ((successes A j:ℝ) - successes B j)/K g k (l.sum-2*k) j := by
    rw [TailDifference.actual A B g l r k j e₂ ha hb pa pb hk ek hs hl hr]
    exact KernelSum.grid fit j hj
  apply le_trans (Nat.cast_le.mpr (CompactShort.restrict (s:=fun i => probability A i - probability B i)
    np yp (min_le_left a (3/4)) (le_max_left b 8)))
  refine z n hn _ (KernelSum.combine l r p k f) ⟨im,?_⟩ hol
    (fun z hz => (bd z hz).trans up) ?_
  · intro j hj
    obtain ⟨pos,e⟩ := eq j hj
    obtain ⟨t,tp,et⟩ := KernelSum.scale A B ea eb np j pos
    exact ⟨t,tp,e.trans et⟩
  · have h := CompactShort.density np hx' hy hd
    refine ⟨(d:ℝ)/n,h,?_⟩
    rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,down]
    apply le_trans _ (Complex.abs_re_le_norm _)
    rw [(eq d h).2,abs_div,abs_of_pos (eq d h).1]
    exact low
end
end Coupon.CompactLong
namespace Coupon.CompactOrder
open Filter Set Real CompactDraw ProbabilityBridge Unions
open LogSwitch (Legal)
noncomputable section
theorem equal (a b : ℝ) (n : ℕ) {g h : List ℕ}
    (hg : admissible g) (hh : admissible h) (e : ∀ i, g.count i = h.count i) :
    changes a b n g h = 0 := by
  have z : reversals (fun d => probability g d - probability h d) n a b = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro j ⟨i,t,_,_⟩
    have w := t.2.1
    simp [TailFinish.equal hg hh e] at w
  rw [changes,z,Set.ncard_empty]
theorem upper (a b : ℝ) (ha : 1/2 < a) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ g h : List ℕ,
      admissible g → admissible h → g.sum=n → h.sum=n →
      (changes a b n g h : ℝ) ≤ D * log n := by
  classical
  obtain ⟨L,B,pl,pb,u⟩ := CompactLong.long a b ha
  obtain ⟨C,pc,v⟩ := CompactShort.short a b L ha pl
  refine ⟨max B C,pb.trans_le (le_max_left _ _),?_⟩
  filter_upwards [u,v,eventually_ge_atTop 1] with n H G hn
  have lp : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  intro g h hg hh eg eh
  by_cases e : ∀ i, g.count i = h.count i
  · rw [equal a b n hg hh e,Nat.cast_zero]
    exact mul_nonneg (pb.le.trans (le_max_left _ _)) lp
  push Not at e
  let k := Nat.find e
  have diff : g.count k ≠ h.count k := Nat.find_spec e
  have hc (i : ℕ) (hi : i < k) : g.count i = h.count i := by
    exact not_not.mp (Nat.find_min e hi)
  have hk : 0 < k := by
    rcases lt_or_gt_of_ne diff with t|t
    · exact positive h hh k (List.count_pos_iff.mp (by omega))
    · exact positive g hg k (List.count_pos_iff.mp (by omega))
  rcases le_total (L*log n) (k:ℝ) with large|small
  · exact (H g h k hg hh eg eh hk large hc diff).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) lp)
  · exact (G g h k hg hh eg eh hk small hc diff).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) lp)
theorem sharp (a b : ℝ) (ha : 1/2 < a) (hab : a < b) :
    ∃ D : ℝ, 0 < D ∧ ∀ girth : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop, n%2=0 →
        ∃ j : ℕ, IsGreatest (attainable a b n) j ∧
          c * log n ≤ (j:ℝ) ∧ (j:ℝ) ≤ D * log n ∧
          ∃ G H : List ℕ, admissible G ∧ admissible H ∧ G.sum=n ∧ H.sum=n ∧
            G.length=H.length ∧ (∀ i ∈ G, girth ≤ i) ∧ (∀ i ∈ H, girth ≤ i) ∧
            c * log n ≤ (changes a b n G H:ℝ) := by
  obtain ⟨D,dp,u⟩ := upper a b ha
  refine ⟨D,dp,?_⟩
  intro girth
  obtain ⟨c,cp,v⟩ := ChebLower.lower (h:=girth+2) (by omega) ha hab
  refine ⟨c,cp,?_⟩
  filter_upwards [u,v] with n H L
  intro en
  obtain ⟨g,h,pg,ph,eg,eh,le,low⟩ := L en
  have valid (l : List ℕ) (w : Legal (girth+2) l) :
      admissible l ∧ ∀ i ∈ l, girth ≤ i := by
    constructor
    · exact fun i hi => ⟨(w i hi).2,by have := (w i hi).1; omega⟩
    · intro i hi
      have := (w i hi).1
      omega
  obtain ⟨hg,ug⟩ := valid _ pg
  obtain ⟨hh,uh⟩ := valid _ ph
  have mem : changes a b n g h ∈ attainable a b n := ⟨g,h,hg,hh,eg,eh,rfl⟩
  have bd : ∀ j ∈ attainable a b n, (j:ℝ) ≤ D * log n := by
    rintro _ ⟨G,K,p,q,e,f,rfl⟩
    exact H G K p q e f
  have bdd : BddAbove (attainable a b n) :=
    ⟨⌊D * log n⌋₊,fun j hj => Nat.le_floor (bd j hj)⟩
  have mx := Nat.sSup_mem ⟨_,mem⟩ bdd
  refine ⟨_,⟨mx,fun _ h' => le_csSup bdd h'⟩,?_,bd _ mx,g,h,hg,hh,eg,eh,le,ug,uh,low⟩
  exact low.trans (Nat.cast_le.mpr (le_csSup bdd mem))
end
end Coupon.CompactOrder
