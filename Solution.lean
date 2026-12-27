module
public import ProofLibrary
@[expose] public section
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
theorem space (g : List Nat) (d : Nat) :
    (Words.words (List.range g.sum) d).Nodup ∧ denominator g d = g.sum^d := by
  refine ⟨Words.nodup_words List.nodup_range _, ?_⟩
  rw [denominator, Words.length_words, List.length_range]
theorem positive_space (g : List Nat) (hn : 0 < g.sum) (d : Nat) :
    0 < denominator g d := by rw [(space g d).2]; exact Nat.pow_pos hn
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
namespace Coupon.Late
theorem volume (xs : List Nat) (j : Nat) : xs.count j * j ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases h : a = j
    · subst a
      simp only [List.sum_cons, List.count_cons, BEq.rfl, ite_true, Nat.add_mul, Nat.one_mul]
      omega
    · simp [h]
      omega
theorem delta_volume (g h : List Nat) (j n : Nat) (hg : g.sum = n) (hh : h.sum = n) :
    (delta g h j).natAbs * j ≤ n := by
  have vg := volume g j
  have vh := volume h j
  unfold delta
  rcases Nat.le_total (g.count j) (h.count j) with l | l
  · exact Nat.le_trans (Nat.mul_le_mul_right j (show
      ((g.count j : Int) - h.count j).natAbs ≤ h.count j by omega)) (by omega)
  · exact Nat.le_trans (Nat.mul_le_mul_right j (show
      ((g.count j : Int) - h.count j).natAbs ≤ g.count j by omega)) (by omega)
theorem omitted (g h : List Nat) (m k s : Nat) (hg : g.sum = m) (hh : h.sum = m)
    (hk : 2*k ≤ m) (far : m < 2*(k+2*s)) :
    1 ≤ s ∧ (delta g h (k+2*s)).natAbs ≤ 1 := by
  have v := delta_volume g h (k+2*s) m hg hh
  refine ⟨by omega, ?_⟩
  by_cases hn : 2 ≤ (delta g h (k+2*s)).natAbs
  · have := Nat.mul_le_mul_right (k+2*s) hn
    omega
  · omega
theorem nonzero_omission : delta [8,10] [18] 10 = 1 ∧ 18 < 2*10 := by decide
theorem lengths (k : Nat) (b : Bool) (cs : List Int) (hk : k%2 = 0) :
    ∀ j ∈ blocks k b cs, k ≤ j ∧ j%2 = 0 := by
  induction cs generalizing k with
  | nil => simp [blocks]
  | cons c cs ih =>
    intro j hj
    rw [blocks, List.mem_append, List.mem_replicate] at hj
    rcases hj with h | h
    · omega
    · have := ih (k+2) (by omega) j h
      omega
theorem counts (k : Nat) (b : Bool) (cs : List Int) (hk : k%2 = 0)
    (i : Nat) (hi : i < cs.length) :
    (blocks k b cs).count (k+2*i) =
      if b then cs[i].toNat else (-cs[i]).toNat := by
  induction cs generalizing k i with
  | nil => simp at hi
  | cons c cs ih =>
    rw [blocks, List.count_append]
    cases i with
    | zero =>
      have ht : k ∉ blocks (k+2) b cs := by
        intro h
        have := lengths (k+2) b cs (by omega) k h
        omega
      simp [List.count_eq_zero_of_not_mem ht]
    | succ i =>
      rw [List.count_replicate, ite_eq_right (by simp), Nat.zero_add,
          show k+2*(i+1) = k+2+2*i by omega]
      exact ih (k+2) (by omega) i (by simpa using hi)
theorem even_sum (xs : List Nat) (h : ∀ j ∈ xs, j%2 = 0) : xs.sum % 2 = 0 := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have := ih h.2
    rw [List.sum_cons]
    omega
theorem realize (n : Nat) (cs : List Int) (even : n%2 = 0)
    (room : ∀ b, (blocks 4 b cs).sum + 4 + 2*cs.length ≤ n) :
    ∃ g h, valid n g ∧ valid n h ∧
      ∀ i (hi : i < cs.length), delta g h (4+2*i) = cs[i] := by
  let xs := fun b => blocks 4 b cs
  have ok (b : Bool) : valid n (fill n (xs b)) := by
    have hh := lengths 4 b cs (by decide)
    have ee := even_sum (xs b) (fun j hj => (hh j hj).2)
    have size : (xs b).sum + 4 + 2*cs.length ≤ n := room b
    unfold valid fill
    rw [List.sum_cons]
    refine ⟨by omega, ?_⟩
    intro j hj
    rw [List.mem_cons] at hj
    rcases hj with h | h
    · omega
    · exact hh j h
  refine ⟨_, _, ok true, ok false, ?_⟩
  intro i hi
  have cnt (b : Bool) : (fill n (xs b)).count (4+2*i) =
      if b then cs[i].toNat else (-cs[i]).toNat := by
    have size : (xs b).sum + 4 + 2*cs.length ≤ n := room b
    have neq : n-(xs b).sum ≠ 4+2*i := by omega
    rw [fill, List.count_cons, ite_eq_right (by simpa using neq), Nat.add_zero]
    exact counts 4 b cs (by decide) i hi
  rw [delta, cnt, cnt]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  omega
end Coupon.Late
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
namespace Coupon.ArcGaussian
open MeasureTheory Set Real Metric UniformSaddle LogConjugate ContourAnalytic SaddleArcs
open SaddleRelative PairContour
noncomputable section
theorem mass (P Q t : ℂ → ℂ) (n : ℕ) (α : ℂ) {L b : ℝ} (hp : 0 ≤ L) (hb : 0 < b)
    (h : ∀ θ : ℝ, |θ| ≤ π → ‖integrand P Q t n α θ‖ ≤ L * exp (-b*θ^2)) :
    ‖IB P Q n t α‖ ≤ 1/(2*π) * (L * √(π/b)) := by
  have hπ : -π ≤ π := by linarith [pi_pos]
  rw [IB,norm_mul,norm_div,norm_one,norm_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos pi_pos]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (intervalIntegral.norm_integral_le_integral_norm hπ).trans
  rw [intervalIntegral.integral_of_le hπ]
  have hg := (integrable_exp_neg_mul_sq hb).const_mul L
  apply le_trans (b := ∫ θ in Ioc (-π) π, L * exp (-b*θ^2))
  · apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hg.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact h θ (abs_le.mpr ⟨hθ.1.le,hθ.2⟩)
  · apply (setIntegral_le_integral hg (Filter.Eventually.of_forall fun θ =>
      mul_nonneg hp (exp_pos _).le)).trans_eq
    rw [integral_const_mul,integral_gaussian]
variable {a b C u c δ ε : ℝ} {n l : ℕ} {g : List ℕ} {A : List ℝ}
    {x : Ici a → ℝ} {Z : ℂ → ℂ}
theorem positive (S : Settings C u c δ ε) : 0 < rate c u := by
  have := S.upos
  have := S.cpos
  unfold rate beta
  positivity
theorem inside (S : Settings C u c δ ε) (M : Model a u c δ n l g A x Z)
    (i : Ici a) (hi : centers a i ≤ b) {α : ℂ} (ha : α ∈ ball (centers a i:ℂ) ε)
    {θ : ℝ} (ht : |θ| ≤ δ / (1+b) / 4) :
    ‖integrand (B A) (B A) (Complex.exp ∘ Z) n α θ‖ ≤ exp (-(rate c u*n)*θ^2) := by
  have hp := (M.bounds.2 i).1
  have h : size a i ≤ 1+b := add_le_add_right hi _
  have t : |θ| ≤ δ / size a i / 4 := ht.trans
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left S.dpos.le (by linarith) h) (by norm_num))
  have lA : A.length ≤ n := by rw [M.length]; omega
  apply (central_decay S.upos S.dpos S.small S.third M.positive M.range lA M.bounds i
    (ball_subset_ball S.inverse ha) θ t).trans
  have hc := S.cpos
  apply exp_le_exp.mpr
  have hl : rate c u ≤ c/8 := min_le_left _ _
  have e : rate c u*n ≤ c/8*n := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)
  have z := mul_le_mul_of_nonneg_left hp (show 0 ≤ c*(n:ℝ) by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right (show rate c u*n ≤ c/2*((n:ℝ)*size a i)/4
    by nlinarith only [e,z]) (sq_nonneg θ)]
theorem outside (S : Settings C u c δ ε) {D : ℝ} (hd : 0 < D) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧
    ∀ {n l j : ℕ} {g h : List ℕ} {A P : List ℝ} {x y : Ici a → ℝ} {Z Y : ℂ → ℂ},
    Model a u c δ n l g A x Z → Model a u c δ n j h P y Y →
    ∀ α ∈ window a C η n, ∀ θ : ℝ, D ≤ |θ| → |θ| ≤ π →
    ‖integrand (B A) (B P) (Complex.exp ∘ Z) n α θ‖ ≤
      ‖B P (‖Complex.exp (Z α)‖:ℂ)‖ / ‖B A (‖Complex.exp (Z α)‖:ℂ)‖ * exp (-(rate c u*n)*θ^2) := by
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
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  have hp : 0 ≤ beta u := by have := S.upos; unfold beta; positivity
  have e := mul_le_mul_of_nonneg_left (show rate c u ≤ beta u/8 from min_le_right _ _)
    (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have u' : rate c u*n ≤ (n:ℝ)*(beta u/4)*(1+α.re) := by
    nlinarith only [e,mul_nonneg (show 0 ≤ (n:ℝ)*(beta u/4) by positivity) (sub_nonneg.mpr b)]
  nlinarith only [mul_le_mul_of_nonneg_right u' (sq_nonneg θ)]
theorem multiply (P Q t : ℂ → ℂ) (n : ℕ) (α : ℂ) (θ : ℝ) {L e : ℝ} (hl : 0 ≤ L)
    (h : ‖Q (t α * rotation θ)‖ ≤ L * ‖P (t α * rotation θ)‖)
    (hp : ‖integrand P P t n α θ‖ ≤ e) :
    ‖integrand P Q t n α θ‖ ≤ L * e := by
  rw [integrand,norm_mul,norm_div] at hp ⊢
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (norm_nonneg _))
    (norm_nonneg _)).trans
  rw [mul_div_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hp hl
theorem transfer_bound (S : Settings C u c δ ε) {D : ℝ}
    (hd : 0 < D) (hD : D ≤ δ / (1+b) / 4) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧
    ∀ {n l j : ℕ} {g h : List ℕ} {A P : List ℝ} {x y : Ici a → ℝ} {Z Y : ℂ → ℂ},
    Model a u c δ n l g A x Z → Model a u c δ n j h P y Y →
    b ≤ C * Real.log n → ∀ i : Ici a, centers a i ≤ b →
    ∀ α ∈ ball (centers a i:ℂ) η, ∀ L : ℝ, 0 ≤ L →
    (∀ θ : ℝ, |θ| ≤ D →
      ‖B P (Complex.exp (Z α + Complex.I*θ))‖ ≤ L * ‖B A (Complex.exp (Z α + Complex.I*θ))‖) →
    ‖B P (‖Complex.exp (Z α)‖:ℂ)‖ ≤ L * ‖B A (‖Complex.exp (Z α)‖:ℂ)‖ →
    ‖IB (B A) (B P) n (Complex.exp ∘ Z) α‖ ≤ 1/(2*π) * (L * √(π/(rate c u*n))) := by
  obtain ⟨η,hη,le,H⟩ := outside (a:=a) S hd
  refine ⟨η,hη,le,?_⟩
  intro n l j g h A P x y Z Y M N big i hi α ha L hl hb hr
  have rn := positive S
  have pn := M.positive
  apply mass _ _ _ _ _ hl (by positivity)
  intro θ ht
  rcases le_total |θ| D with v|v
  · apply multiply _ _ _ _ _ _ hl _ (inside S M i hi (ball_subset_ball le ha) (v.trans hD))
    simpa only [Function.comp_apply,rotation,Complex.exp_add,mul_comm Complex.I] using hb θ v
  · apply (H M N α ⟨i,hi.trans big,ha⟩ θ v ht).trans
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    by_cases z : B A (‖Complex.exp (Z α)‖:ℂ) = 0
    · rw [z,norm_zero,div_zero]; exact hl
    · exact (div_le_iff₀ (norm_pos_iff.mpr z)).mpr hr
end
end Coupon.ArcGaussian
namespace Coupon.SharpIntegral
open Set Metric Real LogConjugate UniformSaddle SaddleArcs ContourAnalytic SaddleRelative
open ArcGaussian RootTube RemoteRoots
noncomputable section
variable {a b C u c δ ε : ℝ} {n l : ℕ} {g : List ℕ} {A : List ℝ}
    {x : Ici a → ℝ} {Z : ℂ → ℂ}
theorem scale (S : Settings C u c δ ε) (M : Model a u c δ n l g A x Z)
    (big : 1/(π*c) ≤ n) (i : Ici a) (hi : centers a i ≤ b)
    {α : ℂ} (ha : α ∈ ball (centers a i:ℂ) ε) :
    1 ≤ ‖gaussian (F A) Z α‖ ∧ ‖gaussian (F A) Z α‖ ≤ √(cap u * n * (1+b)) := by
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
  apply Real.le_sqrt_of_sq_le
  calc
    _ = 2*π*‖deriv (deriv (F A)) (Z α)‖ := e
    _ ≤ 2*π*(coef u 2*n*size a i) := by exact mul_le_mul_of_nonneg_left up (by positivity)
    _ = cap u*n*size a i := by unfold cap; ring
    _ ≤ _ := by
      have h := coef_pos S.upos 2
      apply mul_le_mul_of_nonneg_left _ (by unfold cap; positivity)
      exact add_le_add_right hi _
theorem inverse (S : Settings C u c δ ε) (M : Model a u c δ n l g A x Z)
    (big : 1/(π*c) ≤ n) (large : 4 * constant C u c δ ^ 2 < n)
    (H : b ≤ C * log n) (i : Ici a) (hi : centers a i ≤ b)
    {α : ℂ} (ha : α ∈ ball (centers a i:ℂ) ε) :
    let z := IB (B A) (B A) n (Complex.exp ∘ Z) α
    ‖z‖⁻¹ ≤ 2 * √(cap u*n*(1+b)) := by
  obtain ⟨lo,up⟩ := scale S M big i hi ha
  refine (IntegralGrowth.solve ?_ lo up).2.2.1
  have p := M.positive
  have h := (M.bounds.2 i).1
  have hs : 0 < (n:ℝ)*size a i := mul_pos (by positivity) (by linarith)
  apply (localized S M (by nlinarith [sq_nonneg (constant C u c δ)]) i (hi.trans H) ha).1.trans
  rw [div_le_iff₀ (sqrt_pos.mpr hs)]
  have hp := sqrt_pos.mpr hs
  have hq := Real.sq_sqrt hs.le
  nlinarith [show (n:ℝ) ≤ n*size a i from le_mul_of_one_le_right (by positivity) h]
theorem compact (a b : ℝ) (hb : 0 ≤ b) {C u c δ ε : ℝ} (S : Settings C u c δ ε) :
    ∃ v η : ℝ, 0 < v ∧ v < 1 ∧ 0 < η ∧ η ≤ ε ∧
    ∀ {n l j : ℕ} {g h : List ℕ} {A P : List ℝ} {x y : Ici a → ℝ} {Z Y : ℂ → ℂ},
    Model a u c δ n l g A x Z → Model a u c δ n j h P y Y →
    b ≤ C * log n → ∀ i : Ici a, centers a i ≤ b →
    ∀ α ∈ ball (centers a i:ℂ) η, ∀ L : ℝ, 0 ≤ L →
    (∀ w : ℂ, Good v w → ‖B P w‖ ≤ L * ‖B A w‖) →
    ‖IB (B A) (B P) n (Complex.exp ∘ Z) α‖ ≤ 1/(2*π) * (L * √(π/(rate c u*n))) := by
  obtain ⟨v,d,hv,hu,hd,H⟩ := neighborhood (log u) (max (log u) (2*(1+b))) (le_max_left _ _)
  let D := min (d/2) (δ / (1+b) / 4)
  have hp := S.dpos
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨η,hη,hε,T⟩ := ArcGaussian.transfer_bound (a:=a) S hD (min_le_right _ _)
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
theorem cancel {L : ℝ} (hr : 0 < rate c u) (pn : 0 < n) :
    1/(2*π) * (L * √(π/(rate c u*n))) * (2 * √(cap u*n*(1+b))) =
    L * cost u c b := by
  have e : π/(rate c u*(n:ℝ)) * (cap u*n*(1+b)) = π / rate c u * cap u * (1+b) := by
    have np : (0:ℝ) < n := by positivity
    field_simp
  unfold cost
  rw [← e,sqrt_mul (by positivity : 0 ≤ π/(rate c u*n))]
  ring
end
end Coupon.SharpIntegral
namespace Coupon.FarSaddle
open Set Metric Real UniformSaddle LogConjugate SaddleArcs SaddleRelative
noncomputable section
variable {n k : ℕ} {a b C u c δ ε : ℝ} {g : List ℕ} {A : List ℝ}
    {x : Ici a → ℝ} {Z : ℂ → ℂ} {α : ℂ}
theorem positive (hu : 0 < u) : 0 < error u := by
  have := FamilyLog.radius_pos hu
  have := FamilyLog.floor_pos hu
  unfold error
  positivity
theorem speed_range (hn : 0 < n) (hk : 2*k ≤ n) :
    1 ≤ speed n k ∧ speed n k ≤ 2 := by
  have p : (k:ℝ) < n := by exact_mod_cast (show k<n by omega)
  have t : 2*(k:ℝ) ≤ n := by exact_mod_cast hk
  rw [speed,le_div_iff₀ (sub_pos.mpr p),div_le_iff₀ (sub_pos.mpr p)]
  constructor <;> linarith
theorem displacement (S : Settings C u c δ ε) (M : Model a u c δ n k g A x Z)
    (i : Ici a) (ha : α ∈ ball (centers a i:ℂ) ε) :
    ‖Complex.exp (Z α) - (speed n k:ℂ)*α‖ ≤
      error u * exp (x i) * exp (-(Complex.exp (Z α)).re) ∧
    7*exp (x i)/8 ≤ (Complex.exp (Z α)).re := by
  obtain ⟨s,lo,_,_,q⟩ := M.bounds.2 i
  obtain ⟨near,st,_⟩ := q α (ball_subset_ball S.inverse ha)
  rw [mem_ball,dist_eq_norm] at near
  have sm : ‖Z α-(x i:ℂ)‖ < 1/32 :=
    near.trans_le ((div_le_self S.dpos.le s).trans (S.small.trans (by norm_num)))
  refine ⟨?_,(AtomStrip.exp_parts _ _ (sm.trans (by norm_num))).1⟩
  have eq := M.count
  have pn := M.positive
  have le : k < n := by omega
  have pl : 0 < (A.length:ℝ) := by exact_mod_cast (by rw [M.length];omega : 0 < A.length)
  have N : (A.length:ℂ) * ((speed n k:ℂ)*α) = n*α := by
    rw [M.length,Nat.cast_sub le.le,speed,Complex.ofReal_div,Complex.ofReal_sub,
      Complex.ofReal_natCast,Complex.ofReal_natCast,← mul_assoc]
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr (by exact_mod_cast le.ne'))]
  have h := FamilyLog.asymptotic S.upos lo A M.range sm 1
  rw [iteratedDeriv_one,st,← N,← mul_sub,norm_mul,Complex.norm_natCast,norm_sub_rev] at h
  simp only [Nat.factorial_one,Nat.cast_one,one_mul,pow_one] at h
  apply (mul_le_mul_iff_right₀ pl).mp
  apply h.trans_eq
  unfold error
  ring
theorem remote (S : Settings C u c δ ε) (M : Model a u c δ n k g A x Z)
    (i : Ici a) (ha : α ∈ ball (centers a i:ℂ) ε) :
    (speed n k)*α.re - 4*error u ≤ (Complex.exp (Z α)).re ∧
    ‖Complex.exp (Z α) - (speed n k:ℂ)*α‖ ≤
      4*error u * exp (2*error u - speed n k*α.re/2) := by
  let t := Complex.exp (Z α)
  have ep := positive S.upos
  obtain ⟨d,h⟩ := displacement S M i ha
  have p : 0 ≤ t.re := by unfold t; linarith [exp_pos (x i)]
  have v : exp (x i) ≤ 4 * exp (t.re/2) := by
    change 7 * exp (x i) / 8 ≤ t.re at h
    linarith [add_one_le_exp (t.re/2)]
  have e : ‖t-(speed n k:ℂ)*α‖ ≤ 4 * error u * exp (-t.re/2) := by
    apply d.trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v ep.le)
      (exp_pos _).le).trans_eq
    change error u * (4 * exp (t.re/2)) * exp (-t.re) = _
    rw [show -t.re/2 = t.re/2 + -t.re by ring,exp_add]
    ring
  have b := (Complex.abs_re_le_norm _).trans
    (e.trans (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by linarith))))
  rw [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at b
  have q : speed n k*α.re - 4*error u ≤ t.re := by linarith [(abs_le.mp b).1]
  refine ⟨q,e.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))⟩
  linarith
open RemoteRoots ContourAnalytic
theorem roots {s : ℝ} {z : ℂ} (hs : 12 ≤ s) (hz : s-1 ≤ z.re) :
    RootTube.Good (envelope s) z := by
  have p := RemoteRoots.small (by linarith : 3 ≤ z.re)
  have q := (RemoteRoots.asymptotic (by linarith : 3 ≤ z.re)).2.2
  refine ⟨mul_ne_zero (Complex.exp_ne_zero _) (norm_pos_iff.mp
    (lt_of_lt_of_le (by norm_num) (up_bound p).2.1)),?_⟩
  have a := norm_sub_norm_le (RemoteRoots.ratio z / Complex.exp (-z)) 1
  rw [norm_one,norm_div] at a
  rw [Complex.norm_exp,Complex.neg_re] at a p
  have b : ‖RemoteRoots.ratio z‖ / exp (-z.re) ≤ 7 := by linarith
  apply ((div_le_iff₀ (exp_pos _)).mp b).trans
  have t : 7 ≤ exp 9 := by linarith [add_one_le_exp 9]
  apply (mul_le_mul_of_nonneg_right t (exp_pos _).le).trans
  rw [← exp_add,envelope]
  exact exp_le_exp.mpr (by linarith)
theorem rotation_est (S : Settings C u c δ ε) (M : Model a u c δ n k g A x Z)
    (i : Ici a) (ha : α ∈ ball (centers a i:ℂ) ε)
    {θ : ℝ} (ht : |θ| ≤ δ/size a i/4) :
    ‖Complex.exp (Z α) * rotation θ - Complex.exp (Z α)‖ ≤ 6 * size a i * |θ| ∧
      6 * size a i * |θ| ≤ 1/4 := by
  obtain ⟨s,_,hi,_,q⟩ := M.bounds.2 i
  have sm := S.small
  have sd := (div_le_self S.dpos.le s)
  have tiny : |θ| ≤ 1 := by linarith
  have m := (q α (ball_subset_ball S.inverse ha)).1
  rw [mem_ball,dist_eq_norm] at m
  have hb := AtomStrip.exp_close (x i) (Z α) (by linarith)
  have h := norm_sub_norm_le (Complex.exp (Z α)) (exp (x i):ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)] at h
  have up : ‖Complex.exp (Z α)‖ ≤ 3 * size a i := by linarith
  have e : ‖(θ:ℂ) * Complex.I‖ = |θ| := by simp
  have v := Complex.norm_exp_sub_one_le (x := (θ:ℂ) * Complex.I) (e.trans_le tiny)
  rw [e] at v
  refine ⟨?_,?_⟩
  · rw [← mul_sub_one,rotation,norm_mul]
    exact (mul_le_mul up v (norm_nonneg _) (by linarith)).trans_eq (by ring)
  · have d := (le_div_iff₀ (by linarith : 0 < size a i)).mp
      (show |θ| * 4 ≤ δ/size a i by linarith)
    nlinarith
theorem arc (S : Settings C u c δ ε) (M : Model a u c δ n k g A x Z)
    (i : Ici a) (ha : α ∈ ball (centers a i:ℂ) ε)
    (hs : 12 ≤ speed n k * α.re)
    (h : 4*error u * exp (2*error u - speed n k*α.re/2) ≤ 1/4) :
    let s := speed n k * α.re
    RootTube.Good (envelope s) (‖Complex.exp (Z α)‖:ℂ) ∧
    ∀ θ : ℝ, |θ| ≤ δ/size a i/4 →
      RootTube.Good (envelope s) (Complex.exp (Z α) * rotation θ) ∧
      ‖Complex.exp (Z α) * rotation θ - (speed n k:ℂ)*α‖ ≤
        6 * size a i * |θ| + 4*error u * exp (2*error u - s/2) := by
  intro s
  have t := (remote S M i ha).2
  have l := (Complex.abs_re_le_norm _).trans (t.trans h)
  rw [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at l
  refine ⟨roots hs ?_,?_⟩
  · rw [Complex.ofReal_re]
    unfold s
    linarith [(abs_le.mp l).1,Complex.re_le_norm (Complex.exp (Z α))]
  intro θ ht
  obtain ⟨y,m⟩ := rotation_est S M i ha ht
  refine ⟨roots hs ?_,(norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (Z α)) _).trans
    (add_le_add y t)⟩
  have v := (Complex.abs_re_le_norm _).trans (y.trans m)
  rw [Complex.sub_re] at v
  unfold s
  linarith [(abs_le.mp v).1,(abs_le.mp l).1]
end
end Coupon.FarSaddle
namespace Coupon.MovingGaussian
open Real Set Metric UniformSaddle LogConjugate ContourAnalytic SaddleArcs SaddleRelative
open PairContour FarSaddle ArcGaussian
noncomputable section
variable {a C u c δ ε : ℝ} {n l j : ℕ} {g h : List ℕ} {A P : List ℝ}
    {x y : Ici a → ℝ} {Z Y : ℂ → ℂ} {α : ℂ}
theorem inside (S : Settings C u c δ ε) (M : Model a u c δ n l g A x Z)
    (i : Ici a) (ha : α ∈ ball (centers a i:ℂ) ε)
    {θ : ℝ} (ht : |θ| ≤ δ / size a i / 4) :
    ‖integrand (B A) (B A) (Complex.exp ∘ Z) n α θ‖ ≤
      exp (-(rate c u*(n*size a i))*θ^2) := by
  have hp := (M.bounds.2 i).1
  have lA : A.length ≤ n := by rw [M.length]; omega
  apply (central_decay S.upos S.dpos S.small S.third M.positive M.range lA M.bounds i
    (ball_subset_ball S.inverse ha) θ ht).trans
  have hc := S.cpos
  apply exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right (show rate c u ≤ c/8 from min_le_left _ _)
    (show 0 ≤ (n:ℝ)*size a i by
      have : 0 < size a i := by linarith
      positivity)
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg θ)]
theorem outside (a : ℝ) (S : Settings C u c δ ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ Outside a C u c δ η := by
  obtain ⟨η,hη,le,H⟩ := OuterUniform.outside (a:=a) S (show 0 < δ/8 from by have := S.dpos; positivity)
  refine ⟨η,hη,le,?_⟩
  intro n l j g h A P x y Z Y M N i hi α ha θ ht tt
  obtain ⟨s,p,hp,hj,e⟩ := representation N
  have m := (M.bounds.2 i).1
  have b := (scales i m (ball_subset_ball le ha) S.half).2.1
  have f : δ/8 ≤ (1+α.re)*|θ| := by
    have q := (div_le_iff₀ (by linarith : 0 < size a i)).mp (show δ/size a i ≤ |θ| * 4 by linarith)
    nlinarith only [q,mul_le_mul_of_nonneg_right b (abs_nonneg θ)]
  have z := H M α ⟨i,hi,ha⟩ θ f tt s p hp hj
  dsimp only at z
  rw [radial hp (norm_nonneg _),← e] at z
  apply z.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  have hp : 0 ≤ beta u := by have := S.upos; unfold beta; positivity
  have hpos : 0 < size a i := by linarith
  have e := mul_le_mul_of_nonneg_right (show rate c u ≤ beta u/8 from min_le_right _ _)
    (show 0 ≤ (n:ℝ)*size a i by positivity)
  have u' : rate c u*(n*size a i) ≤ (n:ℝ)*(beta u/4)*(1+α.re) := by
    nlinarith only [e,mul_le_mul_of_nonneg_left b (show 0 ≤ (n:ℝ)*(beta u/4) by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right u' (sq_nonneg θ)]
theorem normalize {L : ℝ} (S : Settings C u c δ ε) (M : Model a u c δ n l g A x Z)
    (big : 1/(π*c) ≤ n) (large : 4 * constant C u c δ ^ 2 < n)
    (i : Ici a) (hi : centers a i ≤ C*log n)
    (ha : α ∈ ball (centers a i:ℂ) ε) (hl : 0 ≤ L)
    {Q : ℂ → ℂ}
    (h : ∀ θ : ℝ, |θ| ≤ π →
      ‖integrand (B A) Q (Complex.exp ∘ Z) n α θ‖ ≤
        L * exp (-(rate c u*(n*size a i))*θ^2)) :
    ‖IB (B A) Q n (Complex.exp ∘ Z) α / IB (B A) (B A) n (Complex.exp ∘ Z) α‖ ≤
    L * SharpIntegral.cost u c 0 := by
  let R := (n:ℝ)*size a i
  have pn := M.positive
  have sp : 0 < size a i := by linarith [(M.bounds.2 i).1]
  have rp := ArcGaussian.positive S
  have rn : 0 < R := by unfold R;positivity
  have up := mass _ _ _ _ _ hl (mul_pos rp rn) h
  have down := SharpIntegral.inverse S M big large hi i le_rfl ha
  rw [norm_div,div_eq_mul_inv]
  apply (mul_le_mul up down (by positivity) (by positivity)).trans_eq
  have e : π/(rate c u*R) * (cap u*n*(1+centers a i)) =
      π / rate c u * cap u * (1+0) := by
    rw [show cap u*n*(1+centers a i)=cap u*R from mul_assoc _ _ _]
    field_simp
    ring
  unfold SharpIntegral.cost
  rw [← e,sqrt_mul (by positivity : 0 ≤ π/(rate c u*R))]
  ring
theorem transfer {L η : ℝ} (S : Settings C u c δ ε) (M : Model a u c δ n l g A x Z)
    (N : Model a u c δ n j h P y Y) (le : η ≤ ε) (H : Outside a C u c δ η)
    (big : 1/(π*c) ≤ n) (large : 4 * constant C u c δ ^ 2 < n)
    (i : Ici a) (hi : centers a i ≤ C*log n)
    (ha : α ∈ ball (centers a i:ℂ) η) (hl : 0 ≤ L)
    (hc : ∀ θ : ℝ, |θ| ≤ δ/size a i/4 →
      ‖B P (Complex.exp (Z α) * rotation θ)‖ ≤ L * ‖B A (Complex.exp (Z α) * rotation θ)‖)
    (hr : ‖B P (‖Complex.exp (Z α)‖:ℂ)‖ ≤ L * ‖B A (‖Complex.exp (Z α)‖:ℂ)‖) :
    ‖IB (B A) (B P) n (Complex.exp ∘ Z) α / IB (B A) (B A) n (Complex.exp ∘ Z) α‖ ≤
      L * SharpIntegral.cost u c 0 := by
  have v := ball_subset_ball le ha
  apply normalize S M big large i hi v hl
  intro θ ht
  rcases le_total |θ| (δ/size a i/4) with t|t
  · exact multiply _ _ _ _ _ _ hl (hc θ t) (MovingGaussian.inside S M i v t)
  · apply (H M N i hi α ha θ t ht).trans
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    by_cases z : B A (‖Complex.exp (Z α)‖:ℂ) = 0
    · rw [z,norm_zero,div_zero];exact hl
    · exact (div_le_iff₀ (norm_pos_iff.mpr z)).mpr hr
theorem half {s : ℝ} (hs : 12 ≤ s) : envelope s ≤ 1/2 := by
  rw [envelope,← neg_sub,exp_neg,inv_eq_one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  linarith [add_one_le_exp (s-10)]
theorem factor {u c s : ℝ} (hs : 12 ≤ s) {z : ℂ}
    (hz : RootTube.Good (envelope s) z) {k i m : ℕ}
    (M : Model a u c δ n k (TailTrace.rest g (m-2*k)) A x Z)
    (N : Model a u c δ n (k+2*i) (TailTrace.rest g (m-2*(k+2*i))) P y Y)
    (hk : 2*(k+2*i) ≤ m) :
    ‖B P z‖ ≤ 4 * envelope s ^ (2*i) * ‖B A z‖ := by
  have e := half hs
  apply (PairedExtension.compare M N hk hz (by linarith)).trans
  have p : 2/(1-envelope s) ≤ 4 := by rw [div_le_iff₀ (by linarith)];linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p (by unfold envelope;positivity)) (norm_nonneg _)
theorem pair {η : ℝ} {k i m : ℕ} (S : Settings C u c δ ε)
    (M : Model a u c δ n k (TailTrace.rest g (m-2*k)) A x Z)
    (N : Model a u c δ n (k+2*i) (TailTrace.rest g (m-2*(k+2*i))) P y Y)
    (hk : 2*(k+2*i) ≤ m) (le : η ≤ ε) (H : Outside a C u c δ η)
    (big : 1/(π*c) ≤ n) (large : 4 * constant C u c δ ^ 2 < n)
    (j : Ici a) (hj : centers a j ≤ C*log n)
    (ha : α ∈ ball (centers a j:ℂ) η) (hs : 12 ≤ speed n k * α.re)
    (h : 4*error u * exp (2*error u - speed n k*α.re/2) ≤ 1/4) :
    ‖KernelPatch.ratio A P n Z α‖ ≤
      4 * SharpIntegral.cost u c 0 * envelope (speed n k * α.re) ^ (2*i) := by
  obtain ⟨d,e⟩ := arc S M j (ball_subset_ball le ha) hs h
  rw [KernelPatch.ratio,mul_right_comm (4:ℝ) (SharpIntegral.cost u c 0)]
  apply transfer S M N le H big large j hj ha (by unfold envelope;positivity)
  · exact fun θ ht => factor hs (e θ ht).1 M N hk
  · exact factor hs d M N hk
end
end Coupon.MovingGaussian
namespace Coupon.RootPower
open Real RemoteRoots RootTube FarSaddle PairedExtension
noncomputable section
theorem power (j : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ u : ℂ, ‖u‖ ≤ exp 10 → ‖u^j-1‖ ≤ D * ‖u-1‖ := by
  induction j with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    simp
  | succ j ih =>
    obtain ⟨D,hd,m⟩ := ih
    refine ⟨D*exp 10+1,by have := exp_pos 10; nlinarith,?_⟩
    intro u hu
    rw [pow_succ,show u^j*u-1=(u^j-1)*u+(u-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact (add_le_add_left (mul_le_mul (m u hu) hu (norm_nonneg _)
      (mul_nonneg (by linarith) (norm_nonneg _))) _).trans_eq (by ring)
theorem at_point {σ z : ℂ} (hs : 12 ≤ σ.re) (hd : ‖z-σ‖ ≤ 1) :
    ‖ratio z * Complex.exp σ‖ ≤ exp 10 ∧
      ‖ratio z * Complex.exp σ - 1‖ ≤ 24 * envelope σ.re + 2 * ‖z-σ‖ := by
  have r := (Complex.abs_re_le_norm _).trans hd
  rw [Complex.sub_re] at r
  have a : σ.re - 1 ≤ z.re := by linarith [(abs_le.mp r).1]
  have p := roots hs a
  constructor
  · rw [norm_mul,Complex.norm_exp]
    apply (mul_le_mul_of_nonneg_right p.2 (exp_pos _).le).trans_eq
    rw [envelope,← exp_add,sub_add_cancel]
  have e := (asymptotic (show 3 ≤ z.re by linarith)).2.2
  have b : ratio z * Complex.exp σ - 1 =
      (ratio z / Complex.exp (-z) - 1)*Complex.exp (σ-z) +
        (Complex.exp (σ-z) - 1) := by
    rw [Complex.exp_sub,Complex.exp_neg]
    have := Complex.exp_ne_zero z
    field_simp
    ring
  rw [b]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_mul,Complex.norm_exp,Complex.sub_re]
    apply (mul_le_mul_of_nonneg_right e (exp_pos _).le).trans
    rw [mul_assoc,← exp_add,envelope]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
  · rw [norm_sub_rev z σ]
    exact Complex.norm_exp_sub_one_le (by rwa [norm_sub_rev])
theorem remainder {v : ℝ} {z : ℂ} (h : Good v z) (hv : v ≤ 1) (r : ℕ) :
    ‖remFactor z r - 1‖ ≤ v := by
  have p := (norm_nonneg _).trans h.2
  unfold remFactor
  split
  · simpa using p
  next e =>
    rw [add_sub_cancel_left,norm_pow,norm_neg]
    apply (pow_le_pow_left₀ (norm_nonneg _) h.2 _).trans
    simpa using pow_le_pow_of_le_one p hv (show 1 ≤ r by omega)
open Set SaddleArcs SaddleRelative TailTrace
theorem local_bound (j : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ σ z : ℂ, 12 ≤ σ.re → ‖z-σ‖ ≤ 1 → Good (envelope σ.re) z →
    ∀ l p : ℕ, ‖(ratio z * Complex.exp σ)^j * remFactor z p - remFactor z l‖ ≤
      L * (envelope σ.re + ‖z-σ‖) * ‖remFactor z l‖ := by
  obtain ⟨D,hd,e⟩ := power j
  refine ⟨2*(48*D+2),by linarith,?_⟩
  intro σ z hs ht hz l p
  have v := MovingGaussian.half hs
  have q : 0 ≤ envelope σ.re := (exp_pos _).le
  have d : 0 ≤ D := by linarith
  have m := (control hz (by linarith) p).2
  have b := (control hz (by linarith) l).1
  obtain ⟨y,t⟩ := at_point hs ht
  have c := (e _ y).trans (mul_le_mul_of_nonneg_left t d)
  let w := (ratio z * Complex.exp σ)^j
  rw [show w * remFactor z p - remFactor z l =
    (w-1)*remFactor z p + ((remFactor z p - 1)-(remFactor z l - 1)) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  apply (add_le_add (mul_le_mul c m (norm_nonneg _) (by positivity))
    ((norm_sub_le _ _).trans (add_le_add (remainder hz (by linarith) p)
      (remainder hz (by linarith) l)))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (show 1/2 ≤ ‖remFactor z l‖ by linarith)
    (by positivity))
  nlinarith only [norm_nonneg (z-σ),mul_nonneg d (norm_nonneg (z-σ))]
theorem bound (i : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ {a u c δ : ℝ} {n k m : ℕ} {g : List ℕ} {A P : List ℝ}
      {x y : Ici a → ℝ} {Z Y : ℂ → ℂ},
    Model a u c δ n k (rest g (m-2*k)) A x Z →
    Model a u c δ n (k+2*i) (rest g (m-2*(k+2*i))) P y Y →
    2*(k+2*i) ≤ m → ∀ σ z : ℂ, 12 ≤ σ.re → ‖z-σ‖ ≤ 1 → Good (envelope σ.re) z →
    ‖(Complex.exp σ)^(2*i)*B P z - B A z‖ ≤
      L * (envelope σ.re + ‖z-σ‖) * ‖B A z‖ := by
  obtain ⟨L,hL,T⟩ := local_bound (2*i)
  refine ⟨L,hL,?_⟩
  intro a u c δ n k m g A P x y Z Y M N hk σ z hs ht hz
  let r := Coupon.coverProduct (Complex.exp z-1) g * largeRoot z^m * ratio z^k
  rw [PairedExtension.expand N hk hz.1,PairedExtension.expand M (by omega) hz.1,pow_add]
  have h := mul_le_mul_of_nonneg_left (T σ z hs ht hz (m-2*k) (m-2*(k+2*i))) (norm_nonneg r)
  rw [← norm_mul,mul_left_comm ‖r‖,← norm_mul] at h
  apply le_trans _ h
  apply le_of_eq
  congr 1
  unfold r
  rw [mul_pow]
  ring
end
end Coupon.RootPower
namespace Coupon.FirstMoment
open Real Set Metric UniformSaddle LogConjugate ContourAnalytic SaddleArcs SaddleRelative
open PairContour FarSaddle ArcGaussian
noncomputable section
variable {a C u c δ ε : ℝ} {n l j : ℕ} {g h : List ℕ} {A P : List ℝ}
    {x y : Ici a → ℝ} {Z Y : ℂ → ℂ} {α : ℂ}
theorem difference (P Q t : ℂ → ℂ) (n : ℕ) (α w : ℂ) (θ : ℝ) :
    integrand P (fun z => w*Q z-P z) t n α θ =
      w * integrand P Q t n α θ - integrand P P t n α θ := by
  unfold integrand
  ring
theorem linear (A P : List ℝ) (t : ℂ → ℂ) (n : ℕ) (α w : ℂ) :
    IB (B A) (fun z => w*B P z-B A z) n t α =
      w * IB (B A) (B P) n t α - IB (B A) (B A) n t α := by
  have e (Q : List ℝ) : Continuous (integrand (B A) (B Q) t n α) := by
    have h := (SaddleArcs.entire Q).continuous
    unfold integrand rotation phase
    simp only [div_eq_mul_inv]
    fun_prop
  have f : Continuous (fun θ => w * integrand (B A) (B P) t n α θ) := continuous_const.mul (e P)
  unfold IB
  simp_rw [difference]
  rw [intervalIntegral.integral_sub (f.intervalIntegrable _ _)
    ((e A).intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  ring
theorem moment {s p D : ℝ} (hs : 0 < s) (hp : 0 < p) (hd : 0 ≤ D) (θ : ℝ) :
    (D+s*|θ|) * exp (-(2*p)*θ^2) ≤
      (D+s/√p) * exp (-p*θ^2) := by
  have r := sqrt_pos_of_pos hp
  have t : √p*|θ| ≤ exp (p*θ^2) := by
    apply le_trans _ (add_one_le_exp _)
    have e : (√p*|θ|)^2 = p*θ^2 := by rw [mul_pow,sq_sqrt hp.le,sq_abs]
    nlinarith only [e,sq_nonneg (√p*|θ| - 1)]
  have z : s*|θ| ≤ s/√p*exp (p*θ^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left t (show 0 ≤ s/√p by positivity))
    field_simp
    exact le_rfl
  have d := mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity : 0 ≤ p*θ^2)) hd
  rw [mul_one] at d
  apply (mul_le_mul_of_nonneg_right (add_le_add d z) (exp_pos _).le).trans_eq
  rw [← add_mul,mul_assoc,← exp_add]
  congr 2
  ring
theorem width {s p x b : ℝ} (hs : 0 < s) (hp : 0 < p) (hx : 0 < x)
    (h : s ≤ b) :
    s / √(p*(x*s)) ≤ √(b/(p*x)) := by
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,sq_sqrt (by positivity)]
  field_simp
  exact h
theorem normalize {L p : ℝ} (rp : 0 < p) (S : Settings C u c δ ε) (M : Model a u c δ n l g A x Z)
    (big : 1/(π*c) ≤ n) (large : 4 * constant C u c δ ^ 2 < n)
    (i : Ici a) (hi : centers a i ≤ C*log n)
    (ha : α ∈ ball (centers a i:ℂ) ε) (hl : 0 ≤ L)
    {Q : ℂ → ℂ}
    (h : ∀ θ : ℝ, |θ| ≤ π →
      ‖integrand (B A) Q (Complex.exp ∘ Z) n α θ‖ ≤
        L * exp (-(p*(n*size a i))*θ^2)) :
    ‖IB (B A) Q n (Complex.exp ∘ Z) α / IB (B A) (B A) n (Complex.exp ∘ Z) α‖ ≤
    L * (1/(2*π) * 2 * √(π / p * cap u * (1+0))) := by
  let R := (n:ℝ)*size a i
  have pn := M.positive
  have sp : 0 < size a i := by linarith [(M.bounds.2 i).1]
  have rn : 0 < R := by unfold R;positivity
  have up := mass _ _ _ _ _ hl (mul_pos rp rn) h
  have down := SharpIntegral.inverse S M big large hi i le_rfl ha
  rw [norm_div,div_eq_mul_inv]
  apply (mul_le_mul up down (by positivity) (by positivity)).trans_eq
  have e : π/(p*R) * (cap u*n*(1+centers a i)) =
      π / p * cap u * (1+0) := by
    rw [show cap u*n*(1+centers a i)=cap u*R from mul_assoc _ _ _]
    field_simp
    ring
  rw [← e,sqrt_mul (by positivity : 0 ≤ π/(p*R))]
  ring
theorem transfer {L D : ℝ} {w : ℂ} (S : Settings C u c δ ε) (M : Model a u c δ n l g A x Z)
    (big : 1/(π*c) ≤ n) (large : 4 * constant C u c δ ^ 2 < n)
    (i : Ici a) (hi : centers a i ≤ C*log n)
    (ha : α ∈ ball (centers a i:ℂ) ε) (hl : 0 ≤ L) (hd : 0 ≤ D)
    (h : ∀ θ : ℝ, |θ| ≤ π →
      ‖integrand (B A) (fun z => w*B P z-B A z) (Complex.exp ∘ Z) n α θ‖ ≤
        L * (D + size a i * |θ|) * exp (-(rate c u*(n*size a i))*θ^2)) :
    ‖w * KernelPatch.ratio A P n Z α - 1‖ ≤
    L * (D + √((1+C*log n)/(rate c u/2*n))) * SharpIntegral.cost u c 1 := by
  have pn := M.positive
  have sp : 0 < size a i := by linarith [(M.bounds.2 i).1]
  have rp : 0 < rate c u/2 := half_pos (ArcGaussian.positive S)
  have ne := (IntegralGrowth.uniform S M big large hi i le_rfl ha).1
  have e : SharpIntegral.cost u c 1 =
      1/(2*π) * 2 * √(π / (rate c u/2) * cap u * (1+0)) := by
    unfold SharpIntegral.cost
    congr 2
    ring
  have eq : w * KernelPatch.ratio A P n Z α - 1 =
      IB (B A) (fun z => w*B P z-B A z) n (Complex.exp ∘ Z) α /
        IB (B A) (B A) n (Complex.exp ∘ Z) α := by
    rw [linear,sub_div,div_self ne,KernelPatch.ratio,mul_div_assoc]
  rw [eq,e]
  apply normalize rp S M big large i hi ha (by positivity)
  intro θ ht
  apply (h θ ht).trans
  rw [mul_assoc L,mul_assoc L]
  apply mul_le_mul_of_nonneg_left _ hl
  have e₀ : (rate c u*(n*size a i)) = 2*(rate c u/2*(n*size a i)) := by ring
  rw [e₀]
  exact (moment sp (by positivity) hd θ).trans (mul_le_mul_of_nonneg_right
    (add_le_add (le_refl _) (width sp rp (by positivity) (add_le_add (le_refl _) hi))) (exp_pos _).le)
end
end Coupon.FirstMoment
namespace Coupon.RatioApprox
open Real Set Metric UniformSaddle LogConjugate ContourAnalytic SaddleArcs SaddleRelative
open PairContour FarSaddle ArcGaussian
noncomputable section
variable {a C u c δ ε : ℝ} {n l j : ℕ} {g h : List ℕ} {A P : List ℝ}
    {x y : Ici a → ℝ} {Z Y : ℂ → ℂ} {α : ℂ}
open MovingGaussian
theorem external {η : ℝ} {k i m : ℕ}
    (M : Model a u c δ n k (TailTrace.rest g (m-2*k)) A x Z)
    (N : Model a u c δ n (k+2*i) (TailTrace.rest g (m-2*(k+2*i))) P y Y)
    (hk : 2*(k+2*i) ≤ m) (H : Outside a C u c δ η)
    (j : Ici a) (hj : centers a j ≤ C*log n)
    (ha : α ∈ ball (centers a j:ℂ) η) {σ : ℂ} (hs : 12 ≤ σ.re)
    (hz : RootTube.Good (envelope σ.re) (‖Complex.exp (Z α)‖:ℂ))
    {θ : ℝ} (ht : δ/size a j/4 ≤ |θ|) (hu : |θ| ≤ π) :
    ‖integrand (B A) (fun z => Complex.exp σ^(2*i)*B P z-B A z) (Complex.exp ∘ Z) n α θ‖ ≤
    (4 * exp 10 ^ (2*i) + 1) * exp (-(rate c u*(n*size a j))*θ^2) := by
  rw [FirstMoment.difference]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_pow,Complex.norm_exp,add_mul,one_mul]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left (H M N j hj α ha θ ht hu) (by positivity)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    have h : ‖B P (‖Complex.exp (Z α)‖:ℂ)‖ / ‖B A (‖Complex.exp (Z α)‖:ℂ)‖ ≤
        4 * envelope σ.re ^ (2*i) := by
      by_cases e : B A (‖Complex.exp (Z α)‖:ℂ) = 0
      · rw [e,norm_zero,div_zero];unfold envelope;positivity
      exact (div_le_iff₀ (norm_pos_iff.mpr e)).mpr (factor hs hz M N hk)
    apply (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
    rw [mul_left_comm,← mul_pow,envelope,← exp_add,show σ.re+(10-σ.re)=10 by ring]
  apply (H M M j hj α ha θ ht hu).trans
  exact mul_le_of_le_one_left (exp_pos _).le (div_self_le_one _)
theorem exterior {t L D s θ δ : ℝ} (ps : 0 < s) (pd : 0 < δ)
    (ht : δ/s/4 ≤ |θ|) (hl : 0 ≤ L) (hd : 0 ≤ D) (p : 0 ≤ t) :
    L ≤ (t + L * (4/δ)) * (D + s * |θ|) := by
  have h := (div_le_iff₀ ps).mp (show δ/s ≤ |θ| * 4 by linarith)
  have v : 1 ≤ 4/δ * (s * |θ|) := by field_simp;linarith
  apply le_trans (b := L * (4/δ) * (s * |θ|))
  · rw [mul_assoc]; exact le_mul_of_one_le_right hl v
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
theorem approximation (S : Settings C u c δ ε) (i : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {a η : ℝ} {k m n : ℕ} {g : List ℕ} {A P : List ℝ}
      {x y : Ici a → ℝ} {Z Y : ℂ → ℂ} {α : ℂ},
    Model a u c δ n k (TailTrace.rest g (m-2*k)) A x Z →
    Model a u c δ n (k+2*i) (TailTrace.rest g (m-2*(k+2*i))) P y Y →
    2*(k+2*i) ≤ m → η ≤ ε → Outside a C u c δ η →
    1/(π*c) ≤ n → 4 * constant C u c δ ^ 2 < n →
    ∀ j : Ici a, centers a j ≤ C*log n →
    α ∈ ball (centers a j:ℂ) η → 12 ≤ speed n k * α.re →
    4*error u * exp (2*error u - speed n k*α.re/2) ≤ 1/4 →
    ‖(Complex.exp ((speed n k:ℂ)*α))^(2*i) * KernelPatch.ratio A P n Z α - 1‖ ≤
      K * (envelope (speed n k * α.re) + 4*error u * exp (2*error u - speed n k*α.re/2)
        + √((1+C*log n)/(rate c u/2*n))) := by
  obtain ⟨L,hL,T⟩ := RootPower.bound i
  let R := 4 * exp 10 ^ (2*i) + 1
  let W := 6*L + R * (4/δ)
  have pd := S.dpos
  have pr : 0 < R := by unfold R; positivity
  have pw : 0 < W := by unfold W; positivity
  refine ⟨W * SharpIntegral.cost u c 1, by unfold SharpIntegral.cost;positivity,?_⟩
  intro a η k m n g A P x y Z Y α M N hk le H big large j hj ha hs h
  let σ := (speed n k:ℂ)*α
  have eq : σ.re = speed n k * α.re := by simp [σ]
  let d := 4*error u * exp (2*error u - speed n k*α.re/2)
  let D := envelope (speed n k * α.re) + d
  have ed := FarSaddle.positive S.upos
  have dd : 0 ≤ d := by unfold d; positivity
  have pe : 0 ≤ envelope (speed n k * α.re) := (exp_pos _).le
  have pt : 0 ≤ D := add_nonneg pe dd
  have v := ball_subset_ball le ha
  have ps : 0 < size a j := by linarith [(M.bounds.2 j).1]
  obtain ⟨e,f⟩ := arc S M j v hs h
  rw [mul_right_comm W]
  apply FirstMoment.transfer S M big large j hj v pw.le pt
  intro θ ht
  rcases le_total |θ| (δ/size a j/4) with t|t
  · obtain ⟨hz,b⟩ := f θ t
    have y := (rotation_est S M j v t).2
    have r := T M N hk σ (Complex.exp (Z α) * rotation θ) (by rwa [eq]) (b.trans (by linarith)) (by rwa [eq])
    rw [eq] at r
    apply ArcGaussian.multiply _ _ _ _ _ _ (by positivity) _ (MovingGaussian.inside S M j v t)
    apply r.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply le_trans (b := (6*L) * (D + size a j * |θ|))
    · unfold D
      unfold d at dd ⊢
      rw [mul_assoc 6, mul_left_comm 6 L]
      apply mul_le_mul_of_nonneg_left _ hL.le
      linarith
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have z := external M N hk H j hj ha (σ:=σ) (by rwa [eq]) (by rwa [eq]) t ht
    exact z.trans (mul_le_mul_of_nonneg_right (exterior ps pd t pr.le pt (by positivity)) (exp_pos _).le)
end
end Coupon.RatioApprox
namespace Coupon.MovingFit
open Real Set Metric Filter UniformSaddle LogConjugate ContourAnalytic SaddleArcs SaddleRelative
open PairContour FarSaddle ArcGaussian MovingGaussian TubeInterpolation TailTrace TailKernel
open scoped Topology
noncomputable section
variable {a u c δ ε η : ℝ} {r n k m i : ℕ} {g : List ℕ} {z : ℂ}
theorem grows (a : ℝ) (hr : 0 < r) : Tendsto (floor a r) atTop atTop := by
  have h : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_atTop.2 fun b => by
    filter_upwards [h.eventually (eventually_ge_atTop ((2*(b+1)-a)*r))] with n hn
    unfold floor
    linarith [(le_div_iff₀ (show (0:ℝ)<r by positivity)).mpr hn]
theorem vanishes (a u c : ℝ) (hr : 0 < r) :
    Tendsto (offset u ∘ floor a r) atTop (𝓝 0) ∧
    Tendsto (total a u c r) atTop (𝓝 0) := by
  have l := grows a hr
  have v : Tendsto (envelope ∘ floor a r) atTop (𝓝 0) := by
    apply tendsto_exp_atBot.comp
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [l.eventually (eventually_ge_atTop (10-b))] with n hn
    change 10-floor a r n ≤ b
    linarith
  have d : Tendsto (fun n => exp (2*error u - floor a r n/2)) atTop (𝓝 0) := by
    apply tendsto_exp_atBot.comp
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [l.eventually (eventually_ge_atTop (2*(2*error u-b)))] with n hn
    change 2*error u-floor a r n/2 ≤ b
    linarith
  have t : Tendsto (offset u ∘ floor a r) atTop (𝓝 0) := by
    have p := d.const_mul (4*error u)
    rw [mul_zero] at p
    exact p
  have g : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have o : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine ⟨t,?_⟩
  have y := ((o.add g).div_const (rate c u/2)).sqrt
  have b := (v.add t).add y
  simp only [zero_add,zero_div,sqrt_zero] at b
  apply b.congr'
  filter_upwards with n
  simp only [total,Function.comp_apply,one_mul]
  congr 2
  ring
theorem lower (hn : 0 < n) (hk : 2*k ≤ n) (ht : 12 ≤ floor a r n)
    (le : η ≤ 1/2) {y : ℝ} (hy : y ∈ interval a r n) (hz : z ∈ ball (y:ℂ) η) :
    1 ≤ y ∧ floor a r n ≤ speed n k * z.re := by
  have b := hy.1
  change (a+log n/r)/2 ≤ y at b
  have t := (Complex.abs_re_le_norm _).trans (show ‖z-(y:ℂ)‖ ≤ η by
    rw [← dist_eq_norm];exact (mem_ball.mp hz).le)
  rw [Complex.sub_re,Complex.ofReal_re] at t
  have m : floor a r n ≤ z.re := by unfold floor;linarith [(abs_le.mp t).1]
  refine ⟨by unfold floor at ht;linarith, m.trans ?_⟩
  exact le_mul_of_one_le_left (by linarith) (speed_range hn hk).1
theorem estimates (hs : floor a r n ≤ speed n k * z.re) :
    ‖weight n k z‖ ≤ bound n k z ∧ bound n k z ≤ exp ((11-a/2)-log n/(2*r)) := by
  rw [weight,bound,Complex.norm_exp,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,envelope,exp_le_exp,exp_le_exp]
  unfold floor at hs
  constructor
  · linarith
  · rw [show log n / (2*r) = log n/r/2 by ring]
    linarith
theorem monotone (hu : 0 < u) {x y : ℝ} (h : x ≤ y) :
    envelope y ≤ envelope x ∧ offset u y ≤ offset u x := by
  have := FarSaddle.positive hu
  unfold envelope offset
  refine ⟨exp_le_exp.mpr (by linarith),mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith)) (by positivity)⟩
theorem family (a : ℝ) (hr : 0 < r) :
    ∃ (η D : ℝ) (E : ℕ → ℕ → ℝ), 0 < η ∧ η ≤ 1/2 ∧ 0 ≤ D ∧
    (∀ i, Tendsto (E i) atTop (𝓝 0)) ∧
    ∀ᶠ n : ℕ in atTop, 12 ≤ floor a r n ∧
    ∀ (g : List ℕ) (m k i : ℕ),
      SaddleFamily.even g → m%2=0 → 2*(k+2*i) ≤ m → n = m+g.sum →
      ∃ f, Fit a η D E r n k m i g f := by
  obtain ⟨u,c,δ,ε,S,H⟩ := choose_settings (by norm_num : (1:ℝ)/2<1) (by norm_num : (0:ℝ)<1)
  obtain ⟨η,ep,le,out⟩ := MovingGaussian.outside 1 S
  choose L pl approx using RatioApprox.approximation S
  obtain ⟨e,t⟩ := vanishes a u c hr
  have small := le.trans S.half
  refine ⟨η,4*SharpIntegral.cost u c 0,fun i n => L i * total a u c r n,ep,small,
    by unfold SharpIntegral.cost;positivity,fun i => ?_,?_⟩
  · simpa only [mul_zero] using t.const_mul (L i)
  have grow := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [grow.eventually (eventually_ge_atTop (1/(π*c))),
    grow.eventually (eventually_gt_atTop (4 * constant 1 u c δ ^ 2)),
    (grows a hr).eventually (eventually_ge_atTop 12),
    e.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    eventually_gt_atTop 0] with n big large ht h hn
  refine ⟨ht,?_⟩
  intro g m k i hg he hs eq
  have valid (j : ℕ) (hj : 2*j ≤ m) :
      ∃ A x Z, Model 1 u c δ n j (rest g (m-2*j)) A x Z := by
    refine H j _ ?_ n hn (by rw [rest_sum]; omega)
    intro l hl
    unfold rest at hl
    split at hl
    · exact hg l hl
    · rcases List.mem_cons.mp hl with rfl|hl
      · constructor <;> omega
      · exact hg l hl
  obtain ⟨A,x,Z,M⟩ := valid k (by omega)
  have other : ∃ P y Y, Model 1 u c δ n (k+2*i) (rest g (m-2*(k+2*i))) P y Y ∧
      (i=0 → P=A) := by
    by_cases hi : i=0
    · subst i
      simp only [Nat.mul_zero,add_zero]
      exact ⟨A,x,Z,M,fun _ => rfl⟩
    obtain ⟨P,y,Y,N⟩ := valid (k+2*i) hs
    exact ⟨P,y,Y,N,fun f => (hi f).elim⟩
  obtain ⟨P,y,Y,N,zero⟩ := other
  have lt : constant 1 u c δ ^ 2 < n := by
    change 4 * constant 1 u c δ ^ 2 < n at large
    nlinarith [sq_nonneg (constant 1 u c δ)]
  have sub {s : ℝ} (b : s ∈ interval a r n) : ball (s:ℂ) η ⊆ window 1 1 ε n := by
    intro z hz
    exact ⟨⟨s,(lower hn (by omega : 2*k ≤ n) ht small b hz).1⟩,
      b.2.trans (one_mul _).ge, ball_subset_ball le hz⟩
  refine ⟨KernelPatch.ratio A P n Z,?_,fun d hd =>
    KernelPatch.grid S M N lt d (sub hd (mem_ball_self ep))⟩
  intro s b
  refine ⟨(holomorphic S M lt _ (entire P)).2.2.differentiableOn.mono (sub b),
    KernelPatch.real S M P (sub b (mem_ball_self ep)),?_⟩
  intro z hz
  obtain ⟨low,v⟩ := lower hn (by omega : 2*k ≤ n) ht small b hz
  let j : Ici (1:ℝ) := ⟨s,low⟩
  have hj : centers 1 j ≤ 1 * log n := b.2.trans (one_mul _).ge
  obtain ⟨b₁,b₂⟩ := monotone S.upos v
  have d := b₂.trans h
  refine ⟨?_,MovingGaussian.pair S M N hs le out big large j hj hz (ht.trans v) d,?_⟩
  · intro i0
    have ne := (IntegralGrowth.uniform S M big large hj j le_rfl (ball_subset_ball le hz)).1
    rw [KernelPatch.ratio,zero i0,div_self ne]
  · rw [weight,Complex.exp_neg,inv_pow,div_inv_eq_mul,mul_comm]
    exact (approx i M N hs le out big large j hj hz (ht.trans v) d).trans
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add b₁ b₂) (le_refl _)) (pl i))
end
end Coupon.MovingFit
namespace Coupon.SplitKernel
open Real Set Metric Filter MovingFit TailTrace TailKernel Unions
open scoped Topology
noncomputable section
variable {g : List ℕ} {n j l m k r d : ℕ} {a η D : ℝ} {E : ℕ → ℕ → ℝ} {f : ℂ → ℂ}
theorem split (y : ℝ) (hj : j%2=0) (le : j ≤ l) :
    Coupon.cycle y j * Coupon.cycle y l =
    Coupon.cycle y (j+l) + y^j * Coupon.cycle y (l-j) := by
  obtain ⟨u,v,s,p⟩ := TailPair.roots y
  have e : u^j * v^j = (y:ℂ)^j := by
    rw [← mul_pow,p,(even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero hj)).neg_pow]
  have w : u^l = u^j*u^(l-j) := by rw [← pow_add,Nat.add_sub_of_le le]
  have t : v^l = v^j*v^(l-j) := by rw [← pow_add,Nat.add_sub_of_le le]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_pow,TailPair.coe_cycle,
    Coupon.trace _ u v s p]
  rw [pow_add,pow_add,← e,w,t]
  ring
theorem base (hg : ∀ i ∈ g, 0 < i) (hl : 0 < l) (d : ℕ) :
    (successes (l::g) d:ℝ) = K g 0 l d := by
  apply TailDifference.unique (U:=fun i => (successes (l::g) i:ℝ)) _
    (TailKernel.series g 0 l) d
  intro t
  have h : ∀ i ∈ l::g, 0 < i := List.forall_mem_cons.mpr ⟨hl,hg⟩
  simpa only [Bfun,ite_eq_right hl.ne',pow_zero,mul_one,one_mul,Coupon.coverProduct,mul_comm] using
    TailWords.series _ h t
theorem exact_count (hg : ∀ i ∈ g, 0 < i) (hp : 0 < j) (hj : j%2=0) (le : j ≤ l)
    (d : ℕ) : (successes (j::l::g) d:ℝ) =
      K g 0 (j+l) d + copies j l * K g j (l-j) d := by
  refine TailDifference.unique (U:=fun i => (successes (j::l::g) i:ℝ))
    (V:=fun i => K g 0 (j+l) i + copies j l * K g j (l-j) i)
    (TailWords.series _ (List.forall_mem_cons.mpr ⟨hp,List.forall_mem_cons.mpr ⟨hp.trans_le le,hg⟩⟩)) ?_ d
  intro t
  have h : egf (fun i => (copies j l:ℝ)*K g j (l-j) i) t
      (copies j l * Bfun g j (l-j) t) := by
    simpa only [egf,mul_assoc,mul_div_assoc] using
      (TailKernel.series g j (l-j) t).mul_left (copies j l:ℝ)
  have b := TailKernel.add (TailKernel.series g 0 (j+l) t) h
  convert b using 1
  dsimp only [Bfun]
  rw [Coupon.coverProduct,Coupon.coverProduct,← mul_assoc,split _ hj le,
    ite_eq_right (show j+l ≠ 0 by omega)]
  by_cases e : j=l
  · subst l
    simp only [copies,ite_true,Nat.sub_self,Coupon.cycle,Nat.cast_ofNat]
    ring
  · rw [copies,ite_eq_right e,ite_eq_right (show l-j ≠ 0 by omega),Nat.cast_one]
    ring
theorem scale (c : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    c * atom c f z = Complex.log (1 + c * f z) := by
  rw [atom,← mul_assoc,LogContrast.cancel]
theorem grid (hg : ∀ i ∈ g, 0 < i) (hp : 0 < j) (hj : j%2=0) (le : j ≤ l)
    (fit : Fit a η D E r n 0 (j+l) (j/2) g f) (hd : (d:ℝ)/n ∈ interval a r n)
    (hi : 0 < K g j (l-j) d) :
    0 < (successes (j::l::g) d:ℝ) ∧ 0 < (successes ((j+l)::g) d:ℝ) ∧
      (copies j l:ℝ) * (atom (copies j l) f (((d:ℝ)/n:ℝ):ℂ)).re =
      score (j::l::g) d - score ((j+l)::g) d := by
  obtain ⟨h,e⟩ := fit.2 d hd
  rw [mul_zero,Nat.sub_zero] at h
  rw [mul_zero,Nat.sub_zero,show 0+2*(j/2) = j by omega,show j+l-2*j = l-j by omega] at e
  let z := (((d:ℝ)/n:ℝ):ℂ)
  let c := copies j l
  have im : (f z).im = 0 := ((fit.1 _ hd).2.1)
  have v : f z = (↑(K g j (l-j) d / K g 0 (j+l) d):ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re,← e]
      simp [z]
    · rw [im,Complex.ofReal_im]
  have pos : 0 < (c:ℝ) := by unfold c copies; split <;> norm_num
  have p : 0 < K g 0 (j+l) d + (c:ℝ) * K g j (l-j) d := by positivity
  unfold score
  rw [base hg (by omega : 0 < j+l),exact_count hg hp hj le]
  refine ⟨p,h,?_⟩
  have b := scale c f z
  rw [v,← Complex.ofReal_natCast,← Complex.ofReal_mul,← Complex.ofReal_one,
    ← Complex.ofReal_add,← Complex.ofReal_log (by positivity)] at b
  have w := congrArg Complex.re b
  rw [Complex.ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at w
  rw [← log_div p.ne' h.ne',add_div,div_self h.ne',mul_div_assoc]
  exact w
end
end Coupon.SplitKernel
namespace Coupon.SplitAtom
open Real Metric Filter Set SplitKernel MovingFit LogContrast
open scoped Topology
noncomputable section
variable {a η D : ℝ} {E : ℕ → ℕ → ℝ} {r n j l : ℕ} {g : List ℕ} {z : ℂ} {f : ℂ → ℂ}
theorem delta (hz : ‖z‖ ≤ 1/2) : ‖quotient z - 1‖ ≤ 2*‖z‖ := by
  by_cases e : z=0
  · simp [e,at_zero]
  have h (w : ℂ) (hw : w ∈ closedBall 0 ‖z‖) : ‖w‖ ≤ ‖z‖ := by
    simpa using mem_closedBall.mp hw
  have der (w : ℂ) (hw : w ∈ closedBall 0 ‖z‖) :
      HasDerivAt (fun t : ℂ => Complex.log (1+t)-t) (1/(1+w)-1) w :=
    (derivative w (closedBall_subset_closedBall hz hw)).sub (hasDerivAt_id' w)
  have bd (w : ℂ) (hw : w ∈ closedBall 0 ‖z‖) : ‖1/(1+w)-1‖ ≤ 2*‖z‖ := by
    have b := norm_sub_norm_le (1:ℂ) (-w)
    rw [norm_one,norm_neg,sub_neg_eq_add] at b
    have p : 0 < ‖1+w‖ := by linarith [h w hw]
    have v : (1+w:ℂ) ≠ 0 := norm_pos_iff.mp p
    rw [show (1:ℂ)/(1+w)-1= -w/(1+w) by field_simp; ring,
      norm_div,norm_neg,div_le_iff₀ p]
    nlinarith only [h w hw,mul_le_mul_of_nonneg_left
      (show 1/2 ≤ ‖1+w‖ by linarith [h w hw]) (norm_nonneg z)]
  have v := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (der w hw).hasDerivWithinAt) bd (convex_closedBall 0 ‖z‖)
    (mem_closedBall_self (norm_nonneg _)) (show z ∈ closedBall 0 ‖z‖ by simp)
  simp only [add_zero,Complex.log_one,sub_zero,← cancel z] at v
  rw [show z * quotient z-z = z*(quotient z-1) by ring,norm_mul,mul_comm (2*‖z‖)] at v
  exact le_of_mul_le_mul_left v (norm_pos_iff.mpr e)
theorem compare {x w : ℂ} {c : ℕ} {L G T : ℝ}
    (h : ‖x‖ ≤ L) (u : ‖x/w-1‖ ≤ G) (v : ‖(c:ℂ)*x‖ ≤ T) (t : T ≤ 1/2) :
    ‖x*quotient (c*x)‖ ≤ 2*L ∧ ‖x*quotient (c*x)/w-1‖ ≤ 2*|G|+2*T := by
  have b := LogContrast.bound _ (show (c:ℂ)*x ∈ closedBall 0 (1/2) by
    simpa using v.trans t)
  rw [norm_mul,mul_comm 2 L]
  refine ⟨mul_le_mul h b (norm_nonneg _) ((norm_nonneg _).trans h),?_⟩
  rw [show x*quotient (c*x)/w-1 = quotient (c*x)*(x/w-1)+(quotient (c*x)-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add (mul_le_mul b (u.trans (le_abs_self _)) (norm_nonneg _) (by norm_num))
    ((delta (v.trans t)).trans (mul_le_mul_of_nonneg_left v (by norm_num)))
theorem decay (a : ℝ) (hr : 0 < r) : Tendsto (major a r) atTop (𝓝 0) := by
  apply tendsto_exp_atBot.comp
  refine tendsto_atBot.2 fun b => ?_
  filter_upwards [(grows a hr).eventually (eventually_ge_atTop (10-b))] with n hn
  change 10-MovingFit.floor a r n ≤ b
  linarith
theorem speed (hn : 0 < n) : FarSaddle.speed n 0 = 1 := by
  rw [FarSaddle.speed,Nat.cast_zero,sub_zero,div_self (by positivity)]
theorem density (hn : 0 < n) (ht : 12 ≤ MovingFit.floor a r n) {d : ℕ}
    (hd : (d:ℝ)/n ∈ interval a r n) : n ≤ d := by
  have b := hd.1
  change (a+log n/r)/2 ≤ (d:ℝ)/n at b
  unfold MovingFit.floor at ht
  have h := (le_div_iff₀ (show 0 < (n:ℝ) by positivity)).mp (show 1 ≤ (d:ℝ)/n by linarith)
  rw [one_mul] at h
  exact_mod_cast h
theorem control (hn : 0 < n) (ht : 12 ≤ MovingFit.floor a r n) (hη : η ≤ 1/2)
    (pd : 0 ≤ D) (sm : 2*D*major a r n ≤ 1/2)
    (hp : 0 < j) (hj : j%2=0)
    (fit : Fit a η D E r n 0 (j+l) (j/2) g f) :
    Controlled a η (2*D) (fun i v => 2*|E (i/2) v|+2*(2*D*major a r v))
      r n j (atom (copies j l) f) := by
  intro y hy
  let c := copies j l
  have h := (fit.1 y hy)
  have m {z : ℂ} (hz : z ∈ ball (y:ℂ) η) :
      ‖f z‖ ≤ D*FarSaddle.envelope z.re ^ j ∧ ‖f z / Complex.exp (-z)^j - 1‖ ≤ E (j/2) n := by
    have e := (h.2.2 z hz).2
    rw [weight,speed hn,Complex.ofReal_one,one_mul,show 2*(j/2)=j by omega] at e
    rw [MovingFit.bound,speed hn,one_mul] at e
    exact e
  have p : 0 ≤ major a r n := (exp_pos _).le
  have q : major a r n ≤ 1 := (MovingGaussian.half ht).trans (by norm_num)
  have v (z : ℂ) (hz : z ∈ ball (y:ℂ) η) : ‖(c:ℂ)*f z‖ ≤ 2*D*major a r n := by
    have hc : ‖(c:ℂ)‖ ≤ 2 := by unfold c copies;split <;> norm_num
    have t : major a r n ^ j ≤ major a r n := by
      simpa using pow_le_pow_of_le_one p q (show 1 ≤ j from hp)
    have b := (lower hn (by omega : 2*0 ≤ n) ht hη hy hz).2
    rw [speed hn,one_mul] at b
    have e : FarSaddle.envelope z.re ^ j ≤ major a r n ^ j :=
      pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr (sub_le_sub_left b 10)) _
    rw [norm_mul,mul_assoc]
    exact mul_le_mul hc ((m hz).1.trans (mul_le_mul_of_nonneg_left (e.trans t) pd)) (norm_nonneg _) (by norm_num)
  constructor
  · exact h.1.mul (LogContrast.regular.comp (h.1.const_mul (c:ℂ))
      fun z hz => by simpa using (v z hz).trans sm)
  intro z hz
  have b := compare (m hz).1 (m hz).2 (v z hz) sm
  rw [mul_assoc (2:ℝ) D]
  exact b
theorem supply (a : ℝ) (hr : 0 < r) :
    ∃ (η D : ℝ) (E : ℕ → ℕ → ℝ), 0 < η ∧ η ≤ 1/2 ∧ 0 ≤ D ∧
    (∀ i, Tendsto (E i) atTop (𝓝 0)) ∧
    ∀ᶠ n : ℕ in atTop, 12 ≤ MovingFit.floor a r n ∧ Supply a η D E r n := by
  obtain ⟨η,D,E,ep,le,p,lim,h⟩ := MovingFit.family a hr
  have t := (decay a hr).const_mul (2*D)
  rw [mul_zero] at t
  refine ⟨η,2*D,fun j n => 2*|E (j/2) n|+2*(2*D*major a r n),ep,le,by positivity,?_,?_⟩
  · intro j
    simpa only [abs_zero,mul_zero,add_zero] using
      ((lim (j/2)).abs.const_mul 2).add (t.const_mul 2)
  filter_upwards [h,t.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    eventually_gt_atTop 0] with n b u hn
  refine ⟨b.1,?_⟩
  intro g j l hg hj ej jl el eq
  obtain ⟨f,w⟩ := b.2 g (j+l) 0 (j/2) (CompactPatch.cycles hg) (by omega) (by omega) eq
  refine ⟨atom (copies j l) f,control hn b.1 le p u (by omega) ej w,?_⟩
  intro d hd
  have nd := density hn b.1 hd
  exact SplitKernel.grid (Unions.positive _ hg) (by omega) ej jl w hd
    (TailTrace.positive _ _ _ _ (by omega) (by omega))
end
end Coupon.SplitAtom
namespace Coupon.LateMass
open Finset Real TailSubsets
noncomputable section
theorem below_twice {g : List ℕ} {k j : ℕ} (hg : ∀ i ∈ g, k ≤ i)
    (hk : 0 < k) (hj : 0 < j) (hu : j < 2*k) : choices g j = g.count j := by
  induction g with
  | nil => simp [nil,hj.ne']
  | cons r g ih =>
    have hr := hg r (by simp)
    have ht (i : ℕ) (hi : i ∈ g) := hg i (by simp [hi])
    rw [TailSubsets.cons,ih ht,List.count_cons]
    rcases lt_trichotomy r j with lt|eq|gt
    · rw [ite_eq_left lt.le,below g k (j-r) ht (by omega) (by omega)]
      simp [lt.ne]
    · subst r
      simp [empty g (fun i h => hk.trans_le (ht i h))]
    · simp [gt.ne',not_le.mpr gt]
theorem index {r k i : ℕ} (h : 4*r+4 ≤ k) (hi : r < i) :
    (r+1) * (1+2*i/k) ≤ i := by
  have e := Nat.div_mul_le_self (2*i) k
  have q := (Nat.mul_le_mul_left (2*i/k) h).trans e
  by_cases eq : 2*i/k = 0
  · simp [eq];omega
  have u : r+1 ≤ (2*i/k)*(r+1) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero eq)
  nlinarith only [q,u]
theorem single {g : List ℕ} {r k n i : ℕ} (h : 4*r+4 ≤ k) (hi : r < i)
    (hg : ∀ j ∈ g, k ≤ j) (hu : g.sum ≤ n) (hn : 0 < n) {u : ℝ}
    (hp : 1 ≤ u) (he : u^(r+1) = n) :
    (choices g (k+2*i):ℝ) ≤ u^i := by
  have e := sharp g k n i (by omega) hg hu hn
  apply (Nat.cast_le.mpr e : (choices g (k+2*i):ℝ) ≤ ((n^(1+2*i/k):ℕ):ℝ)).trans
  rw [Nat.cast_pow,← he,← pow_mul]
  exact pow_le_pow_right₀ hp (index h hi)
theorem geometric {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) (m n : ℕ) :
    (∑ i ∈ Ico m n, x^i) ≤ 2 * x^m := by
  by_cases h : m ≤ n
  · rw [geom_sum_Ico (show x ≠ 1 by linarith) h,div_le_iff_of_neg (by linarith : x-1 < 0)]
    nlinarith [mul_le_mul_of_nonneg_right hu (pow_nonneg hx m),pow_nonneg hx n]
  rw [Ico_eq_empty_of_le (by omega),sum_empty]
  positivity
theorem tail {g l : List ℕ} {r k n : ℕ} (h : 4*r+4 ≤ k)
    (hg : ∀ j ∈ g, k ≤ j) (hl : ∀ j ∈ l, k ≤ j)
    (eg : g.sum ≤ n) (el : l.sum ≤ n) (hn : 0 < n)
    {u Q : ℝ} (hp : 1 ≤ u) (he : u^(r+1) = n) (hq : u * Q^2 ≤ 1/2) (p : ℕ) :
    (∑ i ∈ Ico (r+1) p, |diff g l (k+2*i)| * Q^(2*i)) ≤ 2 * (n:ℝ) * Q^(2*r+2) := by
  have up : 0 ≤ u := by linarith
  apply le_trans _ ((geometric (by positivity) hq (r+1) p).trans_eq ?_)
  · apply sum_le_sum
    intro i hi
    have e := (mem_Ico.mp hi).1
    rw [mul_pow,pow_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold diff
    have a := single h e hg eg hn hp he
    have b := single h e hl el hn hp he
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (choices g (k+2*i)),
      Nat.cast_nonneg (α:=ℝ) (choices l (k+2*i))]
  · rw [mul_pow,he,← pow_mul,Nat.mul_add,Nat.mul_one,mul_assoc]
open Filter
open scoped Topology
theorem vanish (a : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => exp (a-log n/d)) atTop (𝓝 0) := by
  apply tendsto_exp_atBot.comp
  refine tendsto_atBot.2 fun b => ?_
  filter_upwards [(tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop ((a-b)*d))] with n hn
  change (a-b)*d ≤ log n at hn
  change a-log n/d ≤ b
  linarith [(le_div_iff₀ hd).mpr hn]
theorem weight {n r : ℕ} {C Q : ℝ} (hn : 0 < n) (hr : 0 < r)
    (hp : 0 ≤ Q) (hq : Q ≤ exp (C-log n/(2*r))) :
    exp (log n/(r+1:ℝ))*Q^2 ≤ exp (2*C-log n/((r:ℝ)*(r+1))) ∧
    (n:ℝ)*Q^(2*r+2) ≤ exp ((2*r+2:ℝ)*C-log n/r) := by
  have p : (0:ℝ) < r := by positivity
  have t (j : ℕ) : Q^j ≤ exp ((j:ℝ)*(C-log n/(2*r))) := by
    rw [exp_natCast_mul]
    exact pow_le_pow_left₀ hp hq j
  constructor
  · apply (mul_le_mul_of_nonneg_left (t 2) (by positivity)).trans_eq
    rw [← exp_add]
    congr 1
    push_cast
    field_simp
    ring
  · apply (mul_le_mul_of_nonneg_left (t (2*r+2)) (by positivity)).trans_eq
    nth_rw 1 [← exp_log (by positivity : (0:ℝ) < n)]
    rw [← exp_add]
    congr 1
    push_cast
    field_simp
    ring
theorem uniform (C : ℝ) {r : ℕ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ (g l : List ℕ) (k p : ℕ) (Q : ℝ), 4*r+4 ≤ k →
      (∀ j ∈ g, k ≤ j) → (∀ j ∈ l, k ≤ j) → g.sum ≤ n → l.sum ≤ n →
      0 ≤ Q → Q ≤ exp (C-log n/(2*r)) →
      (∑ i ∈ Ico (r+1) p, |diff g l (k+2*i)| * Q^(2*i)) ≤
        2 * exp ((2*r+2:ℝ)*C-log n/r) := by
  have a := vanish (2*C) (show (0:ℝ) < (r:ℝ)*(r+1) by positivity)
  filter_upwards [a.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)),eventually_gt_atTop 0]
    with n H hn
  intro g l k p Q h hg hl eg el hp hq
  obtain ⟨w,t⟩ := weight hn hr hp hq
  have he : exp (log n / ((r:ℝ)+1))^(r+1) = n := by
    rw [← exp_natCast_mul,Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (by positivity)]
    exact exp_log (by positivity)
  have up : 1 ≤ exp (log n / ((r:ℝ)+1)) :=
    one_le_exp_iff.mpr (div_nonneg (log_nonneg (by exact_mod_cast hn)) (by positivity))
  refine (tail h hg hl eg el hn up he (w.trans H) p).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left t (by norm_num)
end
end Coupon.LateMass
namespace Coupon.LateOmit
open Finset Late TailSubsets LateMass
noncomputable section
variable {r k i n : ℕ} {w : ℂ} {Q D : ℝ} {g h : List ℕ} {F : ℕ → ℂ}
theorem cancel (A B : List ℕ) (k i : ℕ) :
    count (A.diff B) (B.diff A) k i = count A B k i := by
  have e : delta (A.diff B) (B.diff A) (k+2*i) = delta A B (k+2*i) := by
    unfold delta
    rw [List.count_diff,List.count_diff]
    omega
  unfold count
  rw [e]
theorem first (hk : 4*r+4 ≤ k) (hi : i ≤ r)
    (hg : ∀ j ∈ g, k ≤ j) (hh : ∀ j ∈ h, k ≤ j) :
    (diff g h (k+2*i) : ℂ) = count g h k i := by
  rw [diff,below_twice hg (by omega) (by omega) (by omega),
    below_twice hh (by omega) (by omega) (by omega)]
  simp [count,delta]
theorem drop (e : h.sum = g.sum) (hs : 2*k ≤ g.sum)
    (hw : ‖w‖ ≤ Q) (hq : Q ≤ 1) (i : ℕ) : ‖omittedTerm g h k i w‖ ≤ Q^2 := by
  unfold omittedTerm
  split
  · rw [norm_zero];positivity
  next hi =>
    unfold length at hi
    obtain ⟨u,v⟩ := omitted g h g.sum k i rfl e hs (by omega)
    have low := (norm_nonneg _).trans hw
    have c : ‖count g h k i‖ ≤ 1 := by
      rw [count,Complex.norm_intCast]
      have vi : |delta g h (k+2*i)| ≤ 1 := abs_le.mpr ⟨by omega,by omega⟩
      exact_mod_cast vi
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (by positivity) c).trans
      ((pow_le_pow_left₀ (norm_nonneg _) hw _).trans
        (pow_le_pow_of_le_one low hq (by omega)))
theorem small (hk : 4*r+4 ≤ k) (hg : ∀ j ∈ g, k ≤ j) (hh : ∀ j ∈ h, k ≤ j)
    (e : h.sum=g.sum) (hs : 2*k ≤ g.sum) (eg : g.sum ≤ n) (hn : 0 < n)
    {u : ℝ} (hp : 1 ≤ u) (he : u^(r+1)=n) (hq : u*Q^2 ≤ 1/2)
    (hw : ‖w‖ ≤ Q) (hu : Q ≤ 1) (hd : 0 ≤ D)
    (b : ∀ i ∈ Ico (r+1) (length g k), ‖F i‖ ≤ D * Q^(2*i)) :
    ‖restSum g h k r w F‖ ≤ 2*n*Q^(2*r+2)*D + (r+1:ℝ)*Q^2 := by
  apply (norm_sub_le _ _).trans
  refine add_le_add ?_ ?_
  · apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (tail hk hg hh eg (e.trans_le eg) hn hp he hq (length g k)) hd)
    rw [Finset.sum_mul]
    apply sum_le_sum
    intro i hi
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc,mul_comm (Q^(2*i))]
    exact mul_le_mul_of_nonneg_left (b i hi) (abs_nonneg _)
  · apply (norm_sum_le _ _).trans
    apply (sum_le_sum (s:=range (r+1)) (fun i _ => drop e hs hw hu i)).trans_eq
    simp
theorem term (hk : 4*r+4 ≤ k) (hg : ∀ j ∈ g, k ≤ j) (hh : ∀ j ∈ h, k ≤ j)
    (hw : w ≠ 0) (hi : i ≤ r) :
    count g h k i * w^(2*i) * (1 + part g k i w F) =
      (if i < length g k then (diff g h (k+2*i):ℂ) * F i else 0) +
      omittedTerm g h k i w := by
  rw [part,omittedTerm,first hk hi hg hh]
  split
  · field_simp
    ring
  · ring
theorem split {p q : ℕ} (f : ℕ → ℂ) :
    (∑ i ∈ range q, (if i < p then f i else 0)) + (∑ i ∈ Ico q p, f i) =
      ∑ i ∈ range p, f i := by
  rw [← sum_filter]
  have e : (range q).filter (fun i => i < p) = range (min q p) := by
    ext; simp [lt_min_iff]
  rw [e]
  rcases le_total q p with h|h
  · rw [min_eq_left h,sum_range_add_sum_Ico f h]
  · rw [min_eq_right h,Ico_eq_empty_of_le h,sum_empty,add_zero]
theorem assemble (hk : 4*r+4 ≤ k) (hg : ∀ j ∈ g, k ≤ j) (hh : ∀ j ∈ h, k ≤ j)
    (hw : w ≠ 0) (hp : count g h k 0 ≠ 0) :
    (∑ i ∈ range (r+1), count g h k i * w^(2*i) * (1 + shift g h k r i w F)) =
      ∑ i ∈ range (length g k), (diff g h (k+2*i):ℂ) * F i := by
  have e (i : ℕ) (hi : i ∈ range (r+1)) :
      count g h k i * w^(2*i) * (1 + shift g h k r i w F) =
        ((if i < length g k then (diff g h (k+2*i):ℂ) * F i else 0) +
        omittedTerm g h k i w) + if i=0 then restSum g h k r w F else 0 := by
    have u : i ≤ r := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [shift,← add_assoc,mul_add,term hk hg hh hw u]
    by_cases z : i=0
    · simp [z,mul_div_cancel₀ _ hp]
    · simp [z]
  rw [sum_congr rfl e,sum_add_distrib,sum_add_distrib,sum_ite_eq' _ 0,ite_eq_left (mem_range.mpr (by omega)),
    restSum]
  rw [add_assoc,add_sub_cancel]
  exact split (p:=length g k) (q:=r+1) (fun i => (diff g h (k+2*i):ℂ) * F i)
open Filter Real
open scoped Topology
theorem tendsto (hr : 0 < r) (C D : ℝ) : Tendsto (error r C D) atTop (𝓝 0) := by
  have a := vanish ((2*r+2:ℝ)*C) (show (0:ℝ) < r by positivity)
  have b := vanish C (show (0:ℝ) < 2*r by positivity)
  unfold error
  simpa using (((a.const_mul 2).mul_const D).add ((b.pow 2).const_mul (r+1:ℝ)))
theorem uniform_rest (hr : 0 < r) (C D : ℝ) (hd : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ (g h : List ℕ) (k : ℕ) (w : ℂ) (F : ℕ → ℂ) (Q : ℝ),
      4*r+4 ≤ k → (∀ j ∈ g, k ≤ j) → (∀ j ∈ h, k ≤ j) →
      h.sum=g.sum → 2*k ≤ g.sum → g.sum ≤ n → ‖w‖ ≤ Q → Q ≤ exp (C-log n/(2*r)) →
      (∀ i ∈ Ico (r+1) (length g k), ‖F i‖ ≤ D * Q^(2*i)) →
      ‖restSum g h k r w F‖ ≤ error r C D n := by
  have a := vanish (2*C) (show (0:ℝ) < (r:ℝ)*(r+1) by positivity)
  have b := vanish C (show (0:ℝ) < 2*r by positivity)
  filter_upwards [a.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    b.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_gt_atTop 0] with n H U hn
  intro g h k w F Q hk hg hh e hs eg hw hq hf
  have p := (norm_nonneg w).trans hw
  obtain ⟨v,t⟩ := weight hn hr p hq
  have he : exp (log n / ((r:ℝ)+1))^(r+1) = n := by
    rw [← exp_natCast_mul,Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (by positivity)]
    exact exp_log (by positivity)
  have up : 1 ≤ exp (log n / ((r:ℝ)+1)) :=
    one_le_exp_iff.mpr (div_nonneg (log_nonneg (by exact_mod_cast hn)) (by positivity))
  apply (small hk hg hh e hs eg hn up he (v.trans H) hw (hq.trans U) hd hf).trans
  rw [error,mul_assoc 2 (n:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t (by norm_num)) hd)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p hq _) (by positivity))
theorem shift_zero (hp : h.count k < g.count k) (hf : F 0 = 1) :
    ‖shift g h k r 0 w F‖ ≤ ‖restSum g h k r w F‖ := by
  have p : 1 ≤ delta g h (k+2*0) := by
    simp only [delta,Nat.mul_zero,add_zero]
    omega
  have c : 1 ≤ ‖count g h k 0‖ := by
    rw [count,Complex.norm_intCast]
    have v := p.trans (le_abs_self _)
    exact_mod_cast v
  have z : part g k 0 w F = 0 := by simp [part,hf]
  rw [shift,z,zero_add,ite_eq_left rfl,norm_div]
  exact div_le_self (norm_nonneg _) c
end
end Coupon.LateOmit
namespace Coupon.SplitForm
open Real Set Metric Filter MovingFit SplitAtom SplitKernel FarSaddle
noncomputable section
variable {a η D : ℝ} {E : ℕ → ℕ → ℝ} {r n k i j b c : ℕ} {l q : List ℕ}
    {s t : ℕ → ℝ} {f : ℂ → ℂ}
theorem change_score (h : Form a η D E r n k l b s)
    (v : ∀ d : ℕ, (d:ℝ)/n ∈ interval a r n → s d = t d) :
    Form a η D E r n k l b t := by
  obtain ⟨F,T,p,m⟩ := h
  exact ⟨F,T,p,fun d hd => (m d hd).trans (v d hd)⟩
theorem add (h : Form a η D E r n k l b s) (u : Form a η D E r n k q c t) :
    Form a η D E r n k (l++q) (b+c) (fun d => s d + t d) := by
  obtain ⟨F,T,p,m⟩ := h
  obtain ⟨G,U,v,w'⟩ := u
  refine ⟨fun i z => F i z + G i z,fun z => T z + U z,?_,?_⟩
  · intro y hy
    obtain ⟨e,t₁,h₁⟩ := p y hy
    obtain ⟨e',t₂,h₂⟩ := v y hy
    refine ⟨fun i => ⟨(e i).1.add (e' i).1,?_⟩,t₁.add t₂,?_⟩
    · intro z hz
      rw [List.count_append,Nat.cast_add,add_mul]
      exact (norm_add_le _ _).trans (add_le_add ((e i).2 z hz) ((e' i).2 z hz))
    · intro z hz
      apply (norm_add_le _ _).trans
      apply (add_le_add (h₁ z hz) (h₂ z hz)).trans_eq
      rw [List.length_append,Nat.cast_add,Nat.cast_add]
      ring
  intro d hd
  have split (z : ℂ) : eval k r (l++q) (fun i z => F i z + G i z) z =
      eval k r l F z + eval k r q G z := by
    rw [eval,eval,eval,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [List.count_append,Nat.cast_add]
    ring
  rw [split,add_add_add_comm,Complex.add_re,m d hd,w' d hd]
theorem at_point (hn : 0 < n) (ht : 12 ≤ MovingFit.floor a r n) (le : η ≤ 1/2)
    {y : ℝ} (hy : y ∈ interval a r n) {z : ℂ} (hz : z ∈ ball (y:ℂ) η) :
    ‖w z‖ ≤ envelope z.re ∧ envelope z.re ≤ major a r n ∧ major a r n ≤ 1 := by
  have u := (lower hn (by omega : 2*0 ≤ n) ht le hy hz).2
  rw [SplitAtom.speed hn,one_mul] at u
  refine ⟨?_,exp_le_exp.mpr (sub_le_sub_left u 10),(MovingGaussian.half ht).trans (by norm_num)⟩
  rw [w,Complex.norm_exp,Complex.neg_re,envelope,exp_le_exp]
  linarith
theorem singleton_eval (l : ℂ → ℂ) (z : ℂ) (hj : k ≤ j) (ej : j%2=k%2) :
    eval k r [j] (fun i u => if mesh k i = j then l u / w u ^ j - 1 else 0) z =
    if j ≤ k+2*r then l z else 0 := by
  have v (i : ℕ) : w z ^ mesh k i * (([j].count (mesh k i):ℂ) +
      (if mesh k i = j then l z / w z ^ j - 1 else 0)) =
      if i = (j-k)/2 then l z else 0 := by
    by_cases e : mesh k i=j
    · have h : i = (j-k)/2 := by unfold mesh at e;omega
      rw [ite_eq_left h,ite_eq_left e,e]
      have p : w z ^ j ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
      simp only [List.count_singleton_self,Nat.cast_one,add_sub_cancel]
      field_simp
    · have h : i ≠ (j-k)/2 := by unfold mesh at e;omega
      simp [e,Ne.symm e,h]
  unfold eval
  simp_rw [v]
  simp only [Finset.sum_ite_eq',Finset.mem_range]
  split_ifs <;> first | rfl | omega
theorem single (hn : 0 < n) (ht : 12 ≤ MovingFit.floor a r n) (le : η ≤ 1/2)
    (hd : 0 ≤ D) (hj : k ≤ j) (ej : j%2=k%2) (h : Controlled a η D E r n j f) :
    Form a η D E r n k [j] 0 (fun d => (f (((d:ℝ)/n:ℝ):ℂ)).re) := by
  refine ⟨fun i z => if mesh k i = j then f z / w z ^ j - 1 else 0,
    fun z => if j ≤ k+2*r then 0 else f z,?_,?_⟩
  · intro y hy
    obtain ⟨hol,p⟩ := h y hy
    constructor
    · intro i
      by_cases e : mesh k i = j
      · simp only [e,List.count_singleton_self,Nat.cast_one,one_mul]
        have q : DifferentiableOn ℂ w (ball (y:ℂ) η) := by unfold w;fun_prop
        exact ⟨(hol.div (q.pow _) (fun _ _ => pow_ne_zero _ (Complex.exp_ne_zero _))).sub
          (differentiableOn_const _),fun z hz => (p z hz).2.trans (le_abs_self _)⟩
      · simp only [ite_eq_right e]
        exact ⟨differentiableOn_const _,fun z _ => by rw [norm_zero]; positivity⟩
    by_cases e : j ≤ k+2*r
    · simp only [ite_eq_left e]
      exact ⟨differentiableOn_const _,fun z _ => by rw [norm_zero];unfold envelope;positivity⟩
    simp only [ite_eq_right e,List.length_singleton,Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,add_zero]
    refine ⟨hol,?_⟩
    intro z hz
    obtain ⟨_,u,v⟩ := at_point hn ht le hy hz
    exact (p z hz).1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (exp_pos _).le (u.trans v) (by omega)) hd)
  intro d _
  rw [singleton_eval f _ hj ej]
  split <;> simp
theorem last (hn : 0 < n) (ht : 12 ≤ MovingFit.floor a r n) (le : η ≤ 1/2)
    (hd : 0 ≤ D) (hj : k < j) (ej : j%2=k%2) :
    Form a η D E r n k [j] 1 (fun _ => 0) := by
  refine ⟨fun _ _ => 0,fun z => -(if j ≤ k+2*r then w z ^ j else 0),?_,?_⟩
  · intro y hy
    refine ⟨fun _ => ⟨differentiableOn_const _,fun z _ => by rw [norm_zero];positivity⟩,?_,?_⟩
    · by_cases h : j ≤ k+2*r
      · simp only [ite_eq_left h]
        unfold w
        fun_prop
      · simp only [ite_eq_right h]
        exact differentiableOn_const _
    intro z hz
    obtain ⟨p,u,v⟩ := at_point hn ht le hy hz
    rw [norm_neg,Nat.cast_one,one_mul]
    apply le_add_of_nonneg_of_le (by unfold envelope;positivity)
    split
    · rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) p _).trans
        (pow_le_pow_of_le_one (exp_pos _).le (u.trans v) (by omega))
    · rw [norm_zero];unfold envelope;positivity
  intro d _
  have e (z : ℂ) : eval k r [j] (fun _ _ => 0) z =
      if j ≤ k+2*r then w z ^ j else 0 := by
    have v := singleton_eval (r:=r) (fun u => w u ^ j) z hj.le ej
    have h (u : ℂ) : w u ^ j / w u ^ j = 1 := div_self (pow_ne_zero _ (Complex.exp_ne_zero _))
    simpa only [h,sub_self,ite_self] using v
  rw [e,add_neg_cancel,Complex.zero_re]
end
end Coupon.SplitForm
namespace Coupon.SplitChain
open Set Metric Real MovingFit SplitKernel SplitAtom SplitForm Unions TailTrace
noncomputable section
variable {a η D : ℝ} {E : ℕ → ℕ → ℝ} {r n k i j d : ℕ} {l q g : List ℕ}
theorem perm_success (e : l.Perm q) (h : admissible l) (d : ℕ) :
    (successes l d:ℝ) = successes q d := by
  have v : admissible q := fun j hj => h j (e.mem_iff.mpr hj)
  refine TailDifference.unique (V:=fun d => (successes q d:ℝ))
    (TailWords.series _ (Unions.positive l h)) ?_ d
  intro t
  rw [TailDifference.perm _ e]
  exact TailWords.series _ (Unions.positive q v) _
theorem perm_score (e : l.Perm q) (h : admissible l) (d : ℕ) :
    score l d = score q d := by rw [score,score,perm_success e h]
theorem nonzero (h : admissible g) (p : 0 < g.sum) (hd : g.sum ≤ d) :
    0 < (successes g d:ℝ) := by
  cases g with
  | nil => simp at p
  | cons j g =>
    have v := List.forall_mem_cons.mp (Unions.positive _ h)
    rw [base v.2 v.1]
    rw [List.sum_cons] at p hd
    exact TailTrace.positive _ _ _ _ (by omega) (by omega)
theorem perm_form {b : ℕ} {s : ℕ → ℝ} (h : Form a η D E r n k l b s) (e : l.Perm q) :
    Form a η D E r n k q b s := by
  obtain ⟨F,T,reg,grid⟩ := h
  refine ⟨F,T,?_,?_⟩
  · simpa only [← e.length_eq,← e.count_eq] using reg
  · simpa only [eval,← e.count_eq] using grid
theorem pad {s : ℕ → ℝ} (h : Form a η D E r n k l 0 s) :
    Form a η D E r n k l 1 s := by
  obtain ⟨F,T,p,t⟩ := h
  refine ⟨F,T,?_,t⟩
  intro y hy
  obtain ⟨e,b,c⟩ := p y hy
  refine ⟨e,b,?_⟩
  intro z hz
  have v := c z hz
  rw [Nat.cast_zero,zero_mul,add_zero] at v
  exact v.trans (le_add_of_nonneg_right (by unfold FarSaddle.envelope;positivity))
theorem singleton_sum (hj : 0 < j) (lo : ∀ i ∈ l, j ≤ i) (e : j = l.sum) :
    l = [j] := by
  cases l with
  | nil => simp at e;omega
  | cons u t =>
    have v := lo u (by simp)
    rw [List.sum_cons] at e
    cases t with
    | nil => simp at e;rw [e]
    | cons b t =>
      have w := lo b (by simp)
      rw [List.sum_cons] at e
      omega
theorem even_sum (h : admissible l) : l.sum%2 = 0 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have v := (h j (by simp)).1
    have t := ih (fun i p => h i (by simp [p]))
    rw [List.sum_cons]
    omega
theorem ordered (hn : 0 < n) (ht : 12 ≤ MovingFit.floor a r n) (le : η ≤ 1/2)
    (hd : 0 ≤ D) (h : Supply a η D E r n) (ek : k%2=0)
    (hg : admissible g) (hl : admissible l) (lo : ∀ i ∈ l, k ≤ i)
    (big : k < l.sum) (size : n = l.sum + g.sum) (ord : l.Pairwise (· ≤ ·)) :
    Form a η D E r n k l 1 (fun d => score (l++g) d - score (l.sum::g) d) := by
  induction l generalizing g with
  | nil => simp at big
  | cons j l ih =>
    obtain ⟨ej,pj⟩ := hl j (by simp)
    have lj := lo j (by simp)
    have al : admissible l := fun i p => hl i (by simp [p])
    have ag : admissible (j::g) := List.forall_mem_cons.mpr ⟨⟨ej,pj⟩,hg⟩
    obtain ⟨jl,order⟩ := List.pairwise_cons.mp ord
    rw [List.sum_cons] at big size ⊢
    by_cases nil : l=[]
    · subst l
      rw [List.sum_nil,add_zero] at big
      simpa using (SplitForm.last (E:=E) hn ht le hd big (ej.trans ek.symm))
    have jl' : j ≤ l.sum := by
      obtain ⟨i,b,rfl⟩ := List.exists_cons_of_ne_nil nil
      rw [List.sum_cons]
      exact (jl i (by simp)).trans (Nat.le_add_right _ _)
    have el := even_sum al
    obtain ⟨f,c,gr⟩ := h g j l.sum hg pj ej jl' el size
    have term := SplitForm.single hn ht le hd lj (ej.trans ek.symm) c
    rcases jl'.eq_or_lt with e|e
    · have one := singleton_sum (by omega : 0<j) jl e
      rw [← e,one]
      have dble := SplitForm.add term term
      simp only [List.cons_append,List.nil_append,Nat.add_zero] at dble
      refine change_score (pad dble) ?_
      intro d dd
      have q := (gr d dd).2.2
      rw [copies,ite_eq_left e,← e,Nat.cast_ofNat] at q
      simp only [List.cons_append,List.nil_append]
      linarith only [q]
    · have u := ih ag al (fun i hi => lo i (by simp [hi])) (lj.trans_lt e)
        (by rw [List.sum_cons];omega) order
      have more := SplitForm.add term u
      simp only [List.cons_append,List.nil_append,Nat.zero_add] at more
      refine change_score more ?_
      intro d dd
      have q := (gr d dd).2.2
      rw [copies,ite_eq_right e.ne,Nat.cast_one,one_mul] at q
      have v : admissible (l++j::g) := by
        intro i hi
        exact (List.mem_append.mp hi).elim (al i) (ag i)
      have z : admissible (l.sum::j::g) :=
        List.forall_mem_cons.mpr ⟨⟨el,by omega⟩,ag⟩
      rw [perm_score List.perm_middle v,perm_score (List.Perm.swap _ _ _) z,List.cons_append]
      linarith only [q]
theorem chain (hn : 0 < n) (ht : 12 ≤ MovingFit.floor a r n) (le : η ≤ 1/2)
    (hd : 0 ≤ D) (h : Supply a η D E r n) (ek : k%2=0)
    (hg : admissible g) (hl : admissible l) (lo : ∀ i ∈ l, k ≤ i)
    (big : k < l.sum) (size : n = l.sum + g.sum) :
    Form a η D E r n k l 1 (fun d => score (l++g) d - score (l.sum::g) d) := by
  let cmp := fun i j : ℕ => decide (i ≤ j)
  have v : (l.mergeSort cmp).Pairwise (· ≤ ·) := by
    simpa only [cmp,decide_eq_true_eq] using List.pairwise_mergeSort (le:=cmp)
      (by simp only [cmp,decide_eq_true_eq];exact fun _ _ _ p q => p.trans q)
      (by simp only [cmp,Bool.or_eq_true,decide_eq_true_eq];exact le_total) l
  have e := List.mergeSort_perm l cmp
  have al : admissible (l.mergeSort cmp) := fun i hi => hl i (e.mem_iff.mp hi)
  have q := ordered hn ht le hd h ek hg al (fun i hi => lo i (e.mem_iff.mp hi))
    (by rwa [e.sum_eq]) (by rwa [e.sum_eq]) v
  apply change_score (perm_form q e)
  intro d _
  have ok : admissible (l.mergeSort cmp++g) :=
    fun i hi => (List.mem_append.mp hi).elim (al i) (hg i)
  rw [perm_score (e.append_right g) ok,e.sum_eq]
end
end Coupon.SplitChain
namespace Coupon.SplitScale
open Real Set Metric Filter MovingFit SplitKernel SplitForm SplitAtom FarSaddle
open scoped Topology
noncomputable section
variable {a η D y : ℝ} {r n k i : ℕ} {z : ℂ}
theorem vanish (a D : ℝ) (hr : 0 < r) :
    Tendsto (remainder a D r) atTop (𝓝 0) := by
  have m := LateMass.vanish ((2*r+2:ℝ)*(11-a/2)) (show 0 < (r:ℝ) by positivity)
  have v := ((m.const_mul D).add ((decay a hr).pow 2)).const_mul (exp 10 ^ limit r)
  simp at v
  exact v
theorem tail (hn : 0 < n) (hr : 0 < r) (hk : k < limit r)
    (hs : MovingFit.floor a r n ≤ z.re) (hd : 0 ≤ D)
    {t : ℂ} {l : ℕ} (hl : l ≤ n)
    (ht : ‖t‖ ≤ l*D*envelope z.re^(k+2*r+2) + (↑(1:ℕ):ℝ)*envelope z.re^(k+2)) :
    ‖Complex.exp z ^ k * t‖ ≤ remainder a D r n := by
  have p : 0 < envelope z.re := exp_pos _
  have u : envelope z.re ≤ major a r n := exp_le_exp.mpr (sub_le_sub_left hs 10)
  have q := estimates (k:=0) (z:=z) (a:=a) (r:=r) (n:=n) (by rwa [SplitAtom.speed hn,one_mul])
  rw [MovingFit.bound,SplitAtom.speed hn,one_mul] at q
  have v := (LateMass.weight hn hr p.le q.2).2
  have t₁ := (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hl)
    (show 0 ≤ envelope z.re^(2*r+2) by positivity)).trans v
  have b := add_le_add (mul_le_mul_of_nonneg_left t₁ hd) (pow_le_pow_left₀ p.le u 2)
  have e : exp z.re * envelope z.re = exp 10 := by
    rw [envelope,← exp_add,show z.re+(10-z.re)=10 by ring]
  rw [norm_mul,norm_pow,Complex.norm_exp]
  apply (mul_le_mul_of_nonneg_left ht (by positivity)).trans
  apply le_trans _ (mul_le_mul (pow_le_pow_right₀ (one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 10))
    hk.le) b (by positivity) (by positivity))
  rw [← e,mul_pow,Nat.cast_one,one_mul,show k+2*r+2=k+(2*r+2) by omega,
    pow_add _ k (2*r+2),pow_add _ k 2]
  exact le_of_eq (by ring)
theorem drift_limit (r : ℕ) : Tendsto (drift r) atTop (𝓝 0) := by
  have g : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have o : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have v := (o.add g).const_mul (2*(limit r:ℝ))
  simp at v
  exact v
theorem move (hn : 0 < n) (hk : k < limit r) (sk : 2*k ≤ n)
    (ht : 12 ≤ MovingFit.floor a r n) (le : η ≤ 1/2)
    (hy : y ∈ interval a r n) (hz : z ∈ ball (y:ℂ) η) :
    ‖((speed n k-1:ℝ):ℂ)*z‖ ≤ drift r n := by
  have hp : 0 < (n:ℝ) := by positivity
  have u : (k:ℝ) ≤ (limit r:ℝ) := by exact_mod_cast hk.le
  have v : 2*(k:ℝ) ≤ n := by exact_mod_cast sk
  have l : (k:ℝ) < n := by linarith
  have t : speed n k - 1 ≤ 2*(limit r:ℝ)/n := by
    rw [FarSaddle.speed,sub_le_iff_le_add,div_le_iff₀ (sub_pos.mpr l)]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right u hp.le,
      mul_le_mul_of_nonneg_left v (show 0 ≤ (limit r:ℝ) by positivity)]
  have b := (lower hn sk ht le hy hz).1
  have nrm : ‖z‖ ≤ 1+log n := by
    have e := (mem_ball.mp hz).le
    rw [dist_eq_norm] at e
    have p := norm_le_norm_sub_add z (y:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<y)] at p
    linarith [hy.2]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (speed_range hn sk).1)]
  apply (mul_le_mul t nrm (norm_nonneg _) (by positivity)).trans_eq
  unfold drift
  ring
theorem adjust (hn : 0 < n) (hk : k < limit r) (sk : 2*k ≤ n)
    (ht : 12 ≤ MovingFit.floor a r n) (le : η ≤ 1/2)
    (hy : y ∈ interval a r n) (hz : z ∈ ball (y:ℂ) η) (h : drift r n ≤ 1) :
    ‖correction n k z‖ ≤ exp 10 ∧ ‖correction n k z-1‖ ≤ 2*drift r n := by
  have b := move hn hk sk ht le hy hz
  refine ⟨?_,(Complex.norm_exp_sub_one_le (b.trans h)).trans
    (mul_le_mul_of_nonneg_left b (by norm_num))⟩
  rw [correction,Complex.norm_exp,exp_le_exp]
  exact (Complex.re_le_norm _).trans (b.trans (h.trans (by norm_num)))
end
end Coupon.SplitScale
namespace Coupon.SplitGlue
open Set Filter Metric Real SplitScale SplitForm MovingFit
open scoped Topology
noncomputable section
variable {r n k i : ℕ} {A B : List ℕ} {F G : ℕ → ℂ → ℂ} {T U : ℂ → ℂ}
    {z : ℂ} {H X : ℝ}
theorem counts (A B : List ℕ) (k i : ℕ) :
    coef A B k i = ((A.diff B).count (mesh k i):ℂ) - (B.diff A).count (mesh k i) ∧
    ‖coef A B k i‖ = ((A.diff B).count (mesh k i):ℝ) + (B.diff A).count (mesh k i) := by
  simp only [coef,Late.delta,List.count_diff,Complex.norm_intCast]
  have v (x y : ℕ) : ((↑((x:ℤ)-y):ℂ)) = ((x-y:ℕ):ℂ)-((y-x:ℕ):ℂ) ∧
      |((x:ℤ)-y)| = ((x-y:ℕ):ℤ)+((y-x:ℕ):ℤ) := by
    have e : (x:ℤ)-y = ((x-y:ℕ):ℤ)-((y-x:ℕ):ℤ) := by omega
    constructor
    · rw [e];push_cast;rfl
    · rcases le_total (x:ℤ) y with h|h
      · rw [abs_of_nonpos (by omega : (x:ℤ)-y ≤ 0)];omega
      · rw [abs_of_nonneg (by omega : 0 ≤ (x:ℤ)-y)];omega
  exact ⟨(v _ _).1,by exact_mod_cast (v (A.count (mesh k i)) (B.count (mesh k i))).2⟩
theorem bound (hp : B.count k < A.count k)
    (h : ‖F i z‖ ≤ ((A.diff B).count (mesh k i):ℝ)*H)
    (g : ‖G i z‖ ≤ ((B.diff A).count (mesh k i):ℝ)*H)
    (t : ‖Complex.exp z ^ k * T z‖ ≤ X)
    (u : ‖Complex.exp z ^ k * U z‖ ≤ X) :
    ‖surplus k F G T U i z‖ ≤ ‖coef A B k i‖ * (H + 2*X) := by
  have b := (norm_sub_le _ _).trans (add_le_add h g)
  rw [← add_mul,← (counts A B k i).2] at b
  rw [surplus,mul_add]
  apply (norm_add_le _ _).trans
  refine add_le_add b ?_
  split
  next e =>
    subst i
    rw [mul_sub]
    have v : 1 ≤ ‖coef A B k 0‖ := by
      rw [(counts A B k 0).2,mesh,mul_zero,add_zero,List.count_diff,List.count_diff]
      exact_mod_cast (show 1 ≤ A.count k - B.count k + (B.count k - A.count k) by omega)
    apply (norm_sub_le _ _).trans
    apply (add_le_add t u).trans
    rw [← two_mul]
    exact le_mul_of_one_le_left (mul_nonneg (by norm_num) ((norm_nonneg _).trans t)) v
  next =>
    rw [norm_zero]
    have := (norm_nonneg _).trans t
    positivity
theorem divide {x y : ℂ} {M : ℝ} (p : 0 ≤ M) (h : ‖x‖ ≤ ‖y‖ * M) :
    ‖x / y‖ ≤ M ∧ y*(x/y) = x := by
  by_cases e : y=0
  · rw [e,norm_zero,zero_mul,norm_le_zero_iff] at h
    simpa [e,h] using p
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr e),mul_comm M,mul_div_cancel₀ _ e]
  exact ⟨h,rfl⟩
theorem hol {s : Set ℂ} (h : DifferentiableOn ℂ (F i) s) (g : DifferentiableOn ℂ (G i) s)
    (t : DifferentiableOn ℂ T s) (u : DifferentiableOn ℂ U s) :
    DifferentiableOn ℂ (shift A B n k F G T U i) s := by
  have v : DifferentiableOn ℂ (surplus k F G T U i) s := by
    unfold surplus
    apply (h.sub g).add
    by_cases e : i=0
    · simp only [ite_eq_left e]
      fun_prop
    · simp only [ite_eq_right e];exact differentiableOn_const _
  unfold shift
  apply DifferentiableOn.sub_const
  apply DifferentiableOn.mul
  · unfold correction;fun_prop
  · exact (v.div_const _).const_add _
theorem cancel (n k : ℕ) (z : ℂ) :
    weight n k z * correction n k z = w z ∧ Complex.exp z ^ k * w z ^ k = 1 := by
  unfold weight correction w
  constructor
  · rw [← Complex.exp_add,Complex.ofReal_sub,Complex.ofReal_one]
    congr 1
    ring
  · rw [← mul_pow,Complex.exp_neg,mul_inv_cancel₀ (Complex.exp_ne_zero _),one_pow]
theorem term (h : coef A B k i * (surplus k F G T U i z / coef A B k i) =
    surplus k F G T U i z) (n : ℕ) :
    coef A B k i * weight n k z ^ (2*i) * (1+shift A B n k F G T U i z) =
      w z ^ (2*i) * (coef A B k i + (F i z-G i z)) +
        if i=0 then Complex.exp z^k * (T z-U z) else 0 := by
  have v := (cancel n k z).1
  rw [shift,add_sub_cancel,show w z ^ (2*i) = weight n k z ^ (2*i) *
      correction n k z ^ (2*i) by rw [← mul_pow,v]]
  let t := surplus k F G T U i z / coef A B k i
  have e : coef A B k i * (1+t) = coef A B k i + surplus k F G T U i z := by
    rw [mul_add,mul_one,h]
  rw [show coef A B k i * weight n k z ^ (2*i) * (correction n k z ^ (2*i) * (1+t)) =
       weight n k z ^ (2*i) * correction n k z ^ (2*i) * (coef A B k i*(1+t)) by ring,e]
  unfold surplus
  by_cases a : i=0
  · simp [a,add_assoc]
  · simp [a]
theorem assemble (h : ∀ i, coef A B k i * (surplus k F G T U i z / coef A B k i) =
    surplus k F G T U i z) (n r : ℕ) :
    (∑ i ∈ Finset.range (r+1), coef A B k i * weight n k z ^ (2*i) *
      (1+shift A B n k F G T U i z)) =
    Complex.exp z^k * ((SplitForm.eval k r (A.diff B) F z+T z) -
      (SplitForm.eval k r (B.diff A) G z+U z)) := by
  have e (i : ℕ) : coef A B k i * weight n k z ^ (2*i) * (1+shift A B n k F G T U i z) =
      Complex.exp z ^ k * (w z ^ mesh k i * (((A.diff B).count (mesh k i):ℂ) + F i z) -
        w z ^ mesh k i * (((B.diff A).count (mesh k i):ℂ) + G i z)) +
      if i=0 then Complex.exp z^k * (T z-U z) else 0 := by
    rw [term (h i), (counts A B k i).1]
    apply congrArg (· + _)
    rw [← mul_sub,← mul_assoc,mesh,pow_add,← mul_assoc,(cancel n k z).2]
    ring
  simp_rw [e]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_range.mpr (by omega)),
    ← Finset.mul_sum,Finset.sum_sub_distrib,SplitForm.eval,SplitForm.eval]
  ring
theorem value {y : ℝ} (h : ∀ i, coef A B k i * (surplus k F G T U i y / coef A B k i) =
    surplus k F G T U i y) (n r : ℕ) :
    (∑ i ∈ Finset.range (r+1), (Late.delta A B (mesh k i):ℝ) *
       exp (-(i:ℝ)*(2*FarSaddle.speed n k)*y) *
        (1+(shift A B n k F G T U i y).re)) =
    exp y^k * ((SplitForm.eval k r (A.diff B) F y + T y).re -
      (SplitForm.eval k r (B.diff A) G y + U y).re) := by
  have e := congrArg Complex.re (assemble h n r)
  rw [Complex.re_sum,← Complex.ofReal_exp,← Complex.ofReal_pow,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re] at e
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro i _
  have t : weight n k y ^ (2*i) = (exp (-(i:ℝ)*(2*FarSaddle.speed n k)*y):ℂ) := by
    rw [weight,← Complex.exp_natCast_mul,Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [t,coef,← Complex.ofReal_intCast,← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re,Complex.one_re]
end
end Coupon.SplitGlue
namespace Coupon.SplitError
open Real Metric Set Filter SplitForm SplitScale MovingFit
open scoped Topology
noncomputable section
variable {a η D y : ℝ} {E : ℕ → ℕ → ℝ} {r n k i : ℕ}
    {A B : List ℕ} {F G : ℕ → ℂ → ℂ} {T U : ℂ → ℂ} {z : ℂ}
theorem small (a D : ℝ) (hr : 0 < r) (e : ∀ j, Tendsto (E j) atTop (𝓝 0)) (i : ℕ) :
    Tendsto (size a D E r i) atTop (𝓝 0) := by
  have d (j : ℕ) (_ : j ∈ Finset.range (limit r)) :
      Tendsto (fun n => |E (mesh j i) n|) atTop (𝓝 0) := by simpa using (e (mesh j i)).abs
  have v := (tendsto_finsetSum _ d).add ((vanish a D hr).abs.const_mul 2)
  simp only [Finset.sum_const_zero,abs_zero,mul_zero,zero_add] at v
  exact v
theorem factor (hk : k < limit r) (hp : B.count k < A.count k)
    (h : ‖F i z‖ ≤ ((A.diff B).count (mesh k i):ℝ)*|E (mesh k i) n|)
    (g : ‖G i z‖ ≤ ((B.diff A).count (mesh k i):ℝ)*|E (mesh k i) n|)
    (t : ‖Complex.exp z ^ k * T z‖ ≤ remainder a D r n)
    (u : ‖Complex.exp z ^ k * U z‖ ≤ remainder a D r n) :
    ‖SplitGlue.surplus k F G T U i z / SplitGlue.coef A B k i‖ ≤ size a D E r i n ∧
    SplitGlue.coef A B k i * (SplitGlue.surplus k F G T U i z / SplitGlue.coef A B k i) =
      SplitGlue.surplus k F G T U i z := by
  apply SplitGlue.divide (by unfold size; positivity)
  apply (SplitGlue.bound hp h g t u).trans
  exact mul_le_mul_of_nonneg_left (add_le_add
    (Finset.single_le_sum (f:=fun j => |E (mesh j i) n|) (fun j _ => abs_nonneg _)
      (Finset.mem_range.mpr hk))
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))) (norm_nonneg _)
theorem uniform (a D : ℝ) (hr : 0 < r) (e : ∀ j, Tendsto (E j) atTop (𝓝 0)) (i : ℕ) :
    ∃ M : ℕ → ℝ, Tendsto M atTop (𝓝 0) ∧
    ∀ {n k : ℕ} {z t : ℂ}, ‖correction n k z‖ ≤ exp 10 →
      ‖correction n k z-1‖ ≤ 2*drift r n → ‖t‖ ≤ size a D E r i n →
      ‖correction n k z ^ (2*i) * (1+t) - 1‖ ≤ M n := by
  obtain ⟨L,p,h⟩ := RootPower.power (2*i)
  refine ⟨fun n => exp 10 ^ (2*i) * size a D E r i n + L*(2*drift r n),?_,?_⟩
  · simpa only [mul_zero,add_zero] using
      ((small a D hr e i).const_mul (exp 10 ^ (2*i))).add (((drift_limit r).const_mul 2).const_mul L)
  intro n k z t g v b
  rw [show correction n k z ^ (2*i)*(1+t)-1 =
    correction n k z ^ (2*i)*t+(correction n k z ^ (2*i)-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_pow]
  exact add_le_add (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) g _) b (norm_nonneg _)
    (by positivity)) ((h _ g).trans (mul_le_mul_of_nonneg_left v (by linarith)))
theorem normalized (hn : 0 < n) (hr : 0 < r) (hk : k < limit r) (sk : 2*k ≤ n)
    (ht : 12 ≤ MovingFit.floor a r n) (le : η ≤ 1/2) (ep : 0 < η) (pd : 0 ≤ D)
    (dr : drift r n ≤ 1) (hp : B.count k < A.count k)
    (lA : (A.diff B).length ≤ n) (lB : (B.diff A).length ≤ n)
    {s t : ℕ → ℝ}
    (hA : Form a η D E r n k (A.diff B) 1 s) (hB : Form a η D E r n k (B.diff A) 1 t)
    {M : ℕ → ℕ → ℝ}
    (control : ∀ i : ℕ, ∀ {n k : ℕ} {z t : ℂ}, ‖correction n k z‖ ≤ exp 10 →
      ‖correction n k z-1‖ ≤ 2*drift r n → ‖t‖ ≤ size a D E r i n →
      ‖correction n k z ^ (2*i) * (1+t) - 1‖ ≤ M i n) :
    ∃ J : ℕ → ℂ → ℂ, (∀ i, ∀ y ∈ interval a r n, DifferentiableOn ℂ (J i) (ball (y:ℂ) η) ∧
      ∀ z ∈ ball (y:ℂ) η, ‖J i z‖ ≤ M i n) ∧
    ∀ d : ℕ, (d:ℝ)/n ∈ interval a r n →
      (∑ i ∈ Finset.range (r+1), (Late.delta A B (mesh k i):ℝ) *
        exp (-(i:ℝ)*(2*FarSaddle.speed n k)*((d:ℝ)/n)) *
        (1+(J i (((d:ℝ)/n:ℝ):ℂ)).re)) = exp ((d:ℝ)/n)^k * (s d - t d) := by
  obtain ⟨F,T,f,x⟩ := hA
  obtain ⟨G,U,g,v⟩ := hB
  have p (y : ℝ) (hy : y ∈ interval a r n) (z : ℂ) (hz : z ∈ ball (y:ℂ) η) (i : ℕ) :
      ‖SplitGlue.surplus k F G T U i z / SplitGlue.coef A B k i‖ ≤ size a D E r i n ∧
      SplitGlue.coef A B k i * (SplitGlue.surplus k F G T U i z / SplitGlue.coef A B k i) =
        SplitGlue.surplus k F G T U i z := by
    have hs := (lower hn (by omega : 2*0 ≤ n) ht le hy hz).2
    rw [SplitAtom.speed hn,one_mul] at hs
    exact factor hk hp (((f y hy).1 i).2 z hz) (((g y hy).1 i).2 z hz)
      (tail hn hr hk hs pd lA ((f y hy).2.2 z hz)) (tail hn hr hk hs pd lB ((g y hy).2.2 z hz))
  refine ⟨SplitGlue.shift A B n k F G T U,?_,?_⟩
  · intro i y hy
    refine ⟨SplitGlue.hol ((f y hy).1 i).1 ((g y hy).1 i).1 (f y hy).2.1 (g y hy).2.1,?_⟩
    intro z hz
    obtain ⟨b,q⟩ := adjust hn hk sk ht le hy hz dr
    exact control i b q (p y hy z hz i).1
  intro d hd
  have h := SplitGlue.value (fun i => (p _ hd _ (mem_ball_self ep) i).2) n r
  rw [x d hd,v d hd] at h
  exact h
end
end Coupon.SplitError
namespace Coupon.WindowGrid
open Set DrawGrid RolleZeros Filter Real
open scoped Topology Classical
noncomputable section
theorem cutoff {n : ℕ} (hn : 0 < n) (r d : ℕ) (a : ℝ) :
    start r n a ≤ d ↔ a ≤ center r n d := by
  rw [start,Nat.ceil_le,center,le_sub_iff_add_le,le_div_iff₀ (by positivity : (0:ℝ) < n)]
  constructor <;> intro h <;> linarith
theorem enlarged {n r d : ℕ} (hn : 2*(r+1) ≤ n) {a : ℝ} (large : 1 ≤ a + log n / r)
    (h : a ≤ center r n d) :
    start r n (a-1) + (r+1) ≤ d := by
  have p : 0 < n := by omega
  have c : 2*((r:ℝ)+1) ≤ n := by exact_mod_cast hn
  by_cases k : r+1 ≤ d
  · suffices start r n (a-1) ≤ d-(r+1) by omega
    rw [start,Nat.ceil_le,Nat.cast_sub k,Nat.cast_add,Nat.cast_one]
    rw [← cutoff p,start,Nat.ceil_le] at h
    linarith
  · have lt : (d:ℝ) < (r:ℝ)+1 := by exact_mod_cast lt_of_not_ge k
    rw [← cutoff p,start,Nat.ceil_le] at h
    nlinarith [mul_le_mul_of_nonneg_right large (Nat.cast_nonneg (α := ℝ) n)]
theorem spacing {s : ℕ → ℝ} {n r a b : ℕ} (hn : 0 < n) (h : Crossing s a b) (d : b ≤ a+(r+1)) :
    0 < center r n b - center r n a ∧
      center r n b - center r n a ≤ 2*((r:ℝ)+1)/n := by
  rw [center,center,sub_sub_sub_cancel_right,← sub_div]
  have p : (0:ℝ) < n := by positivity
  have z : (a:ℝ) < b := by exact_mod_cast h.1
  have v : (b:ℝ) ≤ a+((r:ℝ)+1) := by exact_mod_cast d
  exact ⟨div_pos (by linarith) p,div_le_div_of_nonneg_right (by linarith) p.le⟩
theorem analytic {I : Domains} {r : ℕ} {ε : Frame} (hr : 0 < r)
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ x ∈ I n, 0 < x)
    (small : ∀ i ≤ r, Small I r (ε i)) :
    ∀ᶠ n in atTop, ∀ A : ℕ → ℝ, A 0 ≠ 0 →
      ContinuousOn (model r ε n A) (I n) ∧ AtMost (I n) (model r ε n A) r := by
  have du : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (r+1), ∀ y ∈ I n,
      DifferentiableAt ℝ (ε i n) y := by
    apply (eventually_all_finset _).mpr
    intro i hi
    exact (along_iff I _).mp ((small i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).2 0 hr)
  filter_upwards [du,SharpRolle.bound hc hp small] with n hn h
  intro A ha
  refine ⟨?_,fun y hy => ha (h A y hy 0 (Nat.zero_le _))⟩
  unfold model
  apply continuousOn_finsetSum
  intro i hi
  apply ContinuousOn.mul ((continuous_const.mul (continuous_id.pow _)).continuousOn)
  exact continuousOn_const.add (continuousOn_of_forall_continuousAt fun y hy =>
    (hn i hi y hy).continuousAt)
theorem threshold {r : ℕ} (hr : 0 < r) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ start r n (a-1) + (r+1) ≤ start r n a := by
  have l : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2*(r+1)),l.eventually
    (eventually_ge_atTop ((1-a)*(r:ℝ)))] with n hn h
  have p : 0 < n := by omega
  have q := (le_div_iff₀ (by positivity : (0:ℝ) < r)).mpr h
  exact ⟨p,enlarged hn (by linarith) ((cutoff p _ _ _).mp le_rfl)⟩
theorem window {I : Domains} {r : ℕ} {ε : Frame} (hr : 0 < r)
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ x ∈ I n, 0 < x)
    (small : ∀ i ≤ r, Small I r (ε i)) (a : ℝ) :
    ∀ᶠ n in atTop, ∀ (A s : ℕ → ℝ) (U : ℕ) (w : ℕ → ℝ), A 0 ≠ 0 →
      StrictAntiOn w (Icc (start r n (a-1)) U) →
      (∀ i ∈ Icc (start r n (a-1)) U, w i ∈ I n ∧
        ∃ t : ℝ, 0 < t ∧ model r ε n A (w i) = t * s i) →
      (∀ i, U ≤ i → 0 < s i) →
      (∃ S : Finset ℕ, S.card ≤ r ∧ ∀ b, b ∈ S ↔ a ≤ center r n b ∧ Reversal s b) ∧
      (∀ p (x : ℕ → ℕ), (∀ i < p, a ≤ center r n (x i) ∧ Reversal s (x i)) →
        (∀ i, i+1 < p → x (i+1) < x i) →
        ∃ y, Roots (I n) (model r ε n A) p y ∧ ∀ i < p, ∃ k, Crossing s k (x i) ∧
          center r n (x i)-center r n k ≤ 2*((r:ℝ)+1)/n ∧ w (x i) < y i ∧ y i < w k) := by
  filter_upwards [threshold hr a,analytic hr hc hp small] with n hn h
  intro A s U w hA dec m tail
  obtain ⟨cont,z⟩ := h A hA
  have modl : Models s (I n) (model r ε n A) w (start r n (a-1)) U :=
    ⟨hc n,cont,dec,m⟩
  constructor
  · obtain ⟨S,u,v⟩ := at_most_tail modl z tail _ hn.2
    exact ⟨S,u,fun b => by rw [v,cutoff hn.1]⟩
  · intro p x hx lt
    obtain ⟨y,hy,q⟩ := from_end modl z tail p x (fun i hi =>
      ⟨hn.2.trans ((cutoff hn.1 _ _ _).mpr (hx i hi).1),(hx i hi).2⟩) lt
    refine ⟨y,hy,?_⟩
    intro i hi
    obtain ⟨k,v,d,b⟩ := q i hi
    exact ⟨k,v,(spacing hn.1 v d).2,b⟩
end
end Coupon.WindowGrid
namespace Coupon.LastDraw
open DrawGrid WindowGrid Finset
open scoped Classical
noncomputable section
theorem identify {s : ℕ → ℝ} {r : ℕ} (x : Fin r → ℕ) (lt : StrictMono x)
    (rev : ∀ i, Reversal s (x i)) {B : ℕ} (lo : ∀ i, B ≤ x i)
    (bound : ∃ S : Finset ℕ, S.card ≤ r ∧ ∀ b, b ∈ S ↔ B ≤ b ∧ Reversal s b) :
    Last s x := by
  obtain ⟨S,c,h⟩ := bound
  have sub : univ.image x ⊆ S := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact (h _).mpr ⟨lo i,rev i⟩
  have e : univ.image x = S := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ lt.injective,card_univ,Fintype.card_fin]
    exact c)
  refine ⟨lt,rev,?_⟩
  intro d hd
  by_cases low : B ≤ d
  · have u := (h d).mpr ⟨low,hd⟩
    rw [← e] at u
    obtain ⟨i,_,hi⟩ := mem_image.mp u
    exact Or.inr ⟨i,hi.symm⟩
  · exact Or.inl fun i => (lt_of_not_ge low).trans_le (lo i)
theorem intervals {s : ℕ → ℝ} {r B : ℕ} (l u : Fin r → ℕ)
    (low : ∀ i, B ≤ l i) (pos : ∀ i, l i < u i)
    (dis : ∀ i j, i < j → u i ≤ l j) (neg : ∀ i, s (l i)*s (u i) < 0)
    (bound : ∃ S : Finset ℕ, S.card ≤ r ∧ ∀ b, b ∈ S ↔ B ≤ b ∧ Reversal s b) :
    ∃ x : Fin r → ℕ, Last s x ∧ ∀ i, l i < x i ∧ x i ≤ u i := by
  choose a x ha using fun i => detect (pos i) (neg i)
  have mem (i : Fin r) : l i < x i ∧ x i ≤ u i :=
    ⟨(ha i).1.trans_lt (ha i).2.1.1,(ha i).2.2⟩
  refine ⟨x,identify x ?_ (fun i => ⟨a i,(ha i).2.1⟩)
    (fun i => (low i).trans (mem i).1.le) bound,mem⟩
  intro i j h
  exact (mem i).2.trans_lt ((dis i j h).trans_lt (mem j).1)
theorem later {s : ℕ → ℝ} {b U : ℕ} (tail : ∀ d, U ≤ d → 0 < s d)
    (h : Reversal s b) (last : ∀ d, b < d → ¬ Reversal s d) : 0 < s b := by
  obtain ⟨a,h⟩ := h
  rcases lt_or_gt_of_ne (ends h).2 with neg|pos
  · have big := tail (U+b+1) (by omega)
    obtain ⟨_,d,l,u,_⟩ := detect (show b < U+b+1 by omega) (mul_neg_of_neg_of_pos neg big)
    exact (last d (l.trans_lt u.1) ⟨_,u⟩).elim
  · exact pos
theorem negated {s : ℕ → ℝ} (b : ℕ) : Reversal (fun d => -s d) b ↔ Reversal s b := by
  simp [Reversal,Crossing]
end
end Coupon.LastDraw
namespace Coupon.GridLimits
open Set Finset Real Filter RolleZeros WindowGrid
open scoped Topology Classical
noncomputable section
variable {r : ℕ} {I : Domains} {φ : ℕ → ℕ}
theorem reindex (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun t : ℕ × ℝ => (φ t.1,t.2)) (along (I ∘ φ)) (along I) := by
  rw [tendsto_def]
  intro s h
  have e : ∀ᶠ n in atTop, ∀ y ∈ I n, (n,y) ∈ s :=
    (along_iff I (fun t => t ∈ s)).mp h
  exact (along_iff (I ∘ φ) (fun t => (φ t.1,t.2) ∈ s)).mpr (hφ.eventually e)
theorem euler (h : RolleZeros.Field) (φ : ℕ → ℕ) (j : ℕ) :
    (eulerD^[j]) (h ∘ φ) = ((eulerD^[j]) h) ∘ φ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    rfl
theorem restrict {h : RolleZeros.Field} (small : Small I r h) (hφ : Tendsto φ atTop atTop) :
    Small (I ∘ φ) r (h ∘ φ) := by
  constructor
  · intro j hj
    rw [euler]
    exact (small.1 j hj).comp (reindex hφ)
  · intro j hj
    rw [euler]
    exact (reindex hφ).eventually (small.2 j hj)
theorem maximum (a : ℕ → ℝ) (r : ℕ) :
    ∃ M, (∃ i ≤ r, |a i| = M) ∧ ∀ i ≤ r, |a i| ≤ M := by
  obtain ⟨i,hi,h⟩ := exists_max_image (range (r+1)) (fun i => |a i|) (by simp)
  exact ⟨|a i|,⟨i,Nat.lt_succ_iff.mp (mem_range.mp hi),rfl⟩,fun k hk =>
    h k (mem_range.mpr (Nat.lt_succ_iff.mpr hk))⟩
theorem select (a u : ℕ → ℕ → ℝ) (M : ℕ → ℝ) (B : ℝ)
    (pos : ∀ n, 1 ≤ M n) (high : ∀ n, ∀ i ≤ r, |a n i| ≤ M n)
    (bound : ∀ᶠ n in atTop, ∀ i < r, u n i ∈ Icc 0 B) :
    ∃ (φ : ℕ → ℕ) (b : ℕ → ℝ) (z : Fin r → ℝ), StrictMono φ ∧
      (∀ i ≤ r, Tendsto (fun n => a (φ n) i / M (φ n)) atTop (𝓝 (b i))) ∧
      (∀ i : Fin r, Tendsto (fun n => u (φ n) i.val) atTop (𝓝 (z i))) := by
  let v (n : ℕ) : (Fin (r+1) → ℝ) × (Fin r → ℝ) :=
    (fun i => a n i.val / M n, fun i => u n i.val)
  let K := Icc (fun _ : Fin (r+1) => (-1:ℝ)) (fun _ => (1:ℝ)) ×ˢ
    Icc (fun _ : Fin r => (0:ℝ)) (fun _ => B)
  have sub : ∀ᶠ n in atTop, v n ∈ K := by
    filter_upwards [bound] with n h
    have p : 0 < M n := lt_of_lt_of_le zero_lt_one (pos n)
    have e (i : Fin (r+1)) : |a n i.val / M n| ≤ 1 := by
      rw [abs_div,abs_of_pos p,div_le_one p]
      exact high n i.val (Nat.lt_succ_iff.mp i.isLt)
    exact ⟨⟨fun i => (abs_le.mp (e i)).1,fun i => (abs_le.mp (e i)).2⟩,
      ⟨fun i => (h _ i.isLt).1, fun i => (h _ i.isLt).2⟩⟩
  have comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨y,_,φ,hφ,t⟩ := comp.tendsto_subseq' sub.frequently
  let b := fun i : ℕ => if h : i ≤ r then y.1 ⟨i,by omega⟩ else 0
  have f : Tendsto (fun n => (v (φ n)).1) atTop (𝓝 y.1) := (continuous_fst.tendsto y).comp t
  have g : Tendsto (fun n => (v (φ n)).2) atTop (𝓝 y.2) := (continuous_snd.tendsto y).comp t
  refine ⟨φ,b,y.2,hφ,?_,fun i => tendsto_pi_nhds.mp g i⟩
  intro i hi
  rw [show b i = y.1 ⟨i,Nat.lt_succ_iff.mpr hi⟩ by simp [b,hi]]
  exact tendsto_pi_nhds.mp f ⟨i,Nat.lt_succ_iff.mpr hi⟩
theorem compact {ε : Frame} {a u : ℕ → ℕ → ℝ} {k : ℕ → ℝ} {B : ℝ}
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ y ∈ I n, 0 < y)
    (bounded : ∀ n, ∀ y ∈ I n, y ≤ B)
    (small : ∀ i ≤ r, Small I r (ε i))
    (lower : ∀ n, 1 ≤ |a n 0|) (short : ∀ n, 4 ≤ k n)
    (upper : ∀ n, (k n + 2*r)*|a n r| ≤ 1)
    (roots : ∀ᶠ n in atTop, Roots (I n) (model r ε n (a n)) r (u n)) :
    ∃ (φ : ℕ → ℕ) (z : Fin r → ℝ) (C : ℝ), StrictMono φ ∧
      (∀ i : Fin r, Tendsto (fun n => u (φ n) i.val) atTop (𝓝 (z i))) ∧
      (∀ i, 0 < z i) ∧ 4 + 2*(r:ℝ) ≤ ∏ i, z i ∧
      ∀ᶠ n in atTop, k (φ n) ≤ C ∧ ∀ i ≤ r, |a (φ n) i| ≤ C := by
  choose M hM using fun n => maximum (a n) r
  have p (n : ℕ) : 1 ≤ M n := (lower n).trans ((hM n).2 0 (Nat.zero_le _))
  have box : ∀ᶠ n in atTop, ∀ i < r, u n i ∈ Icc 0 B := by
    filter_upwards [roots] with n h
    intro i hi
    exact ⟨(hp n _ (h.1 i hi).1).le,bounded n _ (h.1 i hi).1⟩
  obtain ⟨φ,b,z,inc,v,w⟩ := select a u M B p (fun n => (hM n).2) box
  let η : Frame := fun i n => ε i (φ n)
  have sm (i : ℕ) (hi : i ≤ r) : Small (I ∘ φ) r (η i) :=
    restrict (small i hi) inc.tendsto_atTop
  have rz : ∀ᶠ n in atTop, Roots ((I ∘ φ) n)
      (mix r (fun i n y => 1 + η i n y) (fun i => a (φ n) i / M (φ n)) n) r (u (φ n)) := by
    filter_upwards [inc.tendsto_atTop.eventually roots] with n h
    exact LimitPolynomial.scale_roots (r := r) (n := φ n) (H := fun i n y => 1 + ε i n y)
      (a := a (φ n)) (M (φ n)) h
  obtain ⟨lead,_,nz,eq,bd,ev⟩ := LimitPolynomial.normalized_limits (I := I ∘ φ) (a := a ∘ φ)
    (u := u ∘ φ) (M := M ∘ φ) (k := k ∘ φ) (z := z) (fun n => hc (φ n))
    (fun n => hp (φ n)) sm (fun n => p (φ n)) (fun n => (hM (φ n)).1)
    (fun n => lower (φ n)) (fun n => short (φ n)) (fun n => upper (φ n)) v rz w
  have pos (i : Fin r) : 0 < z i :=
    lt_of_le_of_ne (ge_of_tendsto (w i) ((inc.tendsto_atTop.eventually box).mono
      fun n h => (h _ i.isLt).1)) (nz i).symm
  refine ⟨φ,z,2 / |b r|,inc,w,pos,?_,?_⟩
  · simp only [abs_of_pos (pos _)] at eq
    apply (mul_le_mul_iff_right₀ (abs_pos.mpr lead)).mp
    rw [eq,mul_comm]
    exact bd
  · filter_upwards [ev] with n h
    exact ⟨h.2,fun i hi => ((hM (φ n)).2 i hi).trans h.1⟩
end
end Coupon.GridLimits
namespace Coupon.ScaleLimits
open Real Filter WindowGrid DrawGrid GridLimits RolleZeros
open scoped Topology Classical
noncomputable section
variable {n r a b : ℕ} {k : ℝ}
theorem value (hn : 0 < n) (r : ℕ) (k : ℝ) (d : ℕ) :
    coord r n k d = (n:ℝ)^((1:ℝ)/r)*exp (-2*tau n k*((d:ℝ)/n)) := by
  rw [coord,Real.rpow_def_of_pos (by positivity : (0:ℝ) < n),← exp_add]
  congr 1
  ring
theorem ratio (hn : 0 < n) (hk : 0 ≤ k) (h : 2*k ≤ n) :
    1 ≤ tau n k ∧ tau n k ≤ 2 := by
  have p : 0 < (n:ℝ) - k := by linarith [show (0:ℝ) < n by positivity]
  rw [tau,le_div_iff₀ p,div_le_iff₀ p]
  constructor <;> linarith
theorem anti (hn : 0 < n) (hk : 0 ≤ k) (h : 2*k ≤ n) (r : ℕ) :
    StrictAnti (coord r n k) := by
  intro d e lt
  have u := (ratio hn hk h).1
  have pos : 0 < 2 * tau n k := by linarith
  rw [coord,coord,exp_lt_exp,sub_lt_sub_iff_left]
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by exact_mod_cast lt) (by positivity)) pos
theorem upper (hn : 0 < n) (hk : 0 ≤ k) (h : 2*k ≤ n)
    {x : ℝ} (low : x ≤ center r n b) : coord r n k b ≤ exp (-x) := by
  unfold center at low
  rw [mul_div_assoc] at low
  rw [coord,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right (ratio hn hk h).1
    (by positivity : (0:ℝ) ≤ (b:ℝ)/n)]
theorem scale (hn : 0 < n) (hk : 0 ≤ k) (h : 2*k ≤ n) (r : ℕ) {C : ℝ}
    (cap : k ≤ C) (u : (b:ℝ)/n ≤ log n) :
    -center r n b - 4*C*(log n/n) ≤ log (coord r n k b) ∧
      log (coord r n k b) ≤ -center r n b := by
  have p : (0:ℝ) < n := by positivity
  have q : 0 < (n:ℝ) - k := by linarith
  have e : 0 ≤ tau n k - 1 := by linarith [(ratio hn hk h).1]
  have v : tau n k - 1 ≤ 2*C/n := by
    rw [sub_le_iff_le_add,tau,div_le_iff₀ q]
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ C by linarith) (show 0 ≤ (n:ℝ)-2*k by linarith),
      mul_le_mul_of_nonneg_left cap p.le]
  have t := mul_le_mul v u (div_nonneg (Nat.cast_nonneg b) p.le) (e.trans v)
  rw [coord,Real.log_exp,center,mul_div_assoc]
  constructor
  · rw [show 2*C/n*log n = 2*C*(log n/n) by ring] at t
    linarith
  · nlinarith [mul_nonneg e (show (0:ℝ) ≤ (b:ℝ)/n by positivity)]
theorem between (hn : 0 < n) (hk : 0 ≤ k) (h : 2*k ≤ n) {C y : ℝ}
    (cap : k ≤ C) (u : (b:ℝ)/n ≤ log n)
    (ab : a < b) (dist : b ≤ a + (r+1))
    (v : coord r n k b < y) (w : y < coord r n k a) :
    -log y - 4*C*(log n/n) ≤ center r n b ∧
      center r n b ≤ -log y + 2*((r:ℝ)+1)/n := by
  have p : (0:ℝ) < n := by positivity
  have q := Real.log_lt_log (show 0 < coord r n k b from exp_pos _) v
  have z := Real.log_lt_log ((exp_pos _).trans v) w
  have l := (scale hn hk h r cap u).1
  have t := (scale hn hk h r cap
    ((div_le_div_of_nonneg_right (show (a:ℝ) ≤ b by exact_mod_cast ab.le) p.le).trans u)).2
  have diff : center r n b - center r n a ≤ 2*((r:ℝ)+1)/n := by
    rw [center,center,sub_sub_sub_cancel_right,← sub_div]
    apply div_le_div_of_nonneg_right _ p.le
    linarith [show (b:ℝ) ≤ a + ((r:ℝ)+1) by exact_mod_cast dist]
  exact ⟨by linarith,by linarith⟩
theorem locate {N D : ℕ → ℕ} {K Y : ℕ → ℝ} {C z : ℝ} (r : ℕ)
    (growth : Tendsto N atTop atTop) (pos : 0 < z) (lim : Tendsto Y atTop (𝓝 z))
    (data : ∀ᶠ m in atTop, 0 ≤ K m ∧ 2*K m ≤ N m ∧ K m ≤ C ∧
      (D m:ℝ)/N m ≤ log (N m) ∧ ∃ a < D m, D m ≤ a+(r+1) ∧
        coord r (N m) (K m) (D m) < Y m ∧ Y m < coord r (N m) (K m) a) :
    Tendsto (fun m => center r (N m) (D m)) atTop (𝓝 (-log z)) := by
  have n : Tendsto (fun m => (N m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp growth
  have l : Tendsto (fun m => log (N m)/(N m:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp n
  have q := (lim.log pos.ne').neg
  have lo := q.sub (l.const_mul (4*C))
  have hi := q.add ((tendsto_const_nhds (x := 2*((r:ℝ)+1))).div_atTop n)
  rw [mul_zero,sub_zero] at lo
  rw [add_zero] at hi
  have e : ∀ᶠ m in atTop, -log (Y m) - 4*C*(log (N m)/(N m:ℝ)) ≤ center r (N m) (D m) ∧
      center r (N m) (D m) ≤ -log (Y m) + 2*((r:ℝ)+1)/(N m:ℝ) := by
    filter_upwards [growth.eventually (eventually_gt_atTop 0),data] with m hn h
    obtain ⟨hk,tk,cap,u,a,ab,dist,v,w⟩ := h
    exact between hn hk tk cap u ab dist v w
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    (e.mono fun _ u => u.1) (e.mono fun _ u => u.2)
theorem region {z : Fin r → ℝ} (pos : ∀ i, 0 < z i)
    (prod : 4 + 2*(r:ℝ) ≤ ∏ i, z i) :
    ∑ i, -log (z i) ≤ -log (4+2*(r:ℝ)) := by
  rw [Finset.sum_neg_distrib,neg_le_neg_iff,← Real.log_prod (fun i _ => (pos i).ne')]
  exact Real.log_le_log (by positivity) prod
end
end Coupon.ScaleLimits
namespace Coupon.BoundaryLimit
open Real Filter RolleZeros GridLimits WindowGrid ScaleLimits DrawGrid
open scoped Topology Classical
noncomputable section
variable {r : ℕ} {I : Domains} {ε : Frame} {A u : ℕ → ℕ → ℝ}
  {N : ℕ → ℕ} {k : ℕ → ℝ} {B : ℝ}
theorem coordinates (D : ℕ → Fin r → ℕ) (growth : Tendsto N atTop atTop)
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ y ∈ I n, 0 < y)
    (bounded : ∀ n, ∀ y ∈ I n, y ≤ B)
    (small : ∀ i ≤ r, Small I r (ε i))
    (lower : ∀ n, 1 ≤ |A n 0|) (short : ∀ n, 4 ≤ k n)
    (upper : ∀ n, (k n + 2*r)*|A n r| ≤ 1)
    (roots : ∀ᶠ n in atTop, Roots (I n) (model r ε n (A n)) r (u n))
    (data : ∀ᶠ n in atTop, 2*k n ≤ N n ∧ StrictMono (D n) ∧
      ∀ i : Fin r, (D n i:ℝ)/N n ≤ log (N n) ∧
        ∃ a < D n i, D n i ≤ a+(r+1) ∧
          coord r (N n) (k n) (D n i) < u n i.rev.val ∧
          u n i.rev.val < coord r (N n) (k n) a) :
    ∃ (φ : ℕ → ℕ) (x : Fin r → ℝ) (C : ℝ), StrictMono φ ∧ Monotone x ∧
      (∑ i, x i) ≤ -log (4+2*(r:ℝ)) ∧
      (∀ i, Tendsto (fun n => center r (N (φ n)) (D (φ n) i)) atTop (𝓝 (x i))) ∧
      ∀ᶠ n in atTop, k (φ n) ≤ C ∧ ∀ i ≤ r, |A (φ n) i| ≤ C := by
  obtain ⟨φ,z,C,inc,lim,pos,prod,cap⟩ := GridLimits.compact hc hp bounded small lower short upper roots
  let x : Fin r → ℝ := fun i => -log (z i.rev)
  have seq := inc.tendsto_atTop
  have g := growth.comp seq
  have cv (i : Fin r) : Tendsto (fun n => center r (N (φ n)) (D (φ n) i)) atTop (𝓝 (x i)) := by
    apply locate (K := k ∘ φ) (D := fun n => D (φ n) i) (C := C)
      (Y := fun n => u (φ n) i.rev.val) r g (pos _) (lim _)
    filter_upwards [seq.eventually data,cap] with n h e
    exact ⟨le_trans (by norm_num) (short _),h.1,e.1,h.2.2 i⟩
  refine ⟨φ,x,C,inc,?_,?_,cv,cap⟩
  · intro i j h
    apply le_of_tendsto_of_tendsto (cv i) (cv j)
    filter_upwards [seq.eventually data] with n v
    unfold center
    apply sub_le_sub _ le_rfl
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast v.2.1.monotone h) (by positivity)
  · have q : ∑ i, x i = ∑ i, -log (z i) := (Equiv.sum_comp Fin.revPerm (fun i => -log (z i)))
    rw [q]
    exact region pos prod
theorem of_limit {D : ℕ → Fin r → ℕ} {x : Fin r → ℝ}
    (cv : ∀ i, Tendsto (fun n => center r (N n) (D n i)) atTop (𝓝 (x i)))
    (sub : ∃ (φ : ℕ → ℕ) (y : Fin r → ℝ) (C : ℝ), StrictMono φ ∧ Monotone y ∧
      (∑ i, y i) ≤ -log (4+2*(r:ℝ)) ∧
      (∀ i, Tendsto (fun n => center r (N (φ n)) (D (φ n) i)) atTop (𝓝 (y i))) ∧
      ∀ᶠ n in atTop, k (φ n) ≤ C ∧ ∀ i ≤ r, |A (φ n) i| ≤ C) :
    Monotone x ∧ (∑ i, x i) ≤ -log (4+2*(r:ℝ)) := by
  obtain ⟨φ,y,_,inc,h,s,t,_⟩ := sub
  have xy : x = y := funext fun i => tendsto_nhds_unique
    ((cv i).comp inc.tendsto_atTop) (t i)
  exact xy.symm ▸ And.intro h s
theorem first {x : Fin r → ℝ} (hr : 0 < r) (m : Monotone x)
    (s : (∑ i, x i) ≤ -log (4+2*(r:ℝ))) :
    x ⟨0,hr⟩ ≤ -log (4+2*(r:ℝ))/r := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < r),mul_comm]
  have q : (∑ _ : Fin r, x ⟨0,hr⟩) ≤ ∑ i, x i :=
    Finset.sum_le_sum fun i _ => m (Fin.mk_le_mk.mpr (Nat.zero_le _))
  simpa using q.trans s
theorem equality (hr : 0 < r) :
    let x : Fin r → ℝ := fun _ => -log (4+2*(r:ℝ))/r
    Monotone x ∧ ∑ i, x i = -log (4+2*(r:ℝ)) := by
  dsimp
  constructor
  · exact monotone_const
  · simp
    field_simp
end
end Coupon.BoundaryLimit
namespace Coupon.Diagonal
open Real Filter RootOrder
open scoped Topology Classical
noncomputable section
variable {r : ℕ}
theorem closure (R : ℕ → (Fin r → ℝ) → Prop) (hr : 0 < r) (x : Fin r → ℝ)
    (m : Monotone x) (bound : (∑ i, x i) ≤ -log (4+2*(r:ℝ)))
    (strict : ∀ y : Fin r → ℝ, StrictMono y → (∑ i, y i) < -log (4+2*(r:ℝ)) →
      Approaches R y) : Approaches R x := by
  intro δ p
  let t := δ / (2*((r:ℝ)+1))
  have q : 0 < t := by unfold t; positivity
  have z := strict _ (inside_order x m t q) (inside_budget hr x bound t q)
  filter_upwards [z (δ/2) (half_pos p)] with n h
  intro e
  obtain ⟨y,v,u⟩ := h e
  refine ⟨y,v,?_⟩
  intro i
  have c : (i.val:ℝ) < r := by exact_mod_cast i.isLt
  have low : 0 < t*((r:ℝ)-i.val) := mul_pos q (by linarith)
  have high : t*((r:ℝ)-i.val) < δ/2 := by
    unfold t
    rw [div_mul_eq_mul_div,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg p.le (Nat.cast_nonneg (α := ℝ) i.val)]
  have j := abs_lt.mp (u i)
  unfold inside at j
  rw [abs_lt]
  constructor <;> linarith
theorem choose_level (u : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ᶠ n in atTop, u (f n) ≤ n := by
  let f (n : ℕ) := Nat.findGreatest (fun i => u i ≤ n) n
  refine ⟨f,tendsto_atTop.2 ?_,?_⟩
  · intro b
    filter_upwards [eventually_ge_atTop b,eventually_ge_atTop (u b)] with n h k
    exact Nat.le_findGreatest h k
  · filter_upwards [eventually_ge_atTop (u 0)] with n h
    exact Nat.findGreatest_spec (P := fun i => u i ≤ n) (Nat.zero_le _) h
theorem whole {R : ℕ → (Fin r → ℝ) → Prop} {x : Fin r → ℝ} (h : Approaches R x) :
    ∃ y : ℕ → Fin r → ℝ, (∀ᶠ n in atTop, Even n → R n (y n)) ∧
      ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (x i)) := by
  let e (m : ℕ) := 1 / ((m:ℝ)+1)
  have pos (m : ℕ) : 0 < e m := by unfold e; positivity
  choose u hu using fun m => eventually_atTop.1 (h (e m) (pos m))
  obtain ⟨f,lim,event⟩ := choose_level u
  have pick (n : ℕ) : ∃ z, u (f n) ≤ n → (Even n → R n z) ∧ ∀ i, |z i-x i| < e (f n) := by
    by_cases h : u (f n) ≤ n ∧ Even n
    · obtain ⟨z,hz,g⟩ := hu _ _ h.1 h.2
      exact ⟨z,fun _ => ⟨fun _ => hz,g⟩⟩
    · exact ⟨x,fun le => ⟨fun he => (h ⟨le,he⟩).elim,fun i => by simpa using pos (f n)⟩⟩
  choose y hy using pick
  refine ⟨y,event.mono (fun n l => (hy n l).1),?_⟩
  intro i
  have t : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Metric.tendsto_nhds]
  intro ε hp
  filter_upwards [event,(t.comp lim).eventually (gt_mem_nhds hp)] with n l u
  rw [Real.dist_eq]
  exact ((hy n l).2 i).trans u
end
end Coupon.Diagonal
namespace Coupon.RoundCounts
open Filter Real Finset
open scoped Topology Classical
noncomputable section
variable {r i : ℕ} {p : ℕ → ℝ}
theorem pos (n r i : ℕ) : 0 < scale n r i := exp_pos _
theorem rpow (n r i : ℕ) (hn : 0 < n) :
    scale n r i = (n:ℝ)^((i:ℝ)/r) := by
  rw [scale,Real.rpow_def_of_pos (by positivity : (0:ℝ) < n),mul_comm]
theorem zero (n r : ℕ) (hp : p 0 = 1) :
    entries p n r 0 = 1 ∧ normalized p n r 0 = 1 := by
  simp [normalized,entries,hp,scale]
theorem top (n : ℕ) (hn : 0 < n) (hr : 0 < r) : scale n r r = n := by
  rw [scale,div_self (by positivity : (r:ℝ) ≠ 0),one_mul,Real.exp_log (by positivity)]
theorem error (p : ℕ → ℝ) (n r i : ℕ) :
    |normalized p n r i - p i| ≤ (1/2)/scale n r i := by
  rw [normalized,div_sub' (by exact (pos _ _ _).ne'),abs_div,abs_of_pos (pos _ _ _),abs_sub_comm]
  apply div_le_div_of_nonneg_right _ (pos n r i).le
  simpa only [entries,mul_comm] using abs_sub_round (p i * scale n r i)
theorem grows (hr : 0 < r) (hi : 0 < i) :
    Tendsto (fun n => scale n r i) atTop atTop :=
  Real.tendsto_exp_atTop.comp ((Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity : (0:ℝ) < (i:ℝ)/r))
theorem converges (hr : 0 < r) (hp : p 0 = 1) (i : ℕ) :
    Tendsto (fun n => normalized p n r i) atTop (𝓝 (p i)) := by
  by_cases v : i = 0
  · subst i
    simp only [(zero _ _ hp).2,hp]
    exact tendsto_const_nhds
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun n => error p n r i)
      (tendsto_const_nhds.div_atTop (grows hr (Nat.pos_of_ne_zero v)))
theorem negligible (hi : i < r) :
    Tendsto (fun n : ℕ => scale n r i / n) atTop (𝓝 0) := by
  have v : (0:ℝ) < r := by exact_mod_cast Nat.zero_lt_of_lt hi
  have l : (i:ℝ)/r < 1 := (div_lt_one v).mpr (by exact_mod_cast hi)
  have t : Tendsto (fun n : ℕ => exp ((1-(i:ℝ)/r)*log n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (sub_pos.mpr l))
  apply t.inv_tendsto_atTop.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Pi.inv_apply,← exp_neg,show -((1-(i:ℝ)/r)*log n) = (i:ℝ)/r*log n-log n by ring,
    Real.exp_sub,Real.exp_log (by positivity : (0:ℝ) < n)]
  rfl
theorem fraction (hr : 0 < r) (hp : p 0 = 1) (i : ℕ) (hi : i ≤ r) :
    Tendsto (fun n : ℕ => |(entries p n r i : ℝ)| / n)
      atTop (𝓝 (if i = r then |p r| else 0)) := by
  rcases hi.eq_or_lt with e|e
  · subst i
    rw [ite_eq_left rfl]
    apply (converges hr hp r).abs.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [normalized,top n hn hr,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ n)]
  · rw [ite_eq_right e.ne]
    have t := (converges hr hp i).abs.mul (negligible e)
    rw [mul_zero] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [normalized,abs_div,abs_of_pos (pos n r i)]
    have h := pos n r i
    field_simp
theorem volume {m : ℕ} (c : Fin m → ℤ) (k : ℕ) (side : Bool) :
    (Late.blocks k side (List.ofFn c)).sum ≤
      ∑ i : Fin m, (c i).natAbs * (k+2*i.val) := by
  induction m generalizing k with
  | zero => simp [Late.blocks]
  | succ m ih =>
    rw [List.ofFn_succ,Late.blocks,List.sum_append,List.sum_replicate,smul_eq_mul,Fin.sum_univ_succ]
    apply Nat.add_le_add
    · simp only [Fin.val_zero,mul_zero,add_zero]
      apply Nat.mul_le_mul_right
      split <;> omega
    · convert ih (fun i => c i.succ) (k+2) using 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.val_succ]
      ring
theorem cost (hr : 0 < r) (hp : p 0 = 1) :
    Tendsto (fun n : ℕ => (total p n r:ℝ) / n) atTop (𝓝 ((4+2*(r:ℝ))*|p r|)) := by
  let f (i : Fin (r+1)) (n : ℕ) := (4+2*(i.val:ℝ))*(|(entries p n r i.val:ℝ)|/n)
  let v (i : Fin (r+1)) := (4+2*(i.val:ℝ)) * (if i.val = r then |p r| else 0)
  have t (i : Fin (r+1)) (_ : i ∈ univ) : Tendsto (f i) atTop (𝓝 (v i)) :=
    (fraction hr hp _ (Nat.lt_succ_iff.mp i.isLt)).const_mul _
  have u := tendsto_finsetSum univ t
  have z : ∑ i, v i = (4+2*(r:ℝ))*|p r| := by
    rw [Finset.sum_eq_single (Fin.last r)]
    · simp [v]
    · intro i _ ne
      have e : i.val ≠ r := fun h => ne (Fin.ext h)
      simp [v,e]
    · simp
  rw [z] at u
  apply u.congr'
  filter_upwards with n
  rw [total,Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  have e (a : ℤ) : (a.natAbs:ℝ) = |(a:ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  unfold f
  rw [Nat.cast_mul,e]
  push_cast
  ring
theorem room (hr : 0 < r) (hp : p 0 = 1)
    (budget : (4+2*(r:ℝ))*|p r| < 1) :
    ∀ᶠ n : ℕ in atTop, total p n r + (4+2*(r+1)) ≤ n := by
  let c := 4+2*(r+1)
  have l := (cost hr hp).add ((tendsto_const_nhds (x := (c:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at l
  filter_upwards [l.eventually (gt_mem_nhds budget),eventually_gt_atTop 0] with n h hn
  have q : (total p n r:ℝ)/n + c/(n:ℝ) < 1 := h
  rw [← add_div,div_lt_one (by positivity : (0:ℝ) < n)] at q
  exact_mod_cast q.le
theorem realize (hr : 0 < r) (hp : p 0 = 1)
    (budget : (4+2*(r:ℝ))*|p r| < 1) :
    ∀ᶠ n : ℕ in atTop, Even n → ∃ g h, Late.valid n g ∧ Late.valid n h ∧
      ∀ i ≤ r, Late.delta g h (4+2*i) = entries p n r i := by
  filter_upwards [room hr hp budget] with n h
  intro even
  let c (i : Fin (r+1)) := entries p n r i.val
  have ok (b : Bool) : (Late.blocks 4 b (List.ofFn c)).sum + 4 + 2*(List.ofFn c).length ≤ n := by
    rw [List.length_ofFn,add_assoc]
    exact le_trans (Nat.add_le_add_right (volume c 4 b) _) h
  obtain ⟨g,h,v,w,d⟩ := Late.realize n _ (Nat.even_iff.mp even) ok
  refine ⟨g,h,v,w,?_⟩
  intro i hi
  rw [d i (by simp;omega)]
  rw [List.getElem_ofFn]
end
end Coupon.RoundCounts
namespace Coupon.FactorProduct
open Polynomial Finset Filter Real
open scoped Topology Classical
noncomputable section
variable {r : ℕ}
theorem degree (x : ℝ) : (factor x).natDegree = 1 := by
  have e := natDegree_C_mul_X _ (exp_ne_zero x)
  rw [factor,natDegree_sub_eq_right_of_natDegree_lt (by rw [e,natDegree_one];omega),e]
theorem full (x : Fin r → ℝ) : (product x).natDegree = r := by
  have u (i : Fin r) (_ : i ∈ univ) : factor (x i) ≠ 0 := by
    intro e
    have h := degree (x i)
    rw [e,natDegree_zero] at h
    omega
  rw [product,natDegree_prod _ _ u]
  simp [degree]
theorem leading (x : Fin r → ℝ) :
    |(product x).coeff r| = ∏ i, exp (x i) := by
  have e := coeff_prod_of_natDegree_le (univ : Finset (Fin r)) (fun i => factor (x i)) 1
    (fun i _ => (degree _).le)
  simp only [card_univ,Fintype.card_fin,mul_one] at e
  rw [product,e,abs_prod]
  apply prod_congr rfl
  intro i _
  have z : (1 : ℝ[X]).coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by simp)
  rw [factor,Polynomial.coeff_sub,z,coeff_C_mul_X]
  simp [abs_of_pos (exp_pos _)]
theorem identity (x : Fin r → ℝ) (w : ℝ) :
    RolleZeros.poly r (product x).coeff w = ∏ i, (1-exp (x i)*w) := by
  have e := congrArg (eval w) (as_sum_range_C_mul_X_pow (product x))
  rw [full x] at e
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] at e
  rw [RolleZeros.poly,← e]
  simp [product,factor,eval_prod]
theorem constant (x : Fin r → ℝ) : (product x).coeff 0 = 1 := by
  simp [product,coeff_zero_eq_eval_zero,eval_prod,factor]
theorem graphs (hr : 0 < r) (x : Fin r → ℝ) (budget : ∑ i, x i < -log (4+2*(r:ℝ))) :
    ∀ᶠ n : ℕ in atTop, Even n → ∃ g h, Late.valid n g ∧ Late.valid n h ∧
      Late.delta g h 4 = 1 ∧
      (∀ j < 4, g.count j = h.count j) ∧
      ∀ i ≤ r, Late.delta g h (4+2*i) = RoundCounts.entries (product x).coeff n r i := by
  have b := RootOrder.leading_budget x budget
  rw [← leading] at b
  filter_upwards [RoundCounts.realize hr (constant x) b] with n q
  intro e
  obtain ⟨g,h,u,v,d⟩ := q e
  refine ⟨g,h,u,v,?_,?_,d⟩
  · simpa using (d 0 (Nat.zero_le _)).trans (RoundCounts.zero n r (constant x)).1
  · intro j hj
    rw [List.count_eq_zero_of_not_mem (show j ∉ g from fun e => hj.not_ge (u.2 j e).1),
      List.count_eq_zero_of_not_mem (show j ∉ h from fun e => hj.not_ge (v.2 j e).1)]
end
end Coupon.FactorProduct
namespace Coupon.StrictSigns
open Set Real Filter FactorProduct
open scoped Topology Classical
noncomputable section
variable {r : ℕ}
theorem remove (x : Fin r → ℝ) (i : Fin r) (t : ℝ) :
    value x t = (1-exp (x i-t))*other x i t := by
  rw [value,identity,other,exp_sub,div_eq_mul_inv,← Real.exp_neg]
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
theorem nonzero (x : Fin r → ℝ) (hx : StrictMono x) (i : Fin r) :
    other x i (x i) ≠ 0 := by
  unfold other
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw [← exp_add,← sub_eq_add_neg,sub_ne_zero]
  exact fun e => (Finset.mem_erase.mp hj).1 (hx.injective (sub_eq_zero.mp
    (Real.exp_injective (e.symm.trans Real.exp_zero.symm))))
theorem persist (x : Fin r → ℝ) (hx : StrictMono x) (i : Fin r) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), value x (x i-δ) * value x (x i+δ) < 0 := by
  have c : Continuous (other x i) := by unfold other; fun_prop
  have l : Tendsto (fun δ => other x i (x i-δ)*other x i (x i+δ)) (𝓝[>] (0:ℝ))
      (𝓝 (other x i (x i)*other x i (x i))) := by
    have u : Tendsto (fun δ : ℝ => x i-δ) (𝓝[>] 0) (𝓝 (x i)) := by
      simpa using (tendsto_const_nhds (x := x i)).sub
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
    have v : Tendsto (fun δ : ℝ => x i+δ) (𝓝[>] 0) (𝓝 (x i)) := by
      simpa using (tendsto_const_nhds (x := x i)).add
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
    exact (c.continuousAt.tendsto.comp u).mul (c.continuousAt.tendsto.comp v)
  have p := mul_self_pos.mpr (nonzero x hx i)
  filter_upwards [l.eventually (lt_mem_nhds p),self_mem_nhdsWithin] with δ h hd
  have q : 0 < δ := hd
  rw [remove x i,remove x i,mul_mul_mul_comm]
  apply mul_neg_of_neg_of_pos _ h
  apply mul_neg_of_neg_of_pos
  · exact sub_neg.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  · exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
theorem simultaneous (x : Fin r → ℝ) (hx : StrictMono x) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ (∀ i, value x (x i-δ) * value x (x i+δ) < 0) ∧
      ∀ i j, i < j → x i+δ < x j-δ := by
  have gaps : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i j, i < j → x i+δ < x j-δ := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i < j
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (show 0 < (x j-x i)/2 by linarith [hx h]))] with δ d
      intro _
      linarith
    · exact Eventually.of_forall fun _ e => (h e).elim
  have all := eventually_all.mpr (persist x hx)
  have p : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have u : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < ε :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds he)
  exact (p.and (u.and (all.and gaps))).exists
end
end Coupon.StrictSigns
namespace Coupon.Endpoint
open Filter Real WindowGrid ScaleLimits DrawGrid
open scoped Topology Classical
noncomputable section
variable {r : ℕ}
theorem rounded (hr : 0 < r) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, x ≤ center r n (start r n x) ∧
      center r n (start r n x) < x + 2/(n:ℝ) := by
  filter_upwards [threshold hr x, Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop |>.eventually (eventually_ge_atTop ((-x)*(r:ℝ)))] with n hn l
  have p : (0:ℝ) < n := by exact_mod_cast hn.1
  change -x*(r:ℝ) ≤ log n at l
  have e : 0 ≤ x + log n / r := by
    have v := (le_div_iff₀ (by positivity : (0:ℝ) < r)).mpr l
    linarith
  have h := Nat.ceil_lt_add_one (show 0 ≤ (x+log n/r)*n/2 from by positivity)
  refine ⟨(cutoff hn.1 _ _ _).mp le_rfl,?_⟩
  rw [center,start,sub_lt_iff_lt_add,div_lt_iff₀ p]
  rw [add_mul (x+2/(n:ℝ)),add_mul x (2/(n:ℝ)),div_mul_cancel₀ _ p.ne']
  linarith
theorem centered (hr : 0 < r) (x : ℝ) :
    Tendsto (fun n => center r n (start r n x)) atTop (𝓝 x) := by
  have z := (tendsto_const_nhds (x := x)).add
    ((tendsto_const_nhds (x := (2:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at z
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
    ((rounded hr x).mono fun _ h => h.1) ((rounded hr x).mono fun _ h => h.2.le)
theorem below (hr : 0 < r) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, (start r n x:ℝ)/n ≤ log n := by
  have l : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(centered hr x).eventually (gt_mem_nhds (show x < x+1 by linarith)),
    l.eventually (eventually_ge_atTop (x+1)), l.eventually (eventually_ge_atTop 0)] with n h u v
  have q : log n / r ≤ log n := div_le_self v (by exact_mod_cast hr)
  rw [center,mul_div_assoc] at h
  linarith
theorem parameter (hr : 0 < r) (x : ℝ) :
    Tendsto (fun n => coord r n 4 (start r n x)) atTop (𝓝 (exp (-x))) := by
  have n : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have v : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp n
  have a := (centered hr x).neg
  have b := a.sub (v.const_mul (4*4))
  rw [mul_zero,sub_zero] at b
  have h : ∀ᶠ n : ℕ in atTop,
      -center r n (start r n x) - 4*4*(log n/n) ≤ log (coord r n 4 (start r n x)) ∧
      log (coord r n 4 (start r n x)) ≤ -center r n (start r n x) := by
    filter_upwards [eventually_ge_atTop 8,below hr x] with n hn h
    exact ScaleLimits.scale (by omega) (by norm_num) (by exact_mod_cast hn) _ le_rfl h
  have t := tendsto_of_tendsto_of_tendsto_of_le_of_le' b a
    (h.mono fun _ q => q.1) (h.mono fun _ q => q.2)
  simpa only [coord,Real.log_exp] using t.rexp
theorem increasing (hr : 0 < r) {x y : ℝ} (h : x < y) :
    ∀ᶠ n in atTop, start r n x < start r n y := by
  filter_upwards [eventually_gt_atTop 0,(centered hr x).eventually (gt_mem_nhds h)] with n p v
  exact lt_of_not_ge (fun u => v.not_ge ((cutoff p _ _ _).mp u))
theorem approach (hr : 0 < r) (x : Fin r → ℝ) (t : ℝ) (ε : RolleZeros.Frame)
    (z : ∀ i ≤ r, Tendsto (fun n => ε i n (coord r n 4 (start r n t))) atTop (𝓝 0)) :
    Tendsto (fun n => model r ε n (RoundCounts.normalized (FactorProduct.product x).coeff n r)
      (coord r n 4 (start r n t))) atTop (𝓝 (StrictSigns.value x t)) := by
  unfold model StrictSigns.value RolleZeros.poly
  apply tendsto_finsetSum
  intro i hi
  have a := RoundCounts.converges hr (FactorProduct.constant x) i
  have b := (parameter hr t).pow i
  have c := (z i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).const_add 1
  simpa only [add_zero,mul_one] using (a.mul b).mul c
theorem transfer (hr : 0 < r) (x : Fin r → ℝ) (a b : ℝ)
    (neg : StrictSigns.value x a * StrictSigns.value x b < 0)
    (ε : RolleZeros.Frame)
    (za : ∀ i ≤ r, Tendsto (fun n => ε i n (coord r n 4 (start r n a))) atTop (𝓝 0))
    (zb : ∀ i ≤ r, Tendsto (fun n => ε i n (coord r n 4 (start r n b))) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ → ℝ,
      (∀ t ∈ ({a,b} : Set ℝ), ∃ v : ℝ, 0 < v ∧
        model r ε n (RoundCounts.normalized (FactorProduct.product x).coeff n r)
          (coord r n 4 (start r n t)) = v*s (start r n t)) →
      s (start r n a) * s (start r n b) < 0 := by
  have q := ((approach hr x a ε za).mul (approach hr x b ε zb)).eventually (gt_mem_nhds neg)
  filter_upwards [q] with n h
  intro s u
  obtain ⟨v,hv,e⟩ := u a (by simp)
  obtain ⟨w,hw,f⟩ := u b (by simp)
  rw [e,f,mul_mul_mul_comm] at h
  exact neg_of_mul_neg_right h (mul_pos hv hw).le
end
end Coupon.Endpoint
namespace Coupon.Attainment
open Filter Real WindowGrid ScaleLimits DrawGrid StrictSigns Endpoint
open scoped Topology Classical
noncomputable section
variable {r : ℕ}
theorem at_grid (hr : 0 < r) (x : Fin r → ℝ) (hx : StrictMono x)
    (s : ℕ → ℕ → ℝ) (signs : ∀ a b : ℝ, value x a * value x b < 0 →
      ∀ᶠ n in atTop, Even n → s n (start r n a)*s n (start r n b) < 0)
    (bound : ∀ t : ℝ, ∀ᶠ n in atTop, Even n →
      ∃ S : Finset ℕ, S.card ≤ r ∧ ∀ b, b ∈ S ↔ t ≤ center r n b ∧ Reversal (s n) b)
    {η : ℝ} (p : 0 < η) :
    ∀ᶠ n in atTop, Even n → ∃ d : Fin r → ℕ, LastDraw.Last (s n) d ∧
      ∀ i, |center r n (d i) - x i| < η := by
  obtain ⟨δ,q,v,neg,gap⟩ := simultaneous x hx p
  let a := x ⟨0,hr⟩ - η
  let l (n : ℕ) (i : Fin r) := start r n (x i - δ)
  let u (n : ℕ) (i : Fin r) := start r n (x i + δ)
  have lo : ∀ᶠ n in atTop, ∀ i, start r n a < l n i := by
    apply eventually_all.mpr
    intro i
    apply increasing hr
    have h := hx.monotone (show (⟨0,hr⟩ : Fin r) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
    unfold a
    linarith
  have hi : ∀ᶠ n in atTop, ∀ i, center r n (u n i) < x i + η :=
    eventually_all.mpr fun i => (centered hr _).eventually (gt_mem_nhds (by linarith))
  have lt : ∀ᶠ n in atTop, ∀ i, l n i < u n i :=
    eventually_all.mpr fun i => increasing hr (by linarith)
  have dis : ∀ᶠ n in atTop, ∀ i j, i < j → u n i ≤ l n j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i < j
    · exact (increasing hr (gap i j h)).mono fun n e _ => e.le
    · exact Eventually.of_forall fun n e => (h e).elim
  have sg : ∀ᶠ n in atTop, ∀ i, Even n → s n (l n i) * s n (u n i) < 0 :=
    eventually_all.mpr fun i => signs _ _ (neg i)
  filter_upwards [eventually_gt_atTop 0,bound a,lo,hi,lt,dis,sg] with n hn b z y w e g
  intro even
  obtain ⟨S,c,mem⟩ := b even
  have exactS (d : ℕ) : d ∈ S ↔ start r n a ≤ d ∧ Reversal (s n) d := by
    rw [mem,cutoff hn]
  obtain ⟨d,hd,br⟩ := LastDraw.intervals (l n) (u n) (fun i => (z i).le) w e
    (fun i => g i even) ⟨S,c,exactS⟩
  refine ⟨d,hd,?_⟩
  intro i
  have lb := (cutoff hn _ _ (x i-δ)).mp (br i).1.le
  have ub : center r n (d i) ≤ center r n (u n i) := by
    unfold center
    apply sub_le_sub _ le_rfl
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (br i).2) (by positivity)
  rw [abs_lt]
  constructor <;> linarith [y i]
theorem endpoint_signs (hr : 0 < r) (x : Fin r → ℝ) (s : ℕ → ℕ → ℝ)
    (ε : RolleZeros.Frame)
    (err : ∀ t : ℝ, ∀ i ≤ r, Tendsto (fun n => ε i n (coord r n 4 (start r n t))) atTop (𝓝 0))
    (rel : ∀ t : ℝ, ∀ᶠ n in atTop, Even n → ∃ v : ℝ, 0 < v ∧
      model r ε n (RoundCounts.normalized (FactorProduct.product x).coeff n r)
        (coord r n 4 (start r n t)) = v*s n (start r n t)) :
    ∀ a b : ℝ, value x a * value x b < 0 →
      ∀ᶠ n in atTop, Even n → s n (start r n a)*s n (start r n b) < 0 := by
  intro a b h
  filter_upwards [transfer hr x a b h ε (err a) (err b),rel a,rel b] with n t u v
  intro en
  apply t
  intro w hw
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
  rcases hw with rfl|rfl
  · exact u en
  · exact v en
end
end Coupon.Attainment
namespace Coupon.TwoRoots
open Filter Real FactorProduct RoundCounts
open scoped Topology Classical
noncomputable section
theorem order : StrictMono x := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have e : i = 0 := Fin.ext (by omega)
  rw [e]
  change -log 8 < -log 2
  exact neg_lt_neg (Real.log_lt_log (by norm_num) (by norm_num))
theorem budget : (∑ i, x i) < -log (4+2*(↑(2:ℕ):ℝ)) := by
  rw [Fin.sum_univ_two]
  change -log 8 + -log 2 < _
  norm_num
  linarith [Real.log_pos (show (1:ℝ) < 2 by norm_num)]
theorem factors (w : ℝ) :
    RolleZeros.poly 2 p w = (1-w/8)*(1-w/2) := by
  rw [p,identity,Fin.prod_univ_two]
  change (1-exp (-log 8)*w)*(1-exp (-log 2)*w) = _
  rw [exp_neg,exp_log (by norm_num : (0:ℝ) < 8),exp_neg,exp_log (by norm_num : (0:ℝ) < 2)]
  ring
theorem coefficients : p 0 = 1 ∧ p 1 = -5/8 ∧ p 2 = 1/16 := by
  have a : p 0 = 1 := constant x
  have f := factors 1
  have g := factors (-1)
  norm_num [RolleZeros.poly,Finset.sum_range_succ,a] at f g
  exact ⟨a,by linarith,by linarith⟩
theorem growth : Tendsto size atTop atTop := by
  have t : Tendsto (fun m : ℕ => 8*m) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop n).mono fun m h => by omega
  exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp t
theorem integers (m : ℕ) (hm : 0 < m) :
    entries p (size m) 2 0 = 1 ∧ entries p (size m) 2 1 = -5*(m:ℤ) ∧
      entries p (size m) 2 2 = 4*(m:ℤ)^2 := by
  have z : 0 < size m := by unfold size; positivity
  have s : scale (size m) 2 1 = 8*(m:ℝ) := by
    rw [scale,show ((1:ℕ):ℝ) / (2:ℕ) * log (size m) = log (size m)/2 by norm_num;ring,
      Real.exp_half,Real.exp_log (by positivity : (0:ℝ) < size m),size]
    push_cast
    rw [Real.sqrt_sq (by positivity)]
  refine ⟨(zero _ _ coefficients.1).1,?_,?_⟩
  · rw [entries,coefficients.2.1,s,show -5/8*(8*(m:ℝ)) = ((-5*(m:ℤ):ℤ):ℝ) by push_cast;ring]
    rw [round_intCast]
  · rw [entries,coefficients.2.2,top _ z (by decide)]
    have q : (1:ℝ)/16*size m = ((4*(m:ℤ)^2:ℤ):ℝ) := by unfold size;push_cast;ring
    rw [q,round_intCast]
theorem specification :
    ∀ᶠ m in atTop, ∃ g h, Late.valid (size m) g ∧ Late.valid (size m) h ∧
      Late.delta g h 4 = 1 ∧ Late.delta g h 6 = -5*(m:ℤ) ∧ Late.delta g h 8 = 4*(m:ℤ)^2 := by
  filter_upwards [growth.eventually (graphs (by decide) x budget),eventually_gt_atTop 0] with m f hm
  have e : Even (size m) := by
    rw [Nat.even_iff,size]
    simp [Nat.pow_mod,Nat.mul_mod]
  obtain ⟨g,h,u,v,a,_,d⟩ := f e
  obtain ⟨_,b,c⟩ := integers m hm
  exact ⟨g,h,u,v,a,(d 1 (by decide)).trans b,(d 2 (by decide)).trans c⟩
theorem square_form (m : ℕ) :
    Real.sqrt (size m) = 8*(m:ℝ) ∧
    ((-5*(m:ℤ):ℤ):ℝ) = -5*Real.sqrt (size m)/8 ∧
    ((4*(m:ℤ)^2:ℤ):ℝ) = (size m:ℝ)/16 := by
  unfold size
  push_cast
  rw [Real.sqrt_sq (by positivity)]
  exact ⟨rfl,by ring,by ring⟩
theorem scale_limit {d : ℕ → ℕ} {x : ℝ}
    (h : Tendsto (fun m => WindowGrid.center 2 (size m) (d m)) atTop (𝓝 x)) :
    Tendsto (fun m => (d m:ℝ)/((size m:ℝ)*log (size m)/4)) atTop (𝓝 1) := by
  have v : Tendsto (fun m => log (size m)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp growth)
  have t := (h.div_atTop v).const_mul 2 |>.const_add 1
  rw [mul_zero,add_zero] at t
  apply t.congr'
  filter_upwards [growth.eventually (eventually_gt_atTop 0),
    v.eventually (eventually_gt_atTop 0)] with m p q
  unfold WindowGrid.center
  push_cast
  field_simp
  ring
end
end Coupon.TwoRoots
namespace Coupon.Families
open Filter Real WindowGrid ScaleLimits LastDraw DrawGrid
open scoped Topology Classical
noncomputable section
variable {r : ℕ} {P : Law}
theorem sequence (hr : 0 < r) (x : Fin r → ℝ) (hx : ∑ i, x i < -log (4+2*(r:ℝ))) :
    ∃ g h : ℕ → List ℕ, ∀ᶠ n in atTop, Even n → fits r n x (g n) (h n) := by
  have pick (n : ℕ) : ∃ g h, (∃ G H, fits r n x G H) → fits r n x g h := by
    by_cases e : ∃ G H, fits r n x G H
    · obtain ⟨g,h,u⟩ := e
      exact ⟨g,h,fun _ => u⟩
    · exact ⟨[],[],fun t => (e t).elim⟩
  choose g h v using pick
  exact ⟨g,h,(FactorProduct.graphs hr x hx).mono fun n t en => v n (t en)⟩
theorem given (hr : 0 < r) (c : count P r) (b : basis P r)
    (x : Fin r → ℝ) (hx : StrictMono x) (g h : ℕ → List ℕ)
    (m : ∀ᶠ n in atTop, Even n → fits r n x (g n) (h n)) :
    Diagonal.Approaches (fun n => coordinates P r n (g n) (h n)) x := by
  obtain ⟨ε,z,u⟩ := b x g h m
  let s := fun n => diff P (g n) (h n)
  have e := Attainment.endpoint_signs hr x s ε z u
  have co (t : ℝ) : ∀ᶠ n in atTop, Even n →
      ∃ S : Finset ℕ, S.card ≤ r ∧ ∀ d, d ∈ S ↔ t ≤ center r n d ∧ Reversal (s n) d := by
    filter_upwards [m,c t] with n v w
    intro en
    exact w _ _ (v en).1 (v en).2.1
  intro δ p
  filter_upwards [Attainment.at_grid hr x hx s e co p] with n t
  intro en
  obtain ⟨d,f,l⟩ := t en
  exact ⟨fun i => center r n (d i),⟨d,f,fun _ => rfl⟩,l⟩
theorem strict (hr : 0 < r) (c : count P r) (b : basis P r)
    (x : Fin r → ℝ) (hx : StrictMono x) (budget : ∑ i, x i < -log (4+2*(r:ℝ))) :
    Diagonal.Approaches (attainable P r) x := by
  obtain ⟨g,h,m⟩ := sequence hr x budget
  intro δ p
  filter_upwards [m,given hr c b x hx g h m δ p] with n u t
  intro en
  obtain ⟨y,d,e⟩ := t en
  exact ⟨y,⟨g n,h n,(u en).1,(u en).2.1,d⟩,e⟩
theorem boundary (hr : 0 < r) (c : count P r) (b : basis P r)
    (x : Fin r → ℝ) (hx : Monotone x) (budget : ∑ i, x i ≤ -log (4+2*(r:ℝ))) :
    ∃ y : ℕ → Fin r → ℝ, (∀ᶠ n in atTop, Even n → attainable P r n (y n)) ∧
      ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (x i)) :=
  Diagonal.whole (Diagonal.closure _ hr x hx budget (strict hr c b))
end
end Coupon.Families
namespace Coupon.PairLimit
open Real Filter Families TwoRoots WindowGrid LastDraw
open scoped Topology Classical
noncomputable section
theorem even_size (m : ℕ) : Even (size m) := by
  rw [Nat.even_iff,size]
  simp [Nat.pow_mod,Nat.mul_mod]
theorem pair (P : Law) (c : count P 2) (b : basis P 2) :
    ∃ (g h : ℕ → List ℕ) (d : ℕ → Fin 2 → ℕ),
      (∀ᶠ m in atTop, Late.valid (size m) (g m) ∧ Late.valid (size m) (h m) ∧
        Late.delta (g m) (h m) 4 = 1 ∧ Late.delta (g m) (h m) 6 = -5*(m:ℤ) ∧
        Late.delta (g m) (h m) 8 = 4*(m:ℤ)^2 ∧ Last (diff P (g m) (h m)) (d m)) ∧
      (∀ i, Tendsto (fun m => center 2 (size m) (d m i)) atTop (𝓝 (x i))) ∧
      ∀ i, Tendsto (fun m => (d m i:ℝ)/((size m:ℝ)*log (size m)/4)) atTop (𝓝 1) := by
  obtain ⟨g,h,v⟩ := sequence (by decide) x budget
  obtain ⟨y,u,t⟩ := Diagonal.whole (given (by decide) c b x order g h v)
  have pick (n : ℕ) : ∃ D : Fin 2 → ℕ, coordinates P 2 n (g n) (h n) (y n) →
      Last (diff P (g n) (h n)) D ∧ ∀ i, y n i = center 2 n (D i) := by
    by_cases e : coordinates P 2 n (g n) (h n) (y n)
    · obtain ⟨D,q⟩ := e
      exact ⟨D,fun _ => q⟩
    · exact ⟨fun _ => 0,fun h => (e h).elim⟩
  choose d hd using pick
  have lim (i : Fin 2) :
      Tendsto (fun m => center 2 (size m) (d (size m) i)) atTop (𝓝 (x i)) := by
    apply ((t i).comp growth).congr'
    filter_upwards [growth.eventually u] with m h
    exact (hd _ (h (even_size _))).2 i
  refine ⟨g ∘ size,h ∘ size,d ∘ size,?_,lim,fun i => scale_limit (lim i)⟩
  filter_upwards [growth.eventually v,growth.eventually u,eventually_gt_atTop 0] with m a e p
  obtain ⟨ag,ah,v4,_,dlt⟩ := a (even_size _)
  obtain ⟨_,b6,b8⟩ := integers m p
  exact ⟨ag,ah,v4,(dlt 1 (by decide)).trans b6,(dlt 2 (by decide)).trans b8,
    (hd _ (e (even_size _))).1⟩
end
end Coupon.PairLimit
namespace Coupon.Latest
open Families Filter Real WindowGrid LastDraw
open scoped Topology Classical
noncomputable section
variable {r : ℕ} {P : Law}
theorem upper (hr : 0 < r) (h : tight P hr) {a : ℝ} (ha : endpoint r < a) :
    ∀ᶠ n in atTop, ∀ d ∈ locations P hr n, center r n d < a := by
  by_contra bad
  have unb : ∀ m, ∃ n ≥ m, ∃ D : Fin r → ℕ, witness P n D ∧
      a ≤ center r n (D ⟨0,hr⟩) := by
    intro m
    by_contra no
    apply bad
    filter_upwards [eventually_ge_atTop m] with n l
    rintro d ⟨D,v,rfl⟩
    exact lt_of_not_ge (fun e => no ⟨n,l,D,v,e⟩)
  choose N high D data using unb
  have growth : Tendsto N atTop atTop :=
    tendsto_atTop.2 fun m => (eventually_ge_atTop m).mono fun n l => l.trans (high n)
  obtain ⟨φ,x,_,v,b,t⟩ := h a N D growth (fun m => (data m).1) (fun m => (data m).2)
  have e : a ≤ x ⟨0,hr⟩ := ge_of_tendsto (t _) (Eventually.of_forall fun m => (data (φ m)).2)
  exact ha.not_ge (e.trans (BoundaryLimit.first hr v b))
theorem bounded (hr : 0 < r) (h : tight P hr) :
    ∀ᶠ n in atTop, BddAbove (locations P hr n) := by
  filter_upwards [upper hr h (by linarith : endpoint r < endpoint r+1),
    eventually_gt_atTop 0] with n v p
  refine ⟨start r n (endpoint r+1),?_⟩
  intro d hd
  exact (lt_of_not_ge (fun l => (v d hd).not_ge ((cutoff p _ _ _).mp l))).le
theorem lower (hr : 0 < r) (c : count P r) (b : basis P r) {a : ℝ} (ha : a < endpoint r) :
    ∀ᶠ n : ℕ in atTop, Even n → ∃ d ∈ locations P hr n, a < center r n d := by
  let x : Fin r → ℝ := fun _ => endpoint r
  have e : Monotone x ∧ ∑ i, x i = -log (4+2*(r:ℝ)) := BoundaryLimit.equality hr
  obtain ⟨y,v,t⟩ := Families.boundary hr c b x e.1 e.2.le
  filter_upwards [v,(t ⟨0,hr⟩).eventually (lt_mem_nhds ha)] with n w l
  intro even
  obtain ⟨g,h,vg,vh,D,u,eq⟩ := w even
  exact ⟨D ⟨0,hr⟩,⟨D,⟨g,h,vg,vh,u⟩,rfl⟩,by rw [← eq]; exact l⟩
theorem maximum (hr : 0 < r) (h : tight P hr) (c : count P r) (b : basis P r) :
    ∀ᶠ n in atTop, Even n → IsGreatest (locations P hr n) (latest P hr n) := by
  filter_upwards [bounded hr h,lower hr c b (by linarith : endpoint r-1 < endpoint r)] with n bd e
  intro even
  obtain ⟨d,v,_⟩ := e even
  exact ⟨Nat.sSup_mem ⟨d,v⟩ bd,fun _ t => le_csSup bd t⟩
theorem limit (hr : 0 < r) (h : tight P hr) (c : count P r) (b : basis P r) :
    Tendsto (fun n => center r n (latest P hr n)) evens (𝓝 (endpoint r)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    apply eventually_inf_principal.mpr
    filter_upwards [maximum hr h c b,lower hr c b ha] with n mx l
    intro even
    obtain ⟨d,v,u⟩ := l even
    apply u.trans_le
    unfold center
    apply sub_le_sub _ le_rfl
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (mx even).2 v) (by positivity)
  · intro a ha
    apply eventually_inf_principal.mpr
    filter_upwards [maximum hr h c b,upper hr h ha] with n mx up
    intro even
    exact up _ (mx even).1
theorem formula (hr : 0 < r) (h : tight P hr) (c : count P r) (b : basis P r) :
    ∃ e : ℕ → ℝ, Tendsto e evens (𝓝 0) ∧ ∀ᶠ n in atTop, Even n →
      (latest P hr n : ℝ) = (n:ℝ)/(2*r) * (log n - log (4+2*(r:ℝ)) + e n) := by
  let e := fun n => (r:ℝ) * (center r n (latest P hr n)-endpoint r)
  have t := ((limit hr h c b).sub_const (endpoint r)).const_mul (r:ℝ)
  rw [sub_self,mul_zero] at t
  refine ⟨e,t,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro _
  unfold e center endpoint
  field_simp
  ring
theorem necessary (hr : 0 < r) (h : tight P hr) (N : ℕ → ℕ) (growth : Tendsto N atTop atTop)
    (x : Fin r → ℝ) (y : ℕ → Fin r → ℝ)
    (cv : ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (x i)))
    (mem : ∀ᶠ n in atTop, attainable P r (N n) (y n)) :
    Monotone x ∧ (∑ i, x i) ≤ -log (4+2*(r:ℝ)) := by
  let a := x ⟨0,hr⟩-1
  obtain ⟨m,hm⟩ := eventually_atTop.1 (mem.and ((cv ⟨0,hr⟩).eventually
    (lt_mem_nhds (show a < x ⟨0,hr⟩ by unfold a; linarith))))
  have pick (j : ℕ) : ∃ d : Fin r → ℕ, witness P (N (m+j)) d ∧
      a ≤ center r (N (m+j)) (d ⟨0,hr⟩) ∧ ∀ i, y (m+j) i = center r (N (m+j)) (d i) := by
    obtain ⟨⟨g,h,u,v,d,e,q⟩,l⟩ := hm (m+j) (by omega)
    exact ⟨d,⟨g,h,u,v,e⟩,by rw [← q];exact l.le,q⟩
  choose D data using pick
  have sh : Tendsto (fun j => m+j) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun j l => by omega
  obtain ⟨φ,z,inc,s,u,t⟩ := h a (fun j => N (m+j)) D (growth.comp sh)
    (fun j => (data j).1) (fun j => (data j).2.1)
  have eq : x = z := by
    funext i
    apply tendsto_nhds_unique (((cv i).comp sh).comp inc.tendsto_atTop)
    exact (t i).congr' (Eventually.of_forall fun j => ((data (φ j)).2.2 i).symm)
  exact eq.symm ▸ And.intro s u
end
end Coupon.Latest
namespace Coupon.Sequential
open Filter Real WindowGrid ScaleLimits DrawGrid RolleZeros LastDraw Families
open scoped Topology Classical
noncomputable section
variable {r n k : ℕ} {P : Law} {g h : List ℕ}
theorem bounds (hr : 0 < r) (v : First n k g h) :
    1 ≤ |coeff r n k g h 0| ∧ ((k:ℝ)+2*r)*|coeff r n k g h r| ≤ 1 := by
  obtain ⟨ag,ah,lo,hi,_,gt⟩ := v
  have p : 0 < n := by omega
  have q : (1:ℤ) ≤ Late.delta g h k := by unfold Late.delta;omega
  have q' : (1:ℝ) ≤ (Late.delta g h k:ℝ) := by exact_mod_cast q
  constructor
  · simpa [coeff,RoundCounts.scale] using q'.trans (le_abs_self _)
  · let d := Late.delta g h (k+2*r)
    have e : (d.natAbs:ℝ) = |(d:ℝ)| := by
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    have z : (d.natAbs:ℝ)*((k:ℝ)+2*r) ≤ n := by
      exact_mod_cast Late.delta_volume g h (k+2*r) n ag.1 ah.1
    rw [e,mul_comm] at z
    rw [coeff,RoundCounts.top _ p hr,abs_div,abs_of_pos (by positivity : (0:ℝ) < n),
      ← mul_div_assoc,div_le_one (by positivity : (0:ℝ) < n)]
    exact z
theorem prepare (hr : 0 < r) (band : Band P r) (a : ℝ)
    (N K : ℕ → ℕ) (g h : ℕ → List ℕ) (growth : Tendsto N atTop atTop)
    (v : ∀ m, First (N m) (K m) (g m) (h m)) :
    ∃ (I : Domains) (ε : Frame) (U : ℕ → ℕ) (B : ℝ),
      (∀ m, (I m).OrdConnected) ∧ (∀ m, ∀ y ∈ I m, 0 < y) ∧
      (∀ m, ∀ y ∈ I m, y ≤ B) ∧ (∀ i ≤ r, Small I r (ε i)) ∧
      ∀ᶠ m in atTop, 0 < N m ∧ start r (N m) (a-1) + (r+1) ≤ start r (N m) a ∧
        (U m:ℝ)/N m ≤ log (N m) ∧ (∀ d, U m ≤ d → 0 < diff P (g m) (h m) d) ∧
        Models (diff P (g m) (h m)) (I m) (model r ε m (coeff r (N m) (K m) (g m) (h m)))
          (coord r (N m) (K m)) (start r (N m) (a-1)) (U m) ∧
        AtMost (I m) (model r ε m (coeff r (N m) (K m) (g m) (h m))) r := by
  obtain ⟨I,ε,U,B,hc,hp,hb,sm,_,q⟩ := band (a-1) N K g h growth v
  refine ⟨I,ε,U,B,hc,hp,hb,sm,?_⟩
  filter_upwards [q,growth.eventually (threshold hr a),analytic hr hc hp sm] with m hq hn h
  obtain ⟨cont,z⟩ := h _ (abs_pos.mp (lt_of_lt_of_le zero_lt_one (bounds hr (v m)).1))
  have k : 2*(K m:ℝ) ≤ N m := by exact_mod_cast (v m).2.2.2.1
  exact ⟨hn.1,hn.2,hq.1,hq.2.1,
    ⟨hc m,cont,(ScaleLimits.anti hn.1 (by positivity) k r).strictAntiOn _,hq.2.2⟩,z⟩
theorem uniform (hr : 0 < r) (band : Band P r) (o : Oriented P) : Families.count P r := by
  intro a
  by_contra bad
  have pick (m : ℕ) : ∃ n ≥ m, ∃ G H k, First n k G H ∧
      ¬∃ S : Finset ℕ, S.card ≤ r ∧
        ∀ d, d ∈ S ↔ a ≤ center r n d ∧ Reversal (diff P G H) d := by
    by_contra no
    apply bad
    filter_upwards [eventually_ge_atTop m] with n l
    intro g h vg vh
    rcases o n g h vg vh with z|⟨G,H,k,u,v⟩
    · refine ⟨∅,by simp,?_⟩
      intro d
      simp [Reversal,Crossing,z]
    · simp_rw [v]
      exact by_contra fun e => no ⟨n,l,G,H,k,u,e⟩
  choose N grow G H K f using pick
  have tend : Tendsto N atTop atTop :=
    tendsto_atTop.2 fun m => (eventually_ge_atTop m).mono fun n l => l.trans (grow n)
  obtain ⟨_,_,_,_,_,_,_,_,e⟩ := prepare hr band a N K G H tend (fun m => (f m).1)
  obtain ⟨m,p,l,_,t,z,v⟩ := e.exists
  obtain ⟨S,c,h⟩ := at_most_tail z v t _ l
  exact (f m).2 ⟨S,c,fun d => by rw [h,cutoff p]⟩
theorem orient_witness (hr : 0 < r) (o : Oriented P) {D : Fin r → ℕ}
    (d : Latest.witness P n D) :
    ∃ G H k, First n k G H ∧ Last (diff P G H) D := by
  obtain ⟨g,h,u,v,q⟩ := d
  rcases o n g h u v with z|⟨G,H,k,t,e⟩
  · obtain ⟨a,f⟩ := q.2.1 ⟨0,hr⟩
    exact ((ends f).1 (z a)).elim
  · refine ⟨G,H,k,t,?_⟩
    simp only [Last,← e]
    exact q
theorem tightness (hr : 0 < r) (band : Band P r) (o : Oriented P) : Latest.tight P hr := by
  intro a N D growth wit lo
  choose G H K u using fun m => orient_witness hr o (wit m)
  have v (m : ℕ) := (u m).1
  let A := fun m => coeff r (N m) (K m) (G m) (H m)
  let w := fun m => coord r (N m) (K m)
  obtain ⟨I,ε,U,B,hc,hp,bd,sm,ok⟩ := prepare hr band a N K G H growth v
  have select (m : ℕ) (cond : 0 < N m ∧ start r (N m) (a-1) + (r+1) ≤ start r (N m) a ∧
      (U m:ℝ)/N m ≤ log (N m) ∧ (∀ d, U m ≤ d → 0 < diff P (G m) (H m) d) ∧
      Models (diff P (G m) (H m)) (I m) (model r ε m (A m)) (w m)
        (start r (N m) (a-1)) (U m) ∧ AtMost (I m) (model r ε m (A m)) r) :
      ∃ y, Roots (I m) (model r ε m (A m)) r y ∧
        ∀ i : Fin r, (D m i:ℝ)/N m ≤ log (N m) ∧
          ∃ j < D m i, D m i ≤ j+(r+1) ∧ w m (D m i) < y i.rev.val ∧ y i.rev.val < w m j := by
    obtain ⟨p,l,b,t,modl,z⟩ := cond
    let x := fun i : ℕ => if hi : i < r then D m (Fin.rev ⟨i,hi⟩) else 0
    have e (i : Fin r) : x i.val = D m i.rev := by simp [x,i.isLt]
    have mem (i : ℕ) (hi : i < r) :
        start r (N m) (a-1) + (r+1) ≤ x i ∧ Reversal (diff P (G m) (H m)) (x i) := by
      rw [e ⟨i,hi⟩]
      have q := (cutoff p _ _ _).mpr (lo m)
      have d := (u m).2.1.monotone (show (⟨0,hr⟩ : Fin r) ≤ (⟨i,hi⟩ : Fin r).rev
        from Fin.mk_le_mk.mpr (Nat.zero_le _))
      exact ⟨l.trans (q.trans d),(u m).2.2.1 _⟩
    have dec (i : ℕ) (hi : i+1 < r) : x (i+1) < x i := by
      rw [e ⟨i+1,hi⟩,e ⟨i,by omega⟩]
      exact (u m).2.1 (Fin.rev_lt_rev.mpr (Fin.mk_lt_mk.mpr (by omega)))
    obtain ⟨y,h,q⟩ := from_end modl z t r x mem dec
    refine ⟨y,h,?_⟩
    intro i
    obtain ⟨j,c,d,f⟩ := q i.rev.val i.rev.isLt
    have high := (in_band modl z t (mem _ i.rev.isLt).1 c).2.1
    rw [e i.rev,Fin.rev_rev] at c d f high
    exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast high : (D m i:ℝ) ≤ U m)
      (by positivity)).trans b,j,c.1,d,f⟩
  let good := fun (m : ℕ) (y : ℕ → ℝ) => Roots (I m) (model r ε m (A m)) r y ∧
    ∀ i : Fin r, (D m i:ℝ)/N m ≤ log (N m) ∧
      ∃ j < D m i, D m i ≤ j+(r+1) ∧ w m (D m i) < y i.rev.val ∧ y i.rev.val < w m j
  have pick (m : ℕ) : ∃ y, (∃ z, good m z) → good m y := by
    by_cases h : ∃ z, good m z
    · obtain ⟨y,v⟩ := h
      exact ⟨y,fun _ => v⟩
    · exact ⟨fun _ => 0,fun v => (h v).elim⟩
  choose y hy using pick
  have ev : ∀ᶠ m in atTop, good m (y m) := ok.mono fun m q => hy m (select m q)
  obtain ⟨φ,x,_,inc,m,d,l,_⟩ := BoundaryLimit.coordinates (k := fun n => (K n:ℝ)) (A := A)
    (u := y) D growth hc hp bd sm (fun n => (bounds hr (v n)).1)
    (fun n => by exact_mod_cast (v n).2.2.1) (fun n => (bounds hr (v n)).2)
    (ev.mono fun _ h => h.1)
    (ev.mono fun n h => ⟨by exact_mod_cast (v n).2.2.2.1,(u n).2.1,h.2⟩)
  exact ⟨φ,x,inc,m,d,l⟩
end
end Coupon.Sequential
namespace Coupon.BandLimit
open Filter Real RolleZeros Sequential Families WindowGrid ScaleLimits RoundCounts
open scoped Topology Classical
noncomputable section
variable {P : Law} {r : ℕ} {x : Fin r → ℝ} {g h : ℕ → List ℕ}
theorem monotone (r n : ℕ) : Monotone (start r n) := by
  intro a b le
  exact Nat.ceil_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add_left le _) (by positivity)) (by norm_num))
theorem approx {I : Domains} {ε : Frame} (small : ∀ i ≤ r, Small I r (ε i))
    (q : ℕ) :
    ∀ᶠ m in atTop, ∀ y ∈ I m, ∀ i ≤ r, |ε i m y| ≤ 1 / ((q:ℝ)+1) := by
  have e : ∀ᶠ m in atTop, ∀ i ∈ Finset.range (r+1), ∀ y ∈ I m,
      |ε i m y| ≤ 1 / ((q:ℝ)+1) := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have l : Limit I 0 (ε i) := (small i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).1 0
      (Nat.zero_le _)
    have z := l.abs.eventually (gt_mem_nhds
      (show |(0:ℝ)| < 1 / ((q:ℝ)+1) by rw [abs_zero];positivity))
    exact (along_iff I (fun t => |ε i t.1 t.2| ≤ 1 / ((q:ℝ)+1))).mp (z.mono fun _ h => h.le)
  exact e.mono fun m h y hy i hi => h i (Finset.mem_range.mpr (by omega)) y hy
theorem regular (band : Band P r)
    (fit : ∀ᶠ n in atTop, Even n → fits r n x (g n) (h n)) (q : ℕ) :
    ∀ᶠ n in atTop, ∃ E, row P x g h q n E := by
  by_contra bad
  have pick (m : ℕ) : ∃ n ≥ m, 8 ≤ n ∧ Even n ∧ fits r n x (g n) (h n) ∧
      ¬∃ E, row P x g h q n E := by
    by_contra no
    apply bad
    filter_upwards [fit,eventually_ge_atTop 8,eventually_ge_atTop m] with n u v w
    by_cases even : Even n
    · exact by_contra fun e => no ⟨n,w,v,even,u even,e⟩
    · refine ⟨fun _ _ => 0,?_⟩
      intro t _ _
      exact ⟨fun _ _ => by rw [abs_zero];positivity,fun e => (even e).elim⟩
  choose N grow d using pick
  have gn : Tendsto N atTop atTop :=
    tendsto_atTop.2 fun m => (eventually_ge_atTop m).mono fun n l => l.trans (grow n)
  have v (m : ℕ) : First (N m) 4 (g (N m)) (h (N m)) := by
    obtain ⟨e,_,⟨a,b,f,u,_⟩,_⟩ := d m
    unfold Late.delta at f
    exact ⟨a,b,le_rfl,e,u,by omega⟩
  obtain ⟨I,ε,U,_,_,_,_,sm,hi,ev⟩ := band (-(q:ℝ)) N (fun _ => 4) (g ∘ N) (h ∘ N) gn v
  obtain ⟨m,⟨_,_,grid⟩,high,est⟩ := (ev.and ((hi q).and (approx sm q))).exists
  apply (d m).2.2.2
  refine ⟨fun i => ε i m,?_⟩
  intro t l u
  obtain ⟨hj,b,a,hb⟩ := grid (start r (N m) t)
    ⟨monotone _ _ l, (monotone _ _ u).trans high⟩
  norm_num only [Nat.cast_ofNat] at hj hb
  refine ⟨est _ hj,fun _ => ⟨b,a,?_⟩⟩
  refine Eq.trans ?_ hb
  unfold model
  apply Finset.sum_congr rfl
  intro i hi
  rw [Sequential.coeff,Function.comp_apply,Function.comp_apply,
    (d m).2.2.1.2.2.2.2 i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rfl
theorem fixed (band : Band P r) : Families.basis P r := by
  intro x g h fit
  choose u hu using fun q => eventually_atTop.1 (regular band fit q)
  obtain ⟨f,lim,ok⟩ := Diagonal.choose_level u
  have pick (n : ℕ) : ∃ E, u (f n) ≤ n → row P x g h (f n) n E := by
    by_cases e : u (f n) ≤ n
    · obtain ⟨E,v⟩ := hu (f n) n e
      exact ⟨E,fun _ => v⟩
    · exact ⟨fun _ _ => 0,fun z => (e z).elim⟩
  choose E v using pick
  have step (t : ℝ) : ∀ᶠ n in atTop,
      (∀ i ≤ r, |E n i (coord r n 4 (start r n t))| ≤ 1 / ((f n:ℝ)+1)) ∧
      (Even n → ∃ a : ℝ, 0 < a ∧
        model r (fun i n => E n i) n (normalized (FactorProduct.product x).coeff n r)
          (coord r n 4 (start r n t)) = a*diff P (g n) (h n) (start r n t)) := by
    have l : Tendsto (fun n => (f n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp lim
    filter_upwards [ok,l.eventually (eventually_ge_atTop |t|)] with n a b
    exact v n a t (abs_le.mp b).1 (abs_le.mp b).2
  refine ⟨fun i n => E n i,?_,fun t => (step t).mono fun _ h => h.2⟩
  intro t i hi
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero,Real.norm_eq_abs]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    ((step t).mono fun _ h => h.1 i hi) (tendsto_one_div_add_atTop_nhds_zero_nat.comp lim)
theorem conclusions (hr : 0 < r) (o : Oriented P) (band : Band P r) :
    Families.count P r ∧
    (∀ᶠ n in atTop, Even n → IsGreatest (Latest.locations P hr n) (Latest.latest P hr n)) ∧
    (∃ e : ℕ → ℝ, Tendsto e Latest.evens (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, Even n →
      (Latest.latest P hr n : ℝ) = (n:ℝ)/(2*r) * (log n-log (4+2*(r:ℝ))+e n)) ∧
    (∀ (N : ℕ → ℕ), Tendsto N atTop atTop → ∀ (x : Fin r → ℝ) (y : ℕ → Fin r → ℝ),
      (∀ i, Tendsto (fun n => y n i) atTop (𝓝 (x i))) →
      (∀ᶠ n in atTop, attainable P r (N n) (y n)) →
      Monotone x ∧ (∑ i, x i) ≤ -log (4+2*(r:ℝ))) ∧
    ∀ x : Fin r → ℝ, Monotone x → (∑ i, x i) ≤ -log (4+2*(r:ℝ)) →
      ∃ y : ℕ → Fin r → ℝ, (∀ᶠ n in atTop, Even n → attainable P r n (y n)) ∧
        ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (x i)) := by
  have c := Sequential.uniform hr band o
  have b := fixed band
  have t := tightness hr band o
  exact ⟨c,Latest.maximum hr t c b,Latest.formula hr t c b,Latest.necessary hr t,
    Families.boundary hr c b⟩
end
end Coupon.BandLimit
namespace Coupon.GraphBand
open Real Filter Sequential Families RolleZeros ProbabilityBridge Unions WindowGrid ScaleLimits
open scoped Topology Classical
noncomputable section
theorem valid {g : List ℕ} {n : ℕ} (v : Late.valid n g) : admissible g :=
  fun i hi => ⟨(v.2 i hi).2,(v.2 i hi).1⟩
theorem first {g h : List ℕ} {n k : ℕ} (a : Late.valid n g) (b : Late.valid n h)
    (low : ∀ j < k, g.count j = h.count j) (lt : h.count k < g.count k) :
    First n k g h := by
  obtain ⟨pa,pb⟩ := TailFinish.cancel g h
  have ea := pa.sum_eq
  have eb := pb.sum_eq
  rw [List.sum_append] at ea eb
  have e : (h.diff g).sum = (g.diff h).sum := by linarith [a.1,b.1]
  have hl := TailFinish.lower g h k (valid a) low
  have hr := TailFinish.lower h g k (valid b) fun i l => (low i l).symm
  have hk := (a.2 k (List.count_pos_iff.mp (by omega))).1
  have cl : 0 < (g.diff h).count k := by rw [List.count_diff];omega
  have cr : (h.diff g).count k = 0 := by rw [List.count_diff];omega
  have sk := TailFinish.size _ _ k e (by omega) hl hr cl cr
  exact ⟨a,b,hk,by have := a.1; omega,low,lt⟩
theorem orient : Oriented probability := by
  intro n g h u v
  by_cases e : ∀ i, g.count i = h.count i
  · exact .inl fun d => sub_eq_zero.mpr (TailFinish.equal (valid u) (valid v) e d)
  push Not at e
  let k := Nat.find e
  have ne : g.count k ≠ h.count k := Nat.find_spec e
  have l : ∀ i < k, g.count i = h.count i := fun i hi => not_not.mp (Nat.find_min e hi)
  rcases lt_or_gt_of_ne ne with lt|lt
  · refine .inr ⟨h,g,k,first v u (fun i hi => (l i hi).symm) lt,?_⟩
    have eq : diff probability h g = fun d => -diff probability g h d := by
      funext d
      simp [diff]
    intro d
    rw [eq,LastDraw.negated]
  · exact .inr ⟨g,h,k,first u v l lt,fun _ => Iff.rfl⟩
theorem overlap : ∀ᶠ n : ℕ in atTop, TailWindow.start n 20 ≤ last n ∧
    (last n:ℝ)/n ≤ log n := by
  have ln : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ln.eventually (eventually_ge_atTop 22),eventually_gt_atTop 0] with n h p
  have np : (1:ℝ) ≤ n := by exact_mod_cast p
  have q : 0 ≤ log n := by linarith
  rw [last,TailWindow.start,Nat.ceil_le,div_le_iff₀ (by positivity : (0:ℝ) < n)]
  constructor
  · nlinarith [Nat.lt_floor_add_one ((n:ℝ)*log n),
      mul_nonneg (show (0:ℝ) ≤ n by positivity) (show 0 ≤ log n-22 by linarith)]
  · rw [mul_comm (log n)]
    exact Nat.floor_le (by positivity)
theorem transfer {r : ℕ} (hr : 0 < r) (input : Interpolation r) : Band probability r := by
  intro a N K g h growth v
  obtain ⟨I,ε,B,u,p,b,s,t⟩ := input a N K g h growth v
  refine ⟨I,ε,last ∘ N,B,u,p,b,s,?_,?_⟩
  · intro x
    filter_upwards [growth.eventually (Endpoint.below hr x),
      growth.eventually (eventually_gt_atTop 0)] with m l pos
    apply Nat.le_floor
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : (0:ℝ) < N m)).mp l
  · filter_upwards [growth.eventually overlap,growth.eventually TailFinish.finish,t] with m le win e
    obtain ⟨ag,ah,_,_,l,k⟩ := v m
    refine ⟨le.2,?_,e⟩
    intro d hd
    exact sub_pos.mpr (win _ _ _ _ (valid ag) (valid ah) ag.1 ah.1 l k (le.1.trans hd))
theorem final_positions {r : ℕ} (hr : 0 < r) (input : Interpolation r) :
    Families.count probability r ∧
    (∀ᶠ n in atTop, Even n → IsGreatest (Latest.locations probability hr n) (Latest.latest probability hr n)) ∧
    (∃ e : ℕ → ℝ, Tendsto e Latest.evens (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, Even n →
      (Latest.latest probability hr n : ℝ) = (n:ℝ)/(2*r) * (log n-log (4+2*(r:ℝ))+e n)) ∧
    (∀ (N : ℕ → ℕ), Tendsto N atTop atTop → ∀ (x : Fin r → ℝ) (y : ℕ → Fin r → ℝ),
      (∀ i, Tendsto (fun n => y n i) atTop (𝓝 (x i))) →
      (∀ᶠ n in atTop, attainable probability r (N n) (y n)) →
      Monotone x ∧ (∑ i, x i) ≤ -log (4+2*(r:ℝ))) ∧
    ∀ x : Fin r → ℝ, Monotone x → (∑ i, x i) ≤ -log (4+2*(r:ℝ)) →
      ∃ y : ℕ → Fin r → ℝ, (∀ᶠ n in atTop, Even n → attainable probability r n (y n)) ∧
        ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (x i)) :=
  BandLimit.conclusions hr orient (transfer hr input)
theorem square_positions (input : Interpolation 2) :
    ∃ (g h : ℕ → List ℕ) (d : ℕ → Fin 2 → ℕ),
      (∀ᶠ m in atTop, Late.valid (TwoRoots.size m) (g m) ∧ Late.valid (TwoRoots.size m) (h m) ∧
        Late.delta (g m) (h m) 4 = 1 ∧ Late.delta (g m) (h m) 6 = -5*(m:ℤ) ∧
        Late.delta (g m) (h m) 8 = 4*(m:ℤ)^2 ∧ LastDraw.Last (diff probability (g m) (h m)) (d m)) ∧
      (∀ i, Tendsto (fun m => center 2 (TwoRoots.size m) (d m i)) atTop (𝓝 (TwoRoots.x i))) ∧
      ∀ i, Tendsto (fun m => (d m i:ℝ)/((TwoRoots.size m:ℝ)*log (TwoRoots.size m)/4)) atTop (𝓝 1) :=
  PairLimit.pair probability (Sequential.uniform (by decide) (transfer (by decide) input) orient)
    (BandLimit.fixed (transfer (by decide) input))
end
end Coupon.GraphBand
namespace Coupon.AfterCrossing
open Filter Real Set WindowGrid DrawGrid RolleZeros LastDraw Families Sequential ProbabilityBridge
open scoped Topology Classical
noncomputable section
variable {s : ℕ → ℝ} {a b d L U : ℕ} {J : Set ℝ} {f : ℝ → ℝ} {w : ℕ → ℝ}
theorem late_root (m : Models s J f w L U) (tail : ∀ i, U ≤ i → 0 < s i)
    (l : L ≤ d) (neg : s d ≤ 0) : ∃ y ∈ J, f y = 0 ∧ y ≤ w d := by
  have u : d < U := lt_of_not_ge fun k => (tail d k).not_ge neg
  have md : d ∈ Icc L U := ⟨l,u.le⟩
  have mu : U ∈ Icc L U := ⟨l.trans u.le,le_rfl⟩
  obtain ⟨hd,t,pt,ed⟩ := m.2.2.2 d md
  obtain ⟨hu,v,pv,eu⟩ := m.2.2.2 U mu
  have sub := m.1.out hu hd
  have hi : 0 ≤ f (w U) := by rw [eu];exact (mul_pos pv (tail U le_rfl)).le
  have lo : f (w d) ≤ 0 := by rw [ed];exact mul_nonpos_of_nonneg_of_nonpos pt.le neg
  obtain ⟨y,hy,ey⟩ := intermediate_value_Icc' (m.2.2.1 md mu u).le
    (m.2.1.mono sub) (show (0:ℝ) ∈ Icc (f (w d)) (f (w U)) from ⟨lo,hi⟩)
  exact ⟨y,sub hy,ey,hy.2⟩
theorem strict (m : Models s J f w L U) (bound : AtMost J f 1)
    (tail : ∀ i, U ≤ i → 0 < s i) (low : L+2 ≤ b) (h : Reversal s b) :
    ∀ d, b ≤ d → 0 < s d := by
  obtain ⟨a,c⟩ := h
  obtain ⟨ha,hb,_⟩ := in_band m bound tail low c
  obtain ⟨y,hy,ey,lt,_⟩ := root m ha hb c
  intro d bd
  by_contra! bad
  obtain ⟨x,hx,ex,xl⟩ := late_root m tail (by omega) bad
  have du : d < U := lt_of_not_ge fun k => (tail d k).not_ge bad
  have le := m.2.2.1.antitoneOn (show b ∈ Icc L U from ⟨by omega,hb⟩)
    (show d ∈ Icc L U from ⟨by omega,du.le⟩) bd
  apply bound (fun i => if i = 0 then x else y)
  constructor
  · intro i _
    simp only
    split
    · exact ⟨hx,ex⟩
    · exact ⟨hy,ey⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact (xl.trans le).trans_lt lt
theorem uniform {P : Law} (band : Band P 1) (z : ℝ) :
    ∀ᶠ n in atTop, ∀ (g h : List ℕ) (k b : ℕ), First n k g h →
      z ≤ center 1 n b → Reversal (diff P g h) b → ∀ d, b ≤ d → 0 < diff P g h d := by
  by_contra bad
  have pick (i : ℕ) : ∃ n ≥ i, ∃ g h k b, First n k g h ∧
      z ≤ center 1 n b ∧ Reversal (diff P g h) b ∧ ∃ d ≥ b, diff P g h d ≤ 0 := by
    by_contra! u
    exact bad ((eventually_ge_atTop i).mono fun n hn => u n hn)
  choose N grow G H K B h using pick
  have tend : Tendsto N atTop atTop :=
    tendsto_atTop.2 fun m => (eventually_ge_atTop m).mono fun n l => l.trans (grow n)
  obtain ⟨_,_,_,_,_,_,_,_,e⟩ := prepare (by decide) band z N K G H tend (fun m => (h m).1)
  obtain ⟨m,p,l,_,t,w,v⟩ := e.exists
  obtain ⟨_,c,r,d,u,q⟩ := h m
  have low := l.trans ((cutoff p _ _ _).mpr c)
  exact (strict w v t low r d u).not_ge q
theorem direction (input : GraphBand.Interpolation 1) (z : ℝ) :
    ∀ᶠ n in atTop, ∀ (g h : List ℕ) (k b : ℕ), Late.valid n g → Late.valid n h →
      (∀ j < k, g.count j = h.count j) → h.count k < g.count k →
      z ≤ center 1 n b → Reversal (diff probability g h) b →
      ∀ d, b ≤ d → probability h d < probability g d := by
  filter_upwards [uniform (GraphBand.transfer (by decide) input) z] with n u
  intro g h k b vg vh l p hb r d t
  exact sub_pos.mp (u g h k b (GraphBand.first vg vh l p) hb r d t)
end
end Coupon.AfterCrossing
namespace Coupon.SpecialRanks
open Filter Real Families ProbabilityBridge Latest
open scoped Topology Classical
noncomputable section
theorem one (input : GraphBand.Interpolation 1) :
    (∀ᶠ n in atTop, Even n → IsGreatest (locations probability (show 0 < 1 by decide) n)
      (latest probability (show 0 < 1 by decide) n)) ∧
    (∃ e : ℕ → ℝ, Tendsto e evens (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, Even n →
      (latest probability (show 0 < 1 by decide) n : ℝ) =
        (n:ℝ)/2 * (log n - log 6 + e n)) := by
  obtain ⟨_,a,⟨e,t,q⟩,_⟩ := GraphBand.final_positions (by decide) input
  refine ⟨a,e,t,?_⟩
  filter_upwards [q] with n h
  intro ev
  convert h ev using 1
  norm_num
theorem two (input : GraphBand.Interpolation 2) :
    (∀ᶠ n in atTop, Even n → IsGreatest (locations probability (show 0 < 2 by decide) n)
      (latest probability (show 0 < 2 by decide) n)) ∧
    (∃ e : ℕ → ℝ, Tendsto e evens (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, Even n →
      (latest probability (show 0 < 2 by decide) n : ℝ) =
        (n:ℝ)/4 * (log n - log 8 + e n)) := by
  obtain ⟨_,a,⟨e,t,q⟩,_⟩ := GraphBand.final_positions (by decide) input
  refine ⟨a,e,t,?_⟩
  filter_upwards [q] with n h
  intro ev
  convert h ev using 1
  norm_num
end
end Coupon.SpecialRanks
namespace Coupon.SplitBand
open Filter Real DrawGrid WindowGrid ScaleLimits RolleZeros Families Sequential ProbabilityBridge
open scoped Topology Classical
noncomputable section
theorem derivatives (p : ℕ → Prop) (u v : Field) (j n : ℕ) :
    (eulerD^[j]) (swapRow p u v) n = swapRow p ((eulerD^[j]) u) ((eulerD^[j]) v) n := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    funext x
    by_cases e : p n <;> simp only [eulerD,ih] <;> simp [swapRow,e,eulerD]
theorem small (p : ℕ → Prop) {I J : Domains} {r : ℕ} {u v : Field}
    (h : Small I r u) (k : Small J r v) :
    Small (swapRow p I J) r (swapRow p u v) := by
  constructor
  · intro j l
    apply tendsto_def.mpr
    intro S hs
    have left := (along_iff I _).mp (tendsto_def.mp (h.1 j l) S hs)
    have right := (along_iff J _).mp (tendsto_def.mp (k.1 j l) S hs)
    apply (along_iff _ _).mpr
    filter_upwards [left,right] with n a b
    intro x hx
    rw [derivatives]
    by_cases e : p n
    · simp only [swapRow,e,ite_true] at hx ⊢
      exact a x hx
    · simp only [swapRow,e,ite_false] at hx ⊢
      exact b x hx
  · intro j l
    apply (along_iff _ _).mpr
    filter_upwards [(along_iff I _).mp (h.2 j l),(along_iff J _).mp (k.2 j l)] with n a b
    intro x hx
    rw [derivatives]
    by_cases e : p n
    · simp only [swapRow,e,ite_true] at hx ⊢
      exact a x hx
    · simp only [swapRow,e,ite_false] at hx ⊢
      exact b x hx
variable {r : ℕ} {a : ℝ} {N K : ℕ → ℕ} {g h : ℕ → List ℕ} {p : ℕ → Prop}
theorem select {P : ℕ → Prop} (b : Branch r P) (t : Tendsto N atTop atTop)
    (v : ∀ m, First (N m) (K m) (g m) (h m)) (u : ∀ m, p m → P (K m))
    (q : ∀ m, ∃ j ≥ m, p j) :
    Piece r a N K g h p := by
  choose f hf using q
  let w := fun m => if p m then m else f m
  have ge (m : ℕ) : m ≤ w m := by
    unfold w
    split
    · exact le_rfl
    · exact (hf m).1
  have ok (m : ℕ) : p (w m) := by
    unfold w
    split
    · assumption
    · exact (hf m).2
  have tend : Tendsto w atTop atTop :=
    tendsto_atTop.2 fun i => (eventually_ge_atTop i).mono fun m l => l.trans (ge m)
  obtain ⟨I,ε,B,c,pos,bnd,s,e⟩ := b a (N ∘ w) (K ∘ w) (g ∘ w) (h ∘ w) (t.comp tend)
    (fun m => v (w m)) (fun m => u (w m) (ok m))
  refine ⟨I,ε,B,c,pos,bnd,s,?_⟩
  filter_upwards [e] with m em
  intro hm
  simpa only [Function.comp_apply,w,hm,ite_true] using em trivial
theorem glue (x : Piece r a N K g h p) (y : Piece r a N K g h (fun m => ¬ p m)) :
    Piece r a N K g h (fun _ => True) := by
  obtain ⟨I,ε,U,c,pi,hb,s,e⟩ := x
  obtain ⟨J,η,V,d,pj,kb,t,z⟩ := y
  refine ⟨swapRow p I J,fun i => swapRow p (ε i) (η i),max U V,?_,?_,?_,
    fun i l => small p (s i l) (t i l),?_⟩
  · intro m
    unfold swapRow
    split
    · exact c m
    · exact d m
  · intro m v
    unfold swapRow
    split
    · exact pi m v
    · exact pj m v
  · intro m v
    unfold swapRow
    split
    · exact fun l => (hb m v l).trans (le_max_left _ _)
    · exact fun l => (kb m v l).trans (le_max_right _ _)
  · filter_upwards [e,z] with m hm hn
    intro _
    by_cases b : p m
    · simpa only [Fits,model,swapRow,b,ite_true] using hm b
    · simpa only [Fits,model,swapRow,b,ite_false] using hn b
theorem eventually_all (x : Piece r a N K g h p) (y : ∀ᶠ m in atTop, p m) :
    Piece r a N K g h (fun _ => True) := by
  obtain ⟨I,ε,B,c,l,u,s,e⟩ := x
  refine ⟨I,ε,B,c,l,u,s,?_⟩
  filter_upwards [y,e] with m hm em
  exact fun _ => em hm
theorem combine (short : Branch r (fun k => k < 4*r+4))
    (long : Branch r (fun k => 4*r+4 ≤ k)) : GraphBand.Interpolation r := by
  intro a N K g h t v
  let q := fun m => K m < 4*r+4
  have left : (∀ m, ∃ j ≥ m, q j) → Piece r a N K g h q :=
    select short t v (fun _ z => z)
  have right : (∀ m, ∃ j ≥ m, ¬ q j) → Piece r a N K g h (fun m => ¬ q m) :=
    select long t v (fun _ z => le_of_not_gt z)
  have both : Piece r a N K g h (fun _ => True) := by
    by_cases x : ∀ m, ∃ j ≥ m, q j
    · by_cases y : ∀ m, ∃ j ≥ m, ¬ q j
      · exact glue (left x) (right y)
      push Not at y
      exact eventually_all (left x) (eventually_atTop.2 y)
    push Not at x
    obtain ⟨i,e⟩ := x
    exact eventually_all (right fun m => ⟨max i m,le_max_right _ _,e _ (le_max_left _ _)⟩)
      (eventually_atTop.2 ⟨i,e⟩)
  obtain ⟨I,ε,B,c,l,u,s,e⟩ := both
  exact ⟨I,ε,B,c,l,u,s,e.mono fun _ f => f trivial⟩
end
end Coupon.SplitBand
namespace Coupon.EulerArc
open Filter Real Metric RolleZeros
open scoped Topology Classical
noncomputable section
variable {C T : ℕ → ℝ} {F : ℕ → ℂ → ℂ} {n : ℕ} {x : ℝ}
theorem arg_deriv (c t : ℝ) (p : 0 < x) :
    HasDerivAt (arg c t) (-x⁻¹/t) x := by
  exact ((hasDerivAt_log p.ne').const_sub c).div_const t
theorem analytic {f : ℂ → ℂ} {z : ℂ} (a : AnalyticAt ℂ f z) (j : ℕ) :
    AnalyticAt ℂ (iteratedDeriv j f) z := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero]
  | succ j ih => rw [iteratedDeriv_succ];exact ih.deriv
theorem step (p : 0 < x) (a : AnalyticAt ℂ (F n) (arg (C n) (T n) x)) (j : ℕ) :
    HasDerivAt (fun y => (-1/T n)^j * (iteratedDeriv j (F n) (arg (C n) (T n) y)).re)
      ((-1/T n)^(j+1) * (iteratedDeriv (j+1) (F n) (arg (C n) (T n) x)).re / x) x := by
  have h := (analytic a j).differentiableAt.hasDerivAt.real_of_complex
    (z := arg (C n) (T n) x)
  rw [iteratedDeriv_succ]
  convert (h.comp x (arg_deriv (C n) (T n) p)).const_mul ((-1/T n)^j) using 1
  · rfl
  · rw [pow_succ]
    ring
theorem identity (j : ℕ) (p : 0 < x)
    (a : AnalyticAt ℂ (F n) (arg (C n) (T n) x)) :
    (eulerD^[j]) (restrict C T F) n x =
      (-1/T n)^j * (iteratedDeriv j (F n) (arg (C n) (T n) x)).re := by
  induction j generalizing x with
  | zero => simp [restrict]
  | succ j ih =>
    have c := Complex.continuous_ofReal.continuousAt.comp
      (arg_deriv (C n) (T n) p).continuousAt
    have d := (step p a j).congr_of_eventuallyEq (f₁ := (eulerD^[j]) (restrict C T F) n)
      (by
        filter_upwards [c.eventually a.eventually_analyticAt, lt_mem_nhds p] with y e u
        exact ih u e)
    rw [Function.iterate_succ_apply',eulerD,d.deriv]
    field_simp
theorem smooth (j : ℕ) (p : 0 < x)
    (a : AnalyticAt ℂ (F n) (arg (C n) (T n) x)) :
    DifferentiableAt ℝ ((eulerD^[j]) (restrict C T F) n) x := by
  have c := Complex.continuous_ofReal.continuousAt.comp
    (arg_deriv (C n) (T n) p).continuousAt
  apply HasDerivAt.differentiableAt ((step p a j).congr_of_eventuallyEq _)
  filter_upwards [c.eventually a.eventually_analyticAt, lt_mem_nhds p] with y e u
  exact identity j u e
theorem estimate (j : ℕ) {δ M : ℝ} (d : 0 < δ) (p : 0 < x) (t : 1 ≤ T n)
    (a : DifferentiableOn ℂ (F n) (ball (arg (C n) (T n) x : ℂ) (2*δ)))
    (b : ∀ z ∈ ball (arg (C n) (T n) x : ℂ) (2*δ), ‖F n z‖ ≤ M) :
    |(eulerD^[j]) (restrict C T F) n x| ≤ (j.factorial:ℝ)*M/δ^j := by
  have inc := closedBall_subset_ball (x := (arg (C n) (T n) x : ℂ))
    (show δ < 2*δ by linarith)
  have an := a.analyticOnNhd isOpen_ball _ (mem_ball_self (by positivity))
  have u : |(-1:ℝ)/T n| ≤ 1 := by
    rw [abs_div, abs_neg, abs_one, abs_of_pos (zero_lt_one.trans_le t), div_le_iff₀
      (zero_lt_one.trans_le t), one_mul]
    exact t
  rw [identity j p an,abs_mul,abs_pow]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) u)).trans
    ((Complex.abs_re_le_norm _).trans ?_)
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j d
    (a.diffContOnCl_ball inc) (fun z hz => b z (inc (sphere_subset_closedBall hz)))
theorem small {I : Domains} (r : ℕ) (p : ∀ n, ∀ x ∈ I n, 0 < x)
    (t : ∀ n, 1 ≤ T n) (a : Control I C T F) : Small I r (restrict C T F) := by
  obtain ⟨δ,M,d,l,u⟩ := a
  constructor
  · intro j _
    have v : Tendsto (fun n => (j.factorial:ℝ)*M n/δ^j) atTop (𝓝 0) := by
      simpa using (l.const_mul (j.factorial:ℝ)).div_const (δ^j)
    apply Metric.tendsto_nhds.mpr
    intro ε e
    apply (along_iff I _).mpr
    filter_upwards [u,v.eventually (gt_mem_nhds e)] with n h hn
    intro x hx
    rw [Real.dist_eq,sub_zero]
    exact (estimate j d (p n x hx) (t n) (h x hx).1 (h x hx).2).trans_lt hn
  · intro j _
    apply (along_iff I _).mpr
    filter_upwards [u] with n h
    intro x hx
    exact smooth j (p n x hx) ((h x hx).1.analyticOnNhd isOpen_ball _ (mem_ball_self (by positivity)))
end
end Coupon.EulerArc
namespace Coupon.ArcBranch
open Filter Real Set EulerArc WindowGrid ScaleLimits RolleZeros Families ProbabilityBridge Sequential
open scoped Topology Classical
noncomputable section
variable {c t x a u : ℝ} {n k r d : ℕ} {g h : List ℕ}
theorem positive (hx : x ∈ domain c t u a) : 0 < x := (exp_pos _).trans_le hx.1
theorem inverse (pt : 0 < t) (hx : x ∈ domain c t u a) : arg c t x ∈ band c u a := by
  have lo := (Real.le_log_iff_exp_le (positive hx)).2 hx.1
  have hi := (Real.log_le_iff_le_exp (positive hx)).2 hx.2
  constructor
  · rw [arg,le_div_iff₀ pt]
    linarith
  · rw [arg,div_le_iff₀ pt]
    linarith
theorem upper (pc : 0 ≤ c) (lo : 2 ≤ t) (hi : t ≤ 4) (hx : x ∈ domain c t u a) :
    x ≤ exp (2*|a|) := by
  apply hx.2.trans
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) pc,
    mul_nonneg (sub_nonneg.mpr hi) (abs_nonneg a),
    mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ a+|a| by linarith [neg_le_abs a])]
theorem grid (p : 0 < n) (hd : d ∈ Icc (start r n a) (GraphBand.last n)) :
    (d:ℝ)/n ∈ band (log n/r) (log n) a := by
  have l := (cutoff p _ _ _).mp hd.1
  unfold WindowGrid.center at l
  have z : 1 ≤ (n:ℝ) := by exact_mod_cast p
  have u : (d:ℝ) ≤ n*log n := (Nat.cast_le.mpr hd.2).trans
    (Nat.floor_le (mul_nonneg (by positivity) (log_nonneg z)))
  constructor
  · rw [mul_div_assoc] at l
    linarith
  · rw [div_le_iff₀ (by positivity : (0:ℝ) < n),mul_comm]
    exact u
theorem parameter (v : First n k g h) :
    2 ≤ 2*tau n k ∧ 2*tau n k ≤ 4 := by
  have u := v.2.2.2.1
  have y := v.2.2.1
  obtain ⟨l,b⟩ := ratio (by omega : 0 < n) (show (0:ℝ) ≤ k by positivity) (by exact_mod_cast u)
  constructor <;> linarith
theorem point (v : First n k g h) (hd : d ∈ Icc (start r n a) (GraphBand.last n)) :
    coord r n k d ∈ domain (log n/r) (2*tau n k) (log n) a ∧
    arg (log n/r) (2*tau n k) (coord r n k d) = (d:ℝ)/n := by
  obtain ⟨l,b⟩ := parameter v
  have t : 0 < 2*tau n k := by linarith
  have z := v.2.2.1
  have w := v.2.2.2.1
  obtain ⟨u,y⟩ := grid (by omega : 0 < n) hd
  unfold coord
  constructor
  · exact ⟨Real.exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left y t.le) _),
      Real.exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left u t.le) _)⟩
  · rw [arg,Real.log_exp,sub_sub_cancel, mul_div_cancel_left₀ _ t.ne']
theorem scale (i : ℕ) (r n k d : ℕ) (g h : List ℕ) :
    Sequential.coeff r n k g h i * (coord r n k d)^i =
      (Late.delta g h (k+2*i):ℝ) * exp (-(i:ℝ)*(2*tau n k)*((d:ℝ)/n)) := by
  rw [Sequential.coeff,RoundCounts.scale,coord,← Real.exp_natCast_mul,div_mul_eq_mul_div,
    mul_div_assoc,← Real.exp_sub]
  congr 2
  ring
theorem model_value {m : ℕ} {N K : ℕ → ℕ} (F : Errors)
    (v : First (N m) (K m) g h) (hd : d ∈ Icc (start r (N m) a) (GraphBand.last (N m))) :
    model r (error N K r F) m (Sequential.coeff r (N m) (K m) g h)
        (coord r (N m) (K m) d) =
      value F m r (N m) (K m) g h ((d:ℝ)/N m) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [scale,error,EulerArc.restrict,(point v hd).2]
theorem branch {P : ℕ → Prop} (input : Data r P) : SplitBand.Branch r P := by
  intro a N K G H grow v cond
  obtain ⟨F,z,fit⟩ := input a N K G H grow v cond
  let I := fun m => domain (log (N m)/r) (2*tau (N m) (K m)) (log (N m)) a
  have pos : ∀ m, ∀ y ∈ I m, 0 < y := fun _ _ h => positive h
  refine ⟨I,error N K r F, exp (2*|a|),fun m => ordConnected_Icc,pos,?_,?_,?_⟩
  · intro m x hx
    have b := (v m).2.2.1
    have t := (v m).2.2.2.1
    have p : 1 ≤ (N m:ℝ) := by exact_mod_cast (show 1 ≤ N m by omega)
    exact upper (div_nonneg (log_nonneg p) (by positivity))
      (parameter (v m)).1 (parameter (v m)).2 hx
  · intro i hi
    refine EulerArc.small r pos (fun m => le_trans (by norm_num : (1:ℝ) ≤ 2)
      (parameter (v m)).1) ?_
    obtain ⟨δ,M,hd,l,u⟩ := z i hi
    refine ⟨δ,M,hd,l,?_⟩
    filter_upwards [u] with m hm
    intro x hx
    exact hm _ (inverse (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (parameter (v m)).1) hx)
  · filter_upwards [fit] with m hm
    intro _ d hd
    refine ⟨(point (v m) hd).1,?_⟩
    rw [model_value F (v m) hd]
    exact hm d hd
theorem interpolation (short : Data r (fun k => k < 4*r+4))
    (long : Data r (fun k => 4*r+4 ≤ k)) : GraphBand.Interpolation r :=
  SplitBand.combine (branch short) (branch long)
end
end Coupon.ArcBranch
namespace Coupon.MovingAssemble
open Set Metric Real Filter MovingFit LateOmit TailTrace TailKernel Unions
open scoped Topology
noncomputable section
variable {g l q : List ℕ} {a η D y : ℝ} {n r k i : ℕ} {E : ℕ → ℕ → ℝ}
    {f : ℕ → ℂ → ℂ}
theorem hol (fit : ∀ i < length l k, Fit a η D E r n k l.sum i g (f i))
    (hy : y ∈ interval a r n) (q : List ℕ) (i : ℕ) :
    DifferentiableOn ℂ (adjust n r k l q f i) (ball (y:ℂ) η) := by
  have w : DifferentiableOn ℂ (weight n k) (ball (y:ℂ) η) := by unfold weight;fun_prop
  have h (j : ℕ) (hj : j < length l k) := ((fit j hj).1 y hy).1
  unfold adjust LateOmit.shift
  apply DifferentiableOn.add
  · unfold part
    by_cases hi : i < length l k
    · simp only [ite_eq_left hi]
      exact ((h i hi).div (w.pow _) (fun _ _ => pow_ne_zero _ (Complex.exp_ne_zero _))).sub
        (differentiableOn_const _)
    · simp only [ite_eq_right hi];exact differentiableOn_const _
  by_cases e : i=0
  · simp only [ite_eq_left e,restSum]
    apply DifferentiableOn.div_const
    apply DifferentiableOn.sub
    · exact DifferentiableOn.fun_sum fun j hj => (h j (Finset.mem_Ico.mp hj).2).const_mul _
    · apply DifferentiableOn.fun_sum
      intro j _
      unfold omittedTerm
      by_cases hj : j < length l k
      · simp only [ite_eq_left hj];exact differentiableOn_const _
      · simp only [ite_eq_right hj];exact (w.pow _).const_mul _
  · simp only [ite_eq_right e];exact differentiableOn_const _
theorem grid (fit : ∀ i < length l k, Fit a η D E r n k l.sum i g (f i))
    (q : List ℕ) (d : ℕ) (hd : (d:ℝ)/n ∈ interval a r n) :
    0 < K g k (l.sum-2*k) d ∧
      (KernelSum.combine l q (length l k) k f ((d:ℂ)/n)).re =
        TailDifference.sum g l q k d / K g k (l.sum-2*k) d := by
  refine ⟨((fit 0 (by unfold length;omega)).2 d hd).1,?_⟩
  rw [KernelSum.combine,Complex.re_sum,TailDifference.sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,
    ((fit j (Finset.mem_range.mp hj)).2 d hd).2,TailSign.sequence,TailKernel.coefficient,
    mul_div_assoc]
theorem limit (a D : ℝ) (hr : 0 < r) (he : ∀ i, Tendsto (E i) atTop (𝓝 0)) (i : ℕ) :
    Tendsto (fun n => |E i n| + |LateOmit.error r (11-a/2) D n|) atTop (𝓝 0) := by
  simpa using (he i).abs.add (LateOmit.tendsto hr (11-a/2) D).abs
theorem small (a : ℝ) (hr : 0 < r) (hd : 0 ≤ D) (le : η ≤ 1/2) (E : ℕ → ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {l q g : List ℕ} {k : ℕ} {f : ℕ → ℂ → ℂ},
      4*r+4 ≤ k → (∀ j ∈ l, k ≤ j) → (∀ j ∈ q, k ≤ j) →
      q.sum=l.sum → 2*k ≤ l.sum → l.sum ≤ n → q.count k < l.count k →
      (∀ i < length l k, Fit a η D E r n k l.sum i g (f i)) →
      ∀ y ∈ interval a r n, ∀ z ∈ ball (y:ℂ) η, ∀ i,
        ‖adjust n r k l q f i z‖ ≤ |E i n| + |LateOmit.error r (11-a/2) D n| := by
  filter_upwards [uniform_rest hr (11-a/2) D hd, (grows a hr).eventually (eventually_ge_atTop 12),
    eventually_gt_atTop 0] with n h ht hn
  intro l q g k f hk hl hq eq hs sn hp fit y hy z hz i
  obtain ⟨p,t⟩ := estimates (lower hn (by omega : 2*k ≤ n) ht le hy hz).2
  have b (j : ℕ) (hj : j < length l k) := ((fit j hj).1 y hy).2.2 z hz
  by_cases e : i=0
  · subst i
    have v := h l q k _ (fun j => f j z) _ hk hl hq eq hs sn p t
      (fun j hj => (b j (Finset.mem_Ico.mp hj).2).2.1)
    exact (shift_zero hp ((b 0 (by unfold length;omega)).1 rfl)).trans
      (v.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))))
  rw [adjust,LateOmit.shift,ite_eq_right e,add_zero,part]
  split
  next hi => exact (b i hi).2.2.trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  next => rw [norm_zero];positivity
theorem value (A B : List ℕ) (n : ℕ) (hk : 4*r+4 ≤ k)
    (hl : ∀ j ∈ A.diff B, k ≤ j) (hq : ∀ j ∈ B.diff A, k ≤ j)
    (hp : B.count k < A.count k) (f : ℕ → ℂ → ℂ) (y : ℝ) :
    (∑ i ∈ Finset.range (r+1), (Late.delta A B (k+2*i):ℝ) *
      exp (-(i:ℝ)*(2*FarSaddle.speed n k)*y) *
      (1+(adjust n r k (A.diff B) (B.diff A) f i y).re)) =
      (KernelSum.combine (A.diff B) (B.diff A) (length (A.diff B) k) k f y).re := by
  have p : LateOmit.count (A.diff B) (B.diff A) k 0 ≠ 0 := by
    rw [LateOmit.cancel,LateOmit.count]
    exact_mod_cast (show Late.delta A B (k+2*0) ≠ 0 by simp only [Late.delta,mul_zero,add_zero];omega)
  rw [KernelSum.combine,← LateOmit.assemble (F:=fun i => f i y) hk hl hq
    (show weight n k y ≠ 0 from Complex.exp_ne_zero _) p,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [LateOmit.cancel]
  have e : weight n k y ^ (2*j) = (exp (-(j:ℝ)*(2*FarSaddle.speed n k)*y):ℂ) := by
    rw [weight,← Complex.exp_natCast_mul,Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [e,LateOmit.count,← Complex.ofReal_intCast,← Complex.ofReal_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re,Complex.one_re]
  rfl
end
end Coupon.MovingAssemble
namespace Coupon.MovingData
open Real Set Filter Metric Sequential MovingFit MovingAssemble LateOmit
open Unions ProbabilityBridge TailKernel
open scoped Topology
noncomputable section
variable {r n k : ℕ} {a : ℝ}
theorem rows (hr : 0 < r) (a : ℝ) :
    ∃ (η : ℝ) (M : ℕ → ℕ → ℝ), 0 < η ∧ (∀ i, Tendsto (M i) atTop (𝓝 0)) ∧
    ∀ᶠ n : ℕ in atTop, ∀ (A B : List ℕ) (k : ℕ), First n k A B → 4*r+4 ≤ k →
    ∃ F : ℕ → ℂ → ℂ, (∀ i, ∀ y ∈ interval a r n, DifferentiableOn ℂ (F i) (ball (y:ℂ) η) ∧
      ∀ z ∈ ball (y:ℂ) η, ‖F i z‖ ≤ M i n) ∧
    ∀ d : ℕ, (d:ℝ)/n ∈ interval a r n →
      ∃ t : ℝ, 0 < t ∧
      (∑ i ∈ Finset.range (r+1), (Late.delta A B (k+2*i):ℝ) *
        exp (-(i:ℝ)*(2*FarSaddle.speed n k)*((d:ℝ)/n)) *
        (1+(F i (((d:ℝ)/n:ℝ):ℂ)).re)) = t * (probability A d - probability B d) := by
  obtain ⟨η,D,E,ep,le,hd,he,h⟩ := MovingFit.family a hr
  refine ⟨η,_,ep,MovingAssemble.limit a D hr he,?_⟩
  filter_upwards [h,MovingAssemble.small a hr hd le E] with n hn hm
  intro A B k v large
  obtain ⟨⟨ea,ca⟩,⟨eb,cb⟩,p,t,hc,hp⟩ := v
  have ha : admissible A := fun i hi => (ca i hi).symm
  have hb : admissible B := fun i hi => (cb i hi).symm
  have hk : 0 < k := by omega
  have hne := hp.ne'
  let g := ContrastLists.common A B
  let l := A.diff B
  let q := B.diff A
  obtain ⟨pa,pb⟩ := ContrastLists.split A B
  have hg : SaddleFamily.even g := CompactPatch.cycles (fun i hi => ha i (List.diff_subset _ _ hi))
  have hl := TailFinish.lower A B k ha hc
  have hq := TailFinish.lower B A k hb (fun i hi => (hc i hi).symm)
  have e₁ : n = l.sum + g.sum := by
    rw [← ea,pa.sum_eq,List.sum_append,add_comm]
  have e₂ : q.sum = l.sum := by
    have x : n = q.sum+g.sum := by rw [← eb,pb.sum_eq,List.sum_append,add_comm]
    omega
  have hs := LongSignal.enough A B k hk hne hl hq e₂
  have ek := LongSignal.even_index A B k ha hb hne
  have al := ContrastLists.length_bound l k hl
  have get (i : ℕ) (hi : i < length l k) : ∃ f, Fit a η D E r n k l.sum i g f := by
    apply hn.2 g l.sum k i hg al.2 _ e₁
    change 2*k ≤ l.sum at hs
    unfold length at hi
    omega
  choose! f fit using get
  have pl : q.count k < l.count k := by unfold l q;rw [List.count_diff,List.count_diff];omega
  have lo : ∀ j ∈ l, k ≤ j := fun j hj => (hl j hj).1
  have qo : ∀ j ∈ q, k ≤ j := fun j hj => (hq j hj).1
  have b := hm large lo qo e₂ hs (by omega) pl fit
  refine ⟨adjust n r k l q f,fun i y hy => ⟨MovingAssemble.hol fit hy q i,
    fun z hz => b y hy z hz i⟩,?_⟩
  intro d hd
  obtain ⟨pos,real⟩ := MovingAssemble.grid fit q d hd
  obtain ⟨w,pw,we⟩ := KernelSum.scale A B ea eb (by omega) d pos
  rw [TailDifference.actual A B g l q k d e₂ ha hb pa pb hk ek hs hl hq] at we
  refine ⟨w,pw,?_⟩
  rw [MovingAssemble.value A B n large lo qo hp f,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_natCast]
  exact real.trans we
theorem long (hr : 0 < r) : ArcBranch.Data r (fun k => 4*r+4 ≤ k) := by
  intro a N K G H grow v cond
  obtain ⟨η,M,ep,lim,fit⟩ := rows hr a
  obtain ⟨b,h⟩ := eventually_atTop.1 (grow.eventually fit)
  choose! F u using fun m (hm : b ≤ m) => h m hm (G m) (H m) (K m) (v m) (cond m)
  refine ⟨fun i m => F m i,?_,?_⟩
  · intro i _
    refine ⟨η/2,M i ∘ N,by positivity,(lim i).comp grow,?_⟩
    filter_upwards [eventually_ge_atTop b] with m hm
    intro y hy
    rw [mul_div_cancel₀ η (by norm_num : (2:ℝ) ≠ 0)]
    exact (u m hm).1 i y hy
  filter_upwards [eventually_ge_atTop b] with m hm
  intro d hd
  have z := v m
  have np : 0 < N m := by have := z.2.2.1;have := z.2.2.2.1;omega
  exact (u m hm).2 d (ArcBranch.grid np hd)
end
end Coupon.MovingData
namespace Coupon.SplitData
open Real Set Filter Metric Sequential MovingFit SplitAtom SplitKernel SplitChain SplitScale
open Unions ProbabilityBridge TailKernel
open scoped Topology
noncomputable section
variable {r n k : ℕ} {a : ℝ}
theorem rows (hr : 0 < r) (a : ℝ) :
    ∃ (η : ℝ) (M : ℕ → ℕ → ℝ), 0 < η ∧ (∀ i, Tendsto (M i) atTop (𝓝 0)) ∧
    ∀ᶠ n : ℕ in atTop, ∀ (A B : List ℕ) (k : ℕ), First n k A B → k < 4*r+4 →
    ∃ F : ℕ → ℂ → ℂ, (∀ i, ∀ y ∈ interval a r n, DifferentiableOn ℂ (F i) (ball (y:ℂ) η) ∧
      ∀ z ∈ ball (y:ℂ) η, ‖F i z‖ ≤ M i n) ∧
    ∀ d : ℕ, (d:ℝ)/n ∈ interval a r n →
      ∃ t : ℝ, 0 < t ∧
      (∑ i ∈ Finset.range (r+1), (Late.delta A B (k+2*i):ℝ) *
        exp (-(i:ℝ)*(2*FarSaddle.speed n k)*((d:ℝ)/n)) *
        (1+(F i (((d:ℝ)/n:ℝ):ℂ)).re)) = t * (probability A d - probability B d) := by
  obtain ⟨η,D,E,ep,le,hd,he,h⟩ := SplitAtom.supply a hr
  choose M lim ctrl using SplitError.uniform a D hr he
  refine ⟨η,M,ep,lim,?_⟩
  filter_upwards [h,(drift_limit r).eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1)),
    eventually_gt_atTop 0] with n hn dr np
  intro A B k v short
  obtain ⟨⟨ea,ca⟩,⟨eb,cb⟩,p,t,hc,hp⟩ := v
  have ha : admissible A := fun i hi => (ca i hi).symm
  have hb : admissible B := fun i hi => (cb i hi).symm
  have hk : 0 < k := by omega
  have hne := hp.ne'
  let g := ContrastLists.common A B
  let l := A.diff B
  let q := B.diff A
  obtain ⟨pa,pb⟩ := ContrastLists.split A B
  have hg : admissible g := fun i hi => ha i (List.diff_subset _ _ hi)
  have hl := TailFinish.lower A B k ha hc
  have hq := TailFinish.lower B A k hb (fun i hi => (hc i hi).symm)
  have e₁ : n = l.sum + g.sum := by
    rw [← ea,pa.sum_eq,List.sum_append,add_comm]
  have e₂ : q.sum = l.sum := by
    have x : n = q.sum+g.sum := by rw [← eb,pb.sum_eq,List.sum_append,add_comm]
    omega
  have hs := LongSignal.enough A B k hk hne hl hq e₂
  have ek := LongSignal.even_index A B k ha hb hne
  have al := ContrastLists.length_bound l k hl
  have br := ContrastLists.length_bound q k hq
  have h₁ : l.length ≤ n := (Nat.le_mul_of_pos_left _ hk).trans (al.1.trans (by omega))
  have h₂ : q.length ≤ n := (Nat.le_mul_of_pos_left _ hk).trans (br.1.trans (by omega))
  change 2*k ≤ l.sum at hs
  have fl := chain np hn.1 le hd hn.2 ek hg
    (show admissible l from fun i hi => ha i (List.diff_subset _ _ hi))
    (fun i hi => (hl i hi).1) (by omega) e₁
  have fq := chain np hn.1 le hd hn.2 ek hg
    (show admissible q from fun i hi => hb i (List.diff_subset _ _ hi))
    (fun i hi => (hq i hi).1) (by omega) (by omega)
  obtain ⟨J,hol,grid⟩ := SplitError.normalized np hr short t hn.1 le ep hd dr hp h₁ h₂ fl fq ctrl
  refine ⟨J,hol,?_⟩
  intro d dd
  have nd := density np hn.1 dd
  have aa := nonzero ha (by omega) (d:=d) (by omega)
  have bb := nonzero hb (by omega) (d:=d) (by omega)
  obtain ⟨u,up,ud⟩ := CompactShort.sign aa bb
  rw [log_div aa.ne' bb.ne'] at ud
  obtain ⟨v,vp,vd⟩ := KernelSum.scale A B ea eb np d (by norm_num : (0:ℝ)<1)
  rw [div_one] at vd
  let x := (d:ℝ)/n
  refine ⟨exp x ^ k * (u*v),by positivity,?_⟩
  have swA : A.Perm (l++g) := pa.trans List.perm_append_comm
  have swB : B.Perm (q++g) := pb.trans List.perm_append_comm
  have z := grid d dd
  rw [← perm_score swA ha,← perm_score swB hb,e₂,sub_sub_sub_cancel_right,score,score,ud,vd] at z
  exact z.trans (by unfold x;ring)
theorem short (hr : 0 < r) : ArcBranch.Data r (fun k => k < 4*r+4) := by
  intro a N K G H grow v cond
  obtain ⟨η,M,ep,lim,fit⟩ := rows hr a
  obtain ⟨b,h⟩ := eventually_atTop.1 (grow.eventually fit)
  choose! F u using fun m (hm : b ≤ m) => h m hm (G m) (H m) (K m) (v m) (cond m)
  refine ⟨fun i m => F m i,?_,?_⟩
  · intro i _
    refine ⟨η/2,M i ∘ N,by positivity,(lim i).comp grow,?_⟩
    filter_upwards [eventually_ge_atTop b] with m hm
    intro y hy
    rw [mul_div_cancel₀ η (by norm_num : (2:ℝ) ≠ 0)]
    exact (u m hm).1 i y hy
  filter_upwards [eventually_ge_atTop b] with m hm
  intro d hd
  have z := v m
  have np : 0 < N m := by have := z.2.2.1;have := z.2.2.2.1;omega
  exact (u m hm).2 d (ArcBranch.grid np hd)
end
end Coupon.SplitData
namespace Coupon.LateTheorem
open Filter Real Set WindowGrid DrawGrid RolleZeros LastDraw Families Sequential ProbabilityBridge Latest
open scoped Topology Classical
noncomputable section
theorem interpolation {r : ℕ} (hr : 0 < r) : GraphBand.Interpolation r :=
  ArcBranch.interpolation (SplitData.short hr) (MovingData.long hr)
theorem band {r : ℕ} (hr : 0 < r) : Band probability r :=
  GraphBand.transfer hr (interpolation hr)
theorem final_positions {r : ℕ} (hr : 0 < r) :
    Families.count probability r ∧
    (∀ᶠ n in atTop, Even n → IsGreatest (Latest.locations probability hr n) (Latest.latest probability hr n)) ∧
    (∃ e : ℕ → ℝ, Tendsto e Latest.evens (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, Even n →
      (Latest.latest probability hr n : ℝ) = (n:ℝ)/(2*r) * (log n-log (4+2*(r:ℝ))+e n)) ∧
    (∀ (N : ℕ → ℕ), Tendsto N atTop atTop → ∀ (x : Fin r → ℝ) (y : ℕ → Fin r → ℝ),
      (∀ i, Tendsto (fun n => y n i) atTop (𝓝 (x i))) →
      (∀ᶠ n in atTop, attainable probability r (N n) (y n)) →
      Monotone x ∧ (∑ i, x i) ≤ -log (4+2*(r:ℝ))) ∧
    ∀ x : Fin r → ℝ, Monotone x → (∑ i, x i) ≤ -log (4+2*(r:ℝ)) →
      ∃ y : ℕ → Fin r → ℝ, (∀ᶠ n in atTop, Even n → attainable probability r n (y n)) ∧
        ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (x i)) :=
  GraphBand.final_positions hr (interpolation hr)
theorem direction (z : ℝ) :
    ∀ᶠ n in atTop, ∀ (g h : List ℕ) (k b : ℕ), Late.valid n g → Late.valid n h →
      (∀ j < k, g.count j = h.count j) → h.count k < g.count k →
      z ≤ center 1 n b → Reversal (diff probability g h) b →
      ∀ d, b ≤ d → probability h d < probability g d :=
  AfterCrossing.direction (interpolation (by decide)) z
theorem one :
    (∀ᶠ n in atTop, Even n → IsGreatest (locations probability (show 0 < 1 by decide) n)
      (latest probability (show 0 < 1 by decide) n)) ∧
    (∃ e : ℕ → ℝ, Tendsto e evens (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, Even n →
      (latest probability (show 0 < 1 by decide) n : ℝ) =
        (n:ℝ)/2 * (log n - log 6 + e n)) :=
  SpecialRanks.one (interpolation (by decide))
theorem two :
    (∀ᶠ n in atTop, Even n → IsGreatest (locations probability (show 0 < 2 by decide) n)
      (latest probability (show 0 < 2 by decide) n)) ∧
    (∃ e : ℕ → ℝ, Tendsto e evens (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, Even n →
      (latest probability (show 0 < 2 by decide) n : ℝ) =
        (n:ℝ)/4 * (log n - log 8 + e n)) :=
  SpecialRanks.two (interpolation (by decide))
theorem square_positions :
    ∃ (g h : ℕ → List ℕ) (d : ℕ → Fin 2 → ℕ),
      (∀ᶠ m in atTop, Late.valid (TwoRoots.size m) (g m) ∧ Late.valid (TwoRoots.size m) (h m) ∧
        Late.delta (g m) (h m) 4 = 1 ∧ Late.delta (g m) (h m) 6 = -5*(m:ℤ) ∧
        Late.delta (g m) (h m) 8 = 4*(m:ℤ)^2 ∧ LastDraw.Last (diff probability (g m) (h m)) (d m)) ∧
      (∀ i, Tendsto (fun m => center 2 (TwoRoots.size m) (d m i)) atTop (𝓝 (TwoRoots.x i))) ∧
      ∀ i, Tendsto (fun m => (d m i:ℝ)/((TwoRoots.size m:ℝ)*log (TwoRoots.size m)/4)) atTop (𝓝 1) :=
  GraphBand.square_positions (interpolation (by decide))
end
end Coupon.LateTheorem
