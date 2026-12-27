module
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Bits
@[expose] public section
namespace Coupon.Census
section
def parts : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | f+1, n, k =>
    if n=0 then [[]] else if k ≤ n then
      ((parts f (n-k) k).map (k :: ·)) ++ parts f n (k+2) else []
def shapes (n k : ℕ) := parts (n+1) n k
def mask : List ℕ → ℕ
  | [] => 0
  | j::l => 2^j ||| mask l
def entry (l : List ℕ) := (l.headD 0, mask l)
def accept (a b : ℕ × ℕ) : Bool := a.1 < b.1 && (a.2 &&& b.2) == 0
def perRow (v : List (ℕ × ℕ)) (a : ℕ × ℕ) := v.countP (accept a)
def rowSum (m : ℕ) (check : Bool) :=
  let v := (shapes m 4).map entry
  (v.map fun a => perRow v a * if check then (m-2*a.1)/4 else 1).sum
def common (u : ℕ) := ((List.range (u+1)).map fun t => (shapes t 4).length).sum
def small (m : ℕ) (check : Bool) := common (42-m) * rowSum m check
def Valid (n k : ℕ) (l : List ℕ) :=
  l.sum = n ∧ l.Pairwise (· ≤ ·) ∧ ∀ i ∈ l, k ≤ i ∧ i%2=0
variable {n k j f : ℕ} {l q : List ℕ}
theorem empty (p : 0 < k) : Valid 0 k l ↔ l=[] := by
  cases l with
  | nil => simp [Valid]
  | cons i l =>
    simp only [Valid, List.sum_cons, List.forall_mem_cons, List.cons_ne_nil, iff_false]
    rintro ⟨e,_,⟨b,_⟩,_⟩
    omega
theorem fork (e : k%2=0) (le : k ≤ n) :
    Valid n k l ↔ (∃ t, Valid (n-k) k t ∧ k::t=l) ∨ Valid n (k+2) l := by
  constructor
  · rintro ⟨s,h,u⟩
    by_cases a : k ∈ l
    · left
      cases l with
      | nil => simp at a
      | cons i l =>
        rw [List.pairwise_cons] at h
        have eq : i=k := le_antisymm (by
          rcases List.mem_cons.mp a with z|z
          · exact z.symm.le
          · exact h.1 _ z) (u _ List.mem_cons_self).1
        subst i
        rw [List.sum_cons] at s
        exact ⟨l,⟨by omega,h.2,fun i hi => u i (List.mem_cons_of_mem _ hi)⟩,rfl⟩
    right
    refine ⟨s,h,fun i hi => ?_⟩
    have b := u i hi
    have ne : i ≠ k := by rintro rfl; contradiction
    omega
  · rintro (⟨t,⟨s,h,u⟩,rfl⟩|⟨s,h,u⟩)
    · exact ⟨by rw [List.sum_cons];omega,List.pairwise_cons.mpr
        ⟨fun i hi => (u i hi).1,h⟩,List.forall_mem_cons.mpr ⟨⟨le_rfl,e⟩,u⟩⟩
    · exact ⟨s,h,fun i hi => ⟨by have := u i hi;omega,(u i hi).2⟩⟩
theorem enumerate (p : 0 < k) (e : k%2=0) (pf : 0 < f) (b : n+2 ≤ f+k) :
    (∀ t, t ∈ parts f n k ↔ Valid n k t) ∧ (parts f n k).Nodup := by
  induction f generalizing n k with
  | zero => omega
  | succ f ih =>
    rw [parts]
    split
    · subst n
      simp [empty p]
    split
    · rename_i le
      obtain ⟨a,d⟩ := ih (n:=n-k) p e (by omega) (by omega)
      obtain ⟨c,g⟩ := ih (n:=n) (k:=k+2) (by omega) (by omega) (by omega) (by omega)
      constructor
      · intro t
        rw [List.mem_append,List.mem_map,c,fork e le]
        simp only [a]
      refine List.nodup_append.mpr ⟨d.map (fun x y h => (List.cons.inj h).2),g,?_⟩
      intro t ht q hq eq
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
      subst q
      have z := ((c _).mp hq).2.2 k List.mem_cons_self
      omega
    refine ⟨fun t => ?_,by simp⟩
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨s,_,u⟩
    cases t with
    | nil => simp_all
    | cons i t =>
      rw [List.sum_cons] at s
      have z := u i List.mem_cons_self
      omega
theorem complete (p : 0 < k) (e : k%2=0) (n : ℕ) :
    (∀ t, t ∈ shapes n k ↔ Valid n k t) ∧ (shapes n k).Nodup :=
  enumerate p e (by omega) (by omega)
theorem bit (l : List ℕ) (j : ℕ) : (mask l).testBit j = true ↔ j ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons i l ih => rw [mask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      ih,List.mem_cons,eq_comm (a:=i)]
theorem accepted (l q : List ℕ) : accept (entry l) (entry q) = true ↔
    l.headD 0 < q.headD 0 ∧ List.Disjoint l q := by
  rw [accept,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  simp only [entry]
  apply and_congr_right
  intro _
  constructor
  · intro h j hl hq
    have a := congrArg (fun z : ℕ => z.testBit j) h
    simp [Nat.testBit_and,(bit _ _).mpr hl,(bit _ _).mpr hq] at a
  · intro d
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hl : j ∈ l
    · have a : (mask q).testBit j ≠ true := fun b => d hl ((bit _ _).mp b)
      simp [Nat.testBit_and,Bool.eq_false_iff.mpr a]
    · have a := mt (bit l j).mp hl
      simp [Nat.testBit_and,Bool.eq_false_iff.mpr a]
end
end Coupon.Census
namespace Coupon.Missing
open Census
section
def test (m mode : ℕ) (a b : ℕ × ℕ) : ℕ :=
  let k := a.1
  let rows := (k-4)/4
  if mode = 0 then rows else
    ((List.range rows).map fun r =>
      (List.range (r+2)).countP fun s =>
        let j := k+2*s
        decide (m < 2*j) && (mode == 1 || (a.2 ||| b.2).testBit j)).sum
def high (m mode : ℕ) :=
  let v := (shapes m 8).map entry
  common (54-m) * (v.map fun a => ((v.filter (accept a)).map (test m mode a)).sum).sum
def total (mode : ℕ) := ((List.range 20).map fun i => high (16+2*i) mode).sum
def low (check : Bool) := ((List.range 18).map fun i => small (8+2*i) check).sum
def eligible (l q : List ℕ) := l.headD 0 < q.headD 0 ∧ List.Disjoint l q
def partners (m k : ℕ) (l : List ℕ) :=
  (shapes m k).filter fun q => accept (entry l) (entry q)
theorem partner {m k : ℕ} (p : 0 < k) (e : k%2=0) (l q : List ℕ) :
    q ∈ partners m k l ↔ Valid m k q ∧ eligible l q := by
  rw [partners,List.mem_filter,(complete p e m).1,accepted,eligible]
theorem unique {m k : ℕ} (p : 0 < k) (e : k%2=0) (l : List ℕ) :
    (partners m k l).Nodup :=
  (complete p e m).2.filter _
theorem low_row (m : ℕ) (check : Bool) :
    rowSum m check = ((shapes m 4).map fun l =>
      (partners m 4 l).length * if check then (m-2*l.headD 0)/4 else 1).sum := by
  simp only [rowSum, List.map_map,Function.comp_def,perRow,
    List.countP_eq_length_filter,List.filter_map,List.length_map,partners,entry]
def tally (m mode : ℕ) (l q : List ℕ) : ℕ :=
  let k := l.headD 0
  let rows := (k-4)/4
  if mode = 0 then rows else
    ((List.range rows).map fun r =>
      (List.range (r+2)).countP fun s =>
        let j := k+2*s
        decide (m < 2*j) && (mode == 1 || decide (l.count j ≠ q.count j))).sum
theorem occur (l q : List ℕ) (d : List.Disjoint l q) (j : ℕ) :
    (mask l ||| mask q).testBit j = decide (l.count j ≠ q.count j) := by
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_or,Bool.or_eq_true,bit,bit,decide_eq_true_eq]
  have a := List.count_pos_iff (a:=j) (l:=l)
  have b := List.count_pos_iff (a:=j) (l:=q)
  have h : j ∈ l → j ∉ q := fun h => d h
  have no : ¬ (0 < l.count j ∧ 0 < q.count j) := fun u => h (a.mp u.1) (b.mp u.2)
  rw [← a,← b]
  omega
theorem correct (m mode : ℕ) (l q : List ℕ) (d : List.Disjoint l q) :
    test m mode (entry l) (entry q) = tally m mode l q := by
  simp only [test,entry,tally,occur l q d]
  rfl
theorem high_row (m mode : ℕ) :
    high m mode = common (54-m) * ((shapes m 8).map fun l =>
      ((partners m 8 l).map (tally m mode l)).sum).sum := by
  unfold high
  simp only [List.map_map,Function.comp_def,List.filter_map,partners]
  congr 2
  apply List.map_congr_left
  intro l _
  congr 1
  apply List.map_congr_left
  intro q hq
  exact correct _ _ _ _ ((partner (k:=8) (m:=m) (by decide) (by decide) l q).mp hq).2.2
end
end Coupon.Missing
namespace Coupon.CensusTotal
open Missing
noncomputable section
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
theorem small_counts : low false = 37851 ∧ low true = 185998 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
theorem missing_counts : total 0 = 34338 ∧ total 1 = 5704 ∧ total 2 = 2252 := by decide +kernel
end
end Coupon.CensusTotal
