module
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.List.Count
public import Mathlib.Data.List.Nodup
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
namespace Coupon.CensusRows
open Missing Census
noncomputable section
def bind {α β : Type} (xs : List α) (f : α → List β) : List (α × β) :=
  xs.flatMap fun a => (f a).map (Prod.mk a)
theorem has {α β : Type} {xs : List α} {f : α → List β} {a : α} {b : β} :
    (a,b) ∈ bind xs f ↔ a ∈ xs ∧ b ∈ f a := by
  simp [bind]
theorem distinct {α β : Type} {xs : List α} {f : α → List β} (d : xs.Nodup)
    (u : ∀ a ∈ xs, (f a).Nodup) : (bind xs f).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun x hx => (u _ hx).map (fun _ _ e => (Prod.mk.inj e).2),?_⟩
  apply List.Pairwise.imp _ d
  intro a b ne z ha hb
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,_,h⟩ := List.mem_map.mp hb
  exact ne (Prod.mk.inj h).1.symm
theorem sum_bind {α β : Type} (xs : List α) (f : α → List β) (w : α × β → ℕ) :
    ((bind xs f).map w).sum = (xs.map fun a => ((f a).map fun b => w (a,b)).sum).sum := by
  induction xs with
  | nil => simp [bind]
  | cons x xs ih =>
    unfold bind at *
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      List.map_cons,List.sum_cons,ih]
theorem fixed {α : Type} (l : List α) (a : ℕ) :
    (l.map fun _ => a).sum = l.length * a := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
theorem scale {α : Type} (l : List α) (w : α → ℕ) (a : ℕ) :
    (l.map fun x => w x * a).sum = (l.map w).sum * a := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons,List.sum_cons,ih,Nat.add_mul]
abbrev Item := ℕ × ℕ × List ℕ × List ℕ × List ℕ
def mass (k i : ℕ) := 2*k+2*i
def choices (m k : ℕ) := bind (shapes m k) (partners m k)
def rows (N k len : ℕ) : List Item :=
  bind (List.range len) fun i =>
    bind (List.range (N-mass k i+1)) fun t =>
      bind (shapes t 4) fun _ => choices (mass k i) k
theorem once (N k len : ℕ) (p : 0 < k) (e : k%2=0) : (rows N k len).Nodup := by
  refine distinct List.nodup_range fun i _ => distinct List.nodup_range fun t _ =>
    distinct (complete (by decide) (by decide) t).2 fun _ _ =>
    distinct (complete p e _).2 fun _ _ => unique p e _
theorem row_iff (N k len i t : ℕ) (p : 0 < k) (e : k%2=0) (c l q : List ℕ) :
    (i,t,c,l,q) ∈ rows N k len ↔
      i < len ∧ t ≤ N-mass k i ∧ Valid t 4 c ∧ Valid (mass k i) k l ∧
      Valid (mass k i) k q ∧ eligible l q := by
  simp only [rows,choices,has,List.mem_range,Nat.lt_succ_iff,
    (complete (k:=4) (by decide) (by decide) t).1,(complete p e _).1,partner p e]
def read (k : ℕ) (w : ℕ → List ℕ → List ℕ → ℕ) (z : Item) :=
  w (mass k z.1) z.2.2.2.1 z.2.2.2.2
theorem grouped (N k len : ℕ) (w : ℕ → List ℕ → List ℕ → ℕ) :
    ((rows N k len).map (read k w)).sum =
    ((List.range len).map fun i =>
      common (N-mass k i) * ((shapes (mass k i) k).map fun l =>
        ((partners (mass k i) k l).map (w (mass k i) l)).sum).sum).sum := by
  unfold rows choices
  simp only [sum_bind,read]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [fixed]
  exact scale _ (fun t => (shapes t 4).length) _
def cost (check : Bool) (m : ℕ) (l _ : List ℕ) :=
  if check then (m-2*l.headD 0)/4 else 1
theorem small_total (c : Bool) :
    ((rows 42 4 18).map (read 4 (cost c))).sum = low c := by
  rw [grouped,low]
  refine congrArg (fun l : List ℕ => l.sum) (List.map_congr_left ?_)
  intro i _
  rw [small,low_row]
  have h (m : ℕ) (l : List ℕ) : ((partners m 4 l).map (cost c m l)).sum =
      (partners m 4 l).length * if c then (m-2*l.headD 0)/4 else 1 :=
    fixed _ _
  simp only [h]
  rfl
theorem high_total (mode : ℕ) :
    ((rows 54 8 20).map (read 8 (fun m => tally m mode))).sum = total mode := by
  rw [grouped,total]
  refine congrArg (fun l : List ℕ => l.sum) (List.map_congr_left ?_)
  intro i _
  rw [high_row]
  rfl
theorem length : (rows 42 4 18).length = low false := by
  have h (w : List Item) : (w.map (read 4 (cost false))).sum = w.length := by
    exact (fixed w 1).trans (Nat.mul_one _)
  exact (h _).symm.trans (small_total false)
end
end Coupon.CensusRows
namespace Coupon.CensusGraph
open Census Missing CensusRows
noncomputable section
abbrev Shape := List ℕ
def Pair (N k : ℕ) (g h : Shape) :=
  Valid g.sum 4 g ∧ Valid h.sum 4 h ∧ g.sum=h.sum ∧ g.sum ≤ N ∧
    g ≠ h ∧ ∀ j < k, g.count j=h.count j
def joint (g h : Shape) := g.diff (g.diff h)
def before (g h : Shape) := (g.diff h).headD 0 < (h.diff g).headD 0
def orient (N k : ℕ) (p : Shape × Shape) :=
  Pair N k p.1 p.2 ∧ before p.1 p.2
def key (k : ℕ) (g h : Shape) : Item :=
  (((g.diff h).sum-2*k)/2,(joint g h).sum,joint g h,g.diff h,h.diff g)
def ordered (l : Shape) := l.mergeSort (fun a b => decide (a≤b))
def expand (z : Item) : Shape × Shape :=
  (ordered (z.2.2.1 ++ z.2.2.2.1),ordered (z.2.2.1 ++ z.2.2.2.2))
variable {g h c l q : Shape} {N k m n i t len : ℕ}
theorem sort (l : Shape) :
    (ordered l).Perm l ∧ (ordered l).Pairwise (· ≤ ·) := by
  refine ⟨List.mergeSort_perm _ _,?_⟩
  simpa only [decide_eq_true_eq,ordered] using
    List.pairwise_mergeSort (le:=fun a b : ℕ => decide (a ≤ b))
      (by simp only [decide_eq_true_eq];exact fun _ _ _ p q => p.trans q)
      (by simp only [Bool.or_eq_true,decide_eq_true_eq];exact le_total) l
theorem same (a : l.Pairwise (· ≤ ·)) (b : q.Pairwise (· ≤ ·)) (e : l.Perm q) :
    l=q :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) a b e
theorem cancel (g h : Shape) :
    g.Perm (joint g h ++ g.diff h) ∧ h.Perm (joint g h ++ h.diff g) := by
  constructor <;> rw [List.perm_iff_count] <;> intro i <;>
    simp only [List.count_append,joint,List.count_diff] <;> omega
theorem disjoint (g h : Shape) : List.Disjoint (g.diff h) (h.diff g) := by
  intro j a b
  have x := List.count_pos_iff.mpr a
  have y := List.count_pos_iff.mpr b
  rw [List.count_diff] at x y
  omega
theorem subvalid (v : Valid n 4 g) (e : ∀ j < k, g.count j=h.count j) :
    Valid (g.diff h).sum k (g.diff h) := by
  refine ⟨rfl,v.2.1.sublist (List.diff_sublist _ _),fun j hj =>
    ⟨?_,(v.2.2 j (List.diff_subset _ _ hj)).2⟩⟩
  by_contra! b
  have a := List.count_pos_iff.mpr hj
  rw [List.count_diff,e j b] at a
  omega
theorem joint_valid (v : Valid n 4 g) (h : Shape) :
    Valid (joint g h).sum 4 (joint g h) :=
  ⟨rfl,v.2.1.sublist (List.diff_sublist _ _),fun j hj => v.2.2 j (List.diff_subset _ _ hj)⟩
theorem swap (p : Pair N k g h) : Pair N k h g :=
  ⟨p.2.1,p.1,p.2.2.1.symm,p.2.2.1 ▸ p.2.2.2.1,Ne.symm p.2.2.2.2.1,
    fun j hj => (p.2.2.2.2.2 j hj).symm⟩
theorem totals (p : Pair N k g h) :
    (joint g h).sum+(g.diff h).sum=g.sum ∧ (g.diff h).sum=(h.diff g).sum := by
  obtain ⟨a,b⟩ := cancel g h
  have e := a.sum_eq
  have f := b.sum_eq
  rw [List.sum_append] at e f
  exact ⟨e.symm,Nat.add_left_cancel (e.symm.trans (p.2.2.1.trans f))⟩
theorem zero_sum (v : Valid n k l) (b : 0 < k) (e : l.sum=0) : l=[] :=
  (empty b).mp ⟨e,v.2⟩
theorem nonempty (p : Pair N k g h) (b : 0 < k) : g.diff h ≠ [] := by
  intro a
  have z := (totals p).2
  rw [a,List.sum_nil] at z
  have d := zero_sum (subvalid p.2.1 (swap p).2.2.2.2.2) b z.symm
  obtain ⟨u,v⟩ := cancel g h
  rw [a] at u
  rw [d] at v
  exact p.2.2.2.2.1 (same p.1.2.1 p.2.1.2.1 (u.trans v.symm))
theorem head (h : l ≠ []) : l.headD 0 ∈ l := by
  cases l <;> simp_all
theorem direction (p : Pair N k g h) (b : 0 < k) :
    (before g h ∨ before h g) ∧ ¬ (before g h ∧ before h g) := by
  have a := head (nonempty p b)
  have d := head (nonempty (swap p) b)
  have ne : (g.diff h).headD 0 ≠ (h.diff g).headD 0 := by
    intro e
    rw [e] at a
    exact disjoint g h a d
  unfold before
  omega
theorem parity (v : Valid n k l) : n%2=0 := by
  have h := v.2.2
  rw [← v.1]
  clear v
  induction l with
  | nil => rfl
  | cons j l ih =>
    have a := (h j List.mem_cons_self).2
    have b := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    rw [List.sum_cons]
    omega
theorem bound (vl : Valid m k l) (vq : Valid m k q) (d : eligible l q) :
    2*k ≤ m ∧ 2*l.headD 0 ≤ m := by
  have s := vl.1
  have r := vq.1
  have e := d.1
  match l,q with
  | _,[] => simp at e
  | [],j::q =>
    simp only [List.headD_cons,List.headD_nil,List.sum_nil,List.sum_cons] at e s r
    omega
  | [i],j::q =>
    simp only [List.headD_cons,List.sum_cons,List.sum_nil] at e s r
    omega
  | i::a::l,j::q =>
    have z := (vl.2.2 i List.mem_cons_self).1
    have b := (List.pairwise_cons.mp vl.2.1).1 a List.mem_cons_self
    simp only [List.headD_cons,List.sum_cons] at s ⊢
    omega
theorem compress (p : Pair N k g h) (u : before g h) (b : 4 ≤ k) (e : k%2=0)
    (span : N+2=2*k+2*len) : key k g h ∈ rows N k len := by
  have a := subvalid p.1 p.2.2.2.2.2
  have s := totals p
  have v := subvalid p.2.1 (swap p).2.2.2.2.2
  rw [← s.2] at v
  have d : eligible (g.diff h) (h.diff g) := ⟨u, disjoint g h⟩
  have low := (bound a v d).1
  have even := parity a
  have high := p.2.2.2.1
  have w : mass k (((g.diff h).sum-2*k)/2) = (g.diff h).sum := by
    unfold mass
    omega
  rw [key,row_iff _ _ _ _ _ (by omega) e,w]
  exact ⟨by omega,by omega,joint_valid p.1 h,a,v,d⟩
theorem left_inverse (p : Pair N k g h) : expand (key k g h) = (g,h) := by
  obtain ⟨a,b⟩ := cancel g h
  exact Prod.ext (same (sort _).2 p.1.2.1 ((sort _).1.trans a.symm))
    (same (sort _).2 p.2.1.2.1 ((sort _).1.trans b.symm))
theorem restore (vc : Valid t 4 c) (vl : Valid m k l) (b : 4 ≤ k) :
    Valid (t+m) 4 (ordered (c++l)) := by
  obtain ⟨p,s⟩ := sort (c++l)
  refine ⟨by rw [p.sum_eq,List.sum_append,vc.1,vl.1],s,?_⟩
  intro i hi
  rcases List.mem_append.mp (p.mem_iff.mp hi) with h|h
  · exact vc.2.2 i h
  · have := vl.2.2 i h
    omega
theorem recover (vc : Valid t 4 c) (vl : Valid m k l) (vq : Valid m k q)
    (d : eligible l q) (b : 4 ≤ k) :
    joint (ordered (c++l)) (ordered (c++q)) = c ∧
    (ordered (c++l)).diff (ordered (c++q)) = l ∧
    (ordered (c++q)).diff (ordered (c++l)) = q := by
  have a := (restore vc vl b).2.1
  have f := (restore vc vq b).2.1
  have h : ∀ j, l.count j=0 ∨ q.count j=0 := by
    intro j
    rw [List.count_eq_zero,List.count_eq_zero]
    by_cases x : j ∈ l
    · exact Or.inr (d.2 x)
    · exact Or.inl x
  refine ⟨same (a.sublist (List.diff_sublist _ _)) vc.2.1 ?_,
    same (a.sublist (List.diff_sublist _ _)) vl.2.1 ?_,
    same (f.sublist (List.diff_sublist _ _)) vq.2.1 ?_⟩ <;>
      rw [List.perm_iff_count] <;> intro i <;>
      simp only [joint,List.count_diff,List.perm_iff_count.mp (sort _).1,List.count_append] <;>
      have := h i <;> omega
theorem from_row (vc : Valid t 4 c) (vl : Valid (mass k i) k l)
    (vq : Valid (mass k i) k q) (d : eligible l q) (b : 4 ≤ k)
    (size : t+mass k i ≤ N) :
    orient N k (expand (i,t,c,l,q)) ∧
    key k (ordered (c++l)) (ordered (c++q)) = (i,t,c,l,q) := by
  obtain ⟨u,v,w⟩ := recover vc vl vq d b
  have a := restore vc vl b
  have f := restore vc vq b
  have ord : before (ordered (c++l)) (ordered (c++q)) := by
    rw [before,v,w]
    exact d.1
  have ne : ordered (c++l) ≠ ordered (c++q) := by
    intro eq
    unfold before at ord
    rw [eq] at ord
    exact Nat.lt_irrefl _ ord
  refine ⟨⟨⟨⟨rfl,a.2⟩,⟨rfl,f.2⟩,a.1.trans f.1.symm,a.1.le.trans size,ne,?_⟩,ord⟩,?_⟩
  · intro j hj
    change (ordered (c++l)).count j=(ordered (c++q)).count j
    have z : l.count j=0 := List.count_eq_zero.mpr fun h => hj.not_ge (vl.2.2 _ h).1
    have x : q.count j=0 := List.count_eq_zero.mpr fun h => hj.not_ge (vq.2.2 _ h).1
    simp only [List.perm_iff_count.mp (sort _).1,List.count_append,z,x]
  · rw [key,u,v,w,vc.1,vl.1]
    have eq : (mass k i - 2*k)/2 = i := by unfold mass;omega
    rw [eq]
theorem inverse {z : Item} (b : 4 ≤ k) (e : k%2=0)
    (span : N+2=2*k+2*len) (hz : z ∈ rows N k len) :
    orient N k (expand z) ∧ key k (expand z).1 (expand z).2 = z := by
  obtain ⟨i,t,c,l,q⟩ := z
  obtain ⟨p,x,a,f,r,d⟩ := (row_iff _ _ _ _ _ (by omega) e _ _ _).mp hz
  exact from_row a f r d b (by unfold mass at *;omega)
def graphs (N k len : ℕ) := (rows N k len).map expand
theorem bijection (b : 4 ≤ k) (e : k%2=0) (span : N+2=2*k+2*len) :
    (graphs N k len).Nodup ∧ ∀ g h, (g,h) ∈ graphs N k len ↔ orient N k (g,h) := by
  constructor
  · apply (once N k len (by omega) e).map_on
    intro a ha d hd eq
    have x := (inverse b e span ha).2
    rw [eq] at x
    exact x.symm.trans (inverse b e span hd).2
  intro g h
  rw [graphs,List.mem_map]
  constructor
  · rintro ⟨z,hz,eq⟩
    exact eq ▸ (inverse b e span hz).1
  · rintro ⟨p,u⟩
    exact ⟨key k g h,compress p u b e span,left_inverse p⟩
end
end Coupon.CensusGraph
namespace Coupon.CensusResult
open CensusGraph CensusRows Census Missing
noncomputable section
variable {N k len m n j : ℕ} {l q g h : Shape}
def weight (w : ℕ → List ℕ → List ℕ → ℕ) (z : Shape × Shape) :=
  w (z.1.diff z.2).sum (z.1.diff z.2) (z.2.diff z.1)
theorem transfer (b : 4 ≤ k) (e : k%2=0)
    (w : ℕ → List ℕ → List ℕ → ℕ) :
    ((graphs N k len).map (weight w)).sum = ((rows N k len).map (read k w)).sum := by
  rw [graphs,List.map_map]
  refine congrArg (fun l : List ℕ => l.sum) (List.map_congr_left ?_)
  rintro ⟨i,t,c,l,q⟩ hz
  obtain ⟨_,_,a,f,r,d⟩ := (row_iff _ _ _ _ _ (by omega) e _ _ _).mp hz
  obtain ⟨_,v,z⟩ := recover a f r d b
  change w ((ordered (c++l)).diff (ordered (c++q))).sum
    ((ordered (c++l)).diff (ordered (c++q))) ((ordered (c++q)).diff (ordered (c++l))) =
    w (mass k i) l q
  rw [v,z,f.1]
theorem first (v : Valid m k l) (x : j ∈ l) : l.headD 0 ≤ j := by
  cases l with
  | nil => simp at x
  | cons i l =>
    rcases List.mem_cons.mp x with rfl|h
    · exact le_rfl
    · exact (List.pairwise_cons.mp v.2.1).1 _ h
theorem pivot (p : Pair N k g h) (u : before g h) (b : 0 < k) :
    let l := g.diff h
    let q := h.diff g
    let j := l.headD 0
    k ≤ j ∧ j%2=0 ∧ 2*j ≤ l.sum ∧ j ∈ l ∧ (∀ i ∈ l, j ≤ i) ∧ (∀ i ∈ q, j < i) ∧
    h.count j < g.count j ∧ ∀ i < j, g.count i=h.count i := by
  have a := subvalid p.1 p.2.2.2.2.2
  have v := subvalid p.2.1 (swap p).2.2.2.2.2
  rw [← (totals p).2] at v
  have x := head (nonempty p b)
  have z := a.2.2 _ x
  have d : eligible (g.diff h) (h.diff g) := ⟨u,disjoint _ _⟩
  refine ⟨z.1,z.2,(bound a v d).2,x,fun _ hi => first a hi,
    fun _ hi => lt_of_lt_of_le u (first v hi),?_,?_⟩
  · have y := List.count_pos_iff.mpr x
    rw [List.count_diff] at y
    exact Nat.lt_of_sub_pos y
  · intro i hi
    have y := List.count_eq_zero.mpr (fun h => hi.not_ge (first (j:=i) a h))
    have r := List.count_eq_zero.mpr (fun h => hi.not_ge (le_trans u.le (first (j:=i) v h)))
    rw [List.count_diff] at y r
    omega
theorem count_bound (l : List ℕ) (i : ℕ) : l.count i*i ≤ l.sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    by_cases h : j=i
    · subst j
      rw [List.count_cons_self,Nat.succ_mul,List.sum_cons]
      omega
    · rw [List.count_cons_of_ne h,List.sum_cons]
      omega
theorem missing (p : Pair N 8 g h) (u : before g h) (s : ℕ)
    (j : ℕ) (e : j=(g.diff h).headD 0+2*s) (z : (g.diff h).sum < 2*j) :
    1 ≤ s ∧ (g.diff h).count j ≤ 1 ∧ (h.diff g).count j ≤ 1 ∧
    |((g.diff h).count j:ℤ)-((h.diff g).count j:ℤ)| ≤ 1 := by
  have a := (pivot p u (by decide)).2.2.1
  have x : (g.diff h).count j ≤ 1 := by
    by_contra! r
    exact z.not_ge ((Nat.mul_le_mul_right j r).trans (count_bound _ _))
  have y : (h.diff g).count j ≤ 1 := by
    by_contra! r
    rw [(totals p).2] at z
    exact z.not_ge ((Nat.mul_le_mul_right j r).trans (count_bound _ _))
  rw [abs_le]
  omega
theorem lower_iff (a : Valid m 4 g) (b : Valid n 4 h) :
    (∀ j < 4, g.count j=h.count j) := by
  intro j hj
  rw [List.count_eq_zero.mpr (fun x => hj.not_ge (a.2.2 j x).1),
      List.count_eq_zero.mpr (fun x => hj.not_ge (b.2.2 j x).1)]
theorem small : (graphs 42 4 18).length = 37851 ∧
    ((graphs 42 4 18).map (weight (cost true))).sum = 185998 := by
  constructor
  · rw [graphs,List.length_map,CensusRows.length]
    exact CensusTotal.small_counts.1
  · rw [transfer (by decide) (by decide),small_total]
    exact CensusTotal.small_counts.2
def casesAt (mode : ℕ) :=
  ((graphs 54 8 20).map (weight (fun m => tally m mode))).sum
theorem cases_eq (mode : ℕ) : casesAt mode = total mode := by
  rw [casesAt,transfer (by decide) (by decide),high_total]
theorem counts : casesAt 0=34338 ∧ casesAt 1=5704 ∧ casesAt 2=2252 := by
  rw [cases_eq,cases_eq,cases_eq]
  exact CensusTotal.missing_counts
theorem examples :
    weight (cost true) ([8,10],[18]) = 0 ∧
    weight (cost true) ([4,8,10],[4,18]) = 0 ∧
    (∀ m ∈ [0,1,2], weight (fun n => tally n m) ([8,10],[18]) = 1 ∧
      weight (fun n => tally n m) ([4,8,10],[4,18]) = 1) := by decide
theorem cutoff (p : Pair N 4 g h) (u : before g h) :
    Pair N 8 g h ↔ 8 ≤ (g.diff h).headD 0 := by
  constructor
  · intro v
    exact (pivot v u (by decide)).1
  · intro b
    have a := (pivot p u (by decide)).2.2.2.2.2.2.2
    exact ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,fun j hj => a j (hj.trans_le b)⟩
theorem range_size (p : Pair N k g h) (b : 4 ≤ k) :
    4 ≤ g.sum ∧ g.sum%2=0 ∧ g.sum ≤ N := by
  have hl := head (nonempty p (by omega))
  have w := List.diff_subset _ _ hl
  have a := (p.1.2.2 _ w).1
  have z := List.count_pos_iff.mpr w
  have s := (Nat.mul_le_mul_right _ z).trans (count_bound _ _)
  rw [show Nat.succ 0=1 from rfl, Nat.one_mul] at s
  exact ⟨a.trans s,parity p.1,p.2.2.2.1⟩
end
end Coupon.CensusResult
