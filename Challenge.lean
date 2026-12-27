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
def tally (m mode : ℕ) (l q : List ℕ) : ℕ :=
  let k := l.headD 0
  let rows := (k-4)/4
  if mode = 0 then rows else
    ((List.range rows).map fun r =>
      (List.range (r+2)).countP fun s =>
        let j := k+2*s
        decide (m < 2*j) && (mode == 1 || decide (l.count j ≠ q.count j))).sum
end
end Coupon.Missing
namespace Coupon.CensusTotal
open Missing
noncomputable section
end
end Coupon.CensusTotal
namespace Coupon.CensusRows
open Missing Census
noncomputable section
def bind {α β : Type} (xs : List α) (f : α → List β) : List (α × β) :=
  xs.flatMap fun a => (f a).map (Prod.mk a)
theorem has {α β : Type} {xs : List α} {f : α → List β} {a : α} {b : β} :
    (a,b) ∈ bind xs f ↔ a ∈ xs ∧ b ∈ f a := by sorry
theorem distinct {α β : Type} {xs : List α} {f : α → List β} (d : xs.Nodup)
    (u : ∀ a ∈ xs, (f a).Nodup) : (bind xs f).Nodup := by sorry
theorem sum_bind {α β : Type} (xs : List α) (f : α → List β) (w : α × β → ℕ) :
    ((bind xs f).map w).sum = (xs.map fun a => ((f a).map fun b => w (a,b)).sum).sum := by sorry
theorem fixed {α : Type} (l : List α) (a : ℕ) :
    (l.map fun _ => a).sum = l.length * a := by sorry
theorem scale {α : Type} (l : List α) (w : α → ℕ) (a : ℕ) :
    (l.map fun x => w x * a).sum = (l.map w).sum * a := by sorry
abbrev Item := ℕ × ℕ × List ℕ × List ℕ × List ℕ
def mass (k i : ℕ) := 2*k+2*i
def choices (m k : ℕ) := bind (shapes m k) (partners m k)
def rows (N k len : ℕ) : List Item :=
  bind (List.range len) fun i =>
    bind (List.range (N-mass k i+1)) fun t =>
      bind (shapes t 4) fun _ => choices (mass k i) k
theorem once (N k len : ℕ) (p : 0 < k) (e : k%2=0) : (rows N k len).Nodup := by sorry
theorem row_iff (N k len i t : ℕ) (p : 0 < k) (e : k%2=0) (c l q : List ℕ) :
    (i,t,c,l,q) ∈ rows N k len ↔
      i < len ∧ t ≤ N-mass k i ∧ Valid t 4 c ∧ Valid (mass k i) k l ∧
      Valid (mass k i) k q ∧ eligible l q := by sorry
def read (k : ℕ) (w : ℕ → List ℕ → List ℕ → ℕ) (z : Item) :=
  w (mass k z.1) z.2.2.2.1 z.2.2.2.2
theorem grouped (N k len : ℕ) (w : ℕ → List ℕ → List ℕ → ℕ) :
    ((rows N k len).map (read k w)).sum =
    ((List.range len).map fun i =>
      common (N-mass k i) * ((shapes (mass k i) k).map fun l =>
        ((partners (mass k i) k l).map (w (mass k i) l)).sum).sum).sum := by sorry
def cost (check : Bool) (m : ℕ) (l _ : List ℕ) :=
  if check then (m-2*l.headD 0)/4 else 1
theorem small_total (c : Bool) :
    ((rows 42 4 18).map (read 4 (cost c))).sum = low c := by sorry
theorem high_total (mode : ℕ) :
    ((rows 54 8 20).map (read 8 (fun m => tally m mode))).sum = total mode := by sorry
theorem length : (rows 42 4 18).length = low false := by sorry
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
    (ordered l).Perm l ∧ (ordered l).Pairwise (· ≤ ·) := by sorry
theorem same (a : l.Pairwise (· ≤ ·)) (b : q.Pairwise (· ≤ ·)) (e : l.Perm q) :
    l=q := by sorry
theorem cancel (g h : Shape) :
    g.Perm (joint g h ++ g.diff h) ∧ h.Perm (joint g h ++ h.diff g) := by sorry
theorem disjoint (g h : Shape) : List.Disjoint (g.diff h) (h.diff g) := by sorry
theorem subvalid (v : Valid n 4 g) (e : ∀ j < k, g.count j=h.count j) :
    Valid (g.diff h).sum k (g.diff h) := by sorry
theorem joint_valid (v : Valid n 4 g) (h : Shape) :
    Valid (joint g h).sum 4 (joint g h) := by sorry
theorem swap (p : Pair N k g h) : Pair N k h g := by sorry
theorem totals (p : Pair N k g h) :
    (joint g h).sum+(g.diff h).sum=g.sum ∧ (g.diff h).sum=(h.diff g).sum := by sorry
theorem zero_sum (v : Valid n k l) (b : 0 < k) (e : l.sum=0) : l=[] := by sorry
theorem nonempty (p : Pair N k g h) (b : 0 < k) : g.diff h ≠ [] := by sorry
theorem head (h : l ≠ []) : l.headD 0 ∈ l := by sorry
theorem direction (p : Pair N k g h) (b : 0 < k) :
    (before g h ∨ before h g) ∧ ¬ (before g h ∧ before h g) := by sorry
theorem parity (v : Valid n k l) : n%2=0 := by sorry
theorem bound (vl : Valid m k l) (vq : Valid m k q) (d : eligible l q) :
    2*k ≤ m ∧ 2*l.headD 0 ≤ m := by sorry
theorem compress (p : Pair N k g h) (u : before g h) (b : 4 ≤ k) (e : k%2=0)
    (span : N+2=2*k+2*len) : key k g h ∈ rows N k len := by sorry
theorem left_inverse (p : Pair N k g h) : expand (key k g h) = (g,h) := by sorry
theorem restore (vc : Valid t 4 c) (vl : Valid m k l) (b : 4 ≤ k) :
    Valid (t+m) 4 (ordered (c++l)) := by sorry
theorem recover (vc : Valid t 4 c) (vl : Valid m k l) (vq : Valid m k q)
    (d : eligible l q) (b : 4 ≤ k) :
    joint (ordered (c++l)) (ordered (c++q)) = c ∧
    (ordered (c++l)).diff (ordered (c++q)) = l ∧
    (ordered (c++q)).diff (ordered (c++l)) = q := by sorry
theorem from_row (vc : Valid t 4 c) (vl : Valid (mass k i) k l)
    (vq : Valid (mass k i) k q) (d : eligible l q) (b : 4 ≤ k)
    (size : t+mass k i ≤ N) :
    orient N k (expand (i,t,c,l,q)) ∧
    key k (ordered (c++l)) (ordered (c++q)) = (i,t,c,l,q) := by sorry
theorem inverse {z : Item} (b : 4 ≤ k) (e : k%2=0)
    (span : N+2=2*k+2*len) (hz : z ∈ rows N k len) :
    orient N k (expand z) ∧ key k (expand z).1 (expand z).2 = z := by sorry
def graphs (N k len : ℕ) := (rows N k len).map expand
theorem bijection (b : 4 ≤ k) (e : k%2=0) (span : N+2=2*k+2*len) :
    (graphs N k len).Nodup ∧ ∀ g h, (g,h) ∈ graphs N k len ↔ orient N k (g,h) := by sorry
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
    ((graphs N k len).map (weight w)).sum = ((rows N k len).map (read k w)).sum := by sorry
theorem first (v : Valid m k l) (x : j ∈ l) : l.headD 0 ≤ j := by sorry
theorem pivot (p : Pair N k g h) (u : before g h) (b : 0 < k) :
    let l := g.diff h
    let q := h.diff g
    let j := l.headD 0
    k ≤ j ∧ j%2=0 ∧ 2*j ≤ l.sum ∧ j ∈ l ∧ (∀ i ∈ l, j ≤ i) ∧ (∀ i ∈ q, j < i) ∧
    h.count j < g.count j ∧ ∀ i < j, g.count i=h.count i := by sorry
theorem count_bound (l : List ℕ) (i : ℕ) : l.count i*i ≤ l.sum := by sorry
theorem missing (p : Pair N 8 g h) (u : before g h) (s : ℕ)
    (j : ℕ) (e : j=(g.diff h).headD 0+2*s) (z : (g.diff h).sum < 2*j) :
    1 ≤ s ∧ (g.diff h).count j ≤ 1 ∧ (h.diff g).count j ≤ 1 ∧
    |((g.diff h).count j:ℤ)-((h.diff g).count j:ℤ)| ≤ 1 := by sorry
theorem lower_iff (a : Valid m 4 g) (b : Valid n 4 h) :
    (∀ j < 4, g.count j=h.count j) := by sorry
theorem small : (graphs 42 4 18).length = 37851 ∧
    ((graphs 42 4 18).map (weight (cost true))).sum = 185998 := by sorry
def casesAt (mode : ℕ) :=
  ((graphs 54 8 20).map (weight (fun m => tally m mode))).sum
theorem cases_eq (mode : ℕ) : casesAt mode = total mode := by sorry
theorem counts : casesAt 0=34338 ∧ casesAt 1=5704 ∧ casesAt 2=2252 := by sorry
theorem examples :
    weight (cost true) ([8,10],[18]) = 0 ∧
    weight (cost true) ([4,8,10],[4,18]) = 0 ∧
    (∀ m ∈ [0,1,2], weight (fun n => tally n m) ([8,10],[18]) = 1 ∧
      weight (fun n => tally n m) ([4,8,10],[4,18]) = 1) := by sorry
theorem cutoff (p : Pair N 4 g h) (u : before g h) :
    Pair N 8 g h ↔ 8 ≤ (g.diff h).headD 0 := by sorry
theorem range_size (p : Pair N k g h) (b : 4 ≤ k) :
    4 ≤ g.sum ∧ g.sum%2=0 ∧ g.sum ≤ N := by sorry
end
end Coupon.CensusResult
