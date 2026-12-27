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
theorem empty (p : 0 < k) : Valid 0 k l ↔ l=[] := by sorry
theorem fork (e : k%2=0) (le : k ≤ n) :
    Valid n k l ↔ (∃ t, Valid (n-k) k t ∧ k::t=l) ∨ Valid n (k+2) l := by sorry
theorem enumerate (p : 0 < k) (e : k%2=0) (pf : 0 < f) (b : n+2 ≤ f+k) :
    (∀ t, t ∈ parts f n k ↔ Valid n k t) ∧ (parts f n k).Nodup := by sorry
theorem complete (p : 0 < k) (e : k%2=0) (n : ℕ) :
    (∀ t, t ∈ shapes n k ↔ Valid n k t) ∧ (shapes n k).Nodup := by sorry
theorem bit (l : List ℕ) (j : ℕ) : (mask l).testBit j = true ↔ j ∈ l := by sorry
theorem accepted (l q : List ℕ) : accept (entry l) (entry q) = true ↔
    l.headD 0 < q.headD 0 ∧ List.Disjoint l q := by sorry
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
    q ∈ partners m k l ↔ Valid m k q ∧ eligible l q := by sorry
theorem unique {m k : ℕ} (p : 0 < k) (e : k%2=0) (l : List ℕ) :
    (partners m k l).Nodup := by sorry
theorem low_row (m : ℕ) (check : Bool) :
    rowSum m check = ((shapes m 4).map fun l =>
      (partners m 4 l).length * if check then (m-2*l.headD 0)/4 else 1).sum := by sorry
def tally (m mode : ℕ) (l q : List ℕ) : ℕ :=
  let k := l.headD 0
  let rows := (k-4)/4
  if mode = 0 then rows else
    ((List.range rows).map fun r =>
      (List.range (r+2)).countP fun s =>
        let j := k+2*s
        decide (m < 2*j) && (mode == 1 || decide (l.count j ≠ q.count j))).sum
theorem occur (l q : List ℕ) (d : List.Disjoint l q) (j : ℕ) :
    (mask l ||| mask q).testBit j = decide (l.count j ≠ q.count j) := by sorry
theorem correct (m mode : ℕ) (l q : List ℕ) (d : List.Disjoint l q) :
    test m mode (entry l) (entry q) = tally m mode l q := by sorry
theorem high_row (m mode : ℕ) :
    high m mode = common (54-m) * ((shapes m 8).map fun l =>
      ((partners m 8 l).map (tally m mode l)).sum).sum := by sorry
end
end Coupon.Missing
namespace Coupon.CensusTotal
open Missing
noncomputable section
theorem small_counts : low false = 37851 ∧ low true = 185998 := by sorry
theorem missing_counts : total 0 = 34338 ∧ total 1 = 5704 ∧ total 2 = 2252 := by sorry
end
end Coupon.CensusTotal
