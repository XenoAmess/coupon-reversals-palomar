module
public import Std
@[expose] public section
namespace Coupon
def Sign (s : Bool) (x : Int) : Prop := if s then 0 < x else x < 0
def Alt (f : Nat → Int) : Nat → Bool → Nat → Prop
  | 0, _, _ => True
  | r+1, s, lo => ∃ i, lo ≤ i ∧ Sign s (f i) ∧ Alt f r (!s) (i+1)
theorem opposite {s : Bool} {x : Int} (h : Sign s x) : ¬ Sign (!s) x := by sorry
def Local (f g : Nat → Int) :=
  ∀ i s, Sign s (g i) → ∃ j, j ≤ i ∧ i ≤ j+1 ∧ Sign s (f j)
theorem pull {f g : Nat → Int} (h : Local f g) (r : Nat) (s : Bool) (lo : Nat)
    (avoid : ∀ j, lo = j+1 → ¬ Sign s (f j)) (a : Alt g r s lo) :
    Alt f r s lo := by sorry
def step (b : Nat → Int) (i : Nat) : Int :=
  (i : Int) * b i + ((i+1 : Nat) : Int) * b (i+1)
def row (b : Nat → Int) : Nat → Nat → Int
  | 0 => b
  | d+1 => step (row b d)
def output (b : Nat → Int) (i : Nat) : Int := row b i 0
def frontier (b : Nat → Int) (d i : Nat) : Int :=
  if i < d then output b i else row b d (i-d)
theorem witness (i : Nat) (b : Nat → Int) (s : Bool) (h : Sign s (step b i)) :
    Sign s (b i) ∨ Sign s (b (i+1)) := by sorry
theorem frontier_local (b : Nat → Int) (d : Nat) :
    Local (frontier b d) (frontier b (d+1)) := by sorry
theorem frontier_bound (b : Nat → Int) (d r : Nat) (s : Bool)
    (a : Alt (frontier b d) r s 0) : Alt b r s 0 := by sorry
theorem finite_prefix {f : Nat → Int} {r lo : Nat} {s : Bool} (a : Alt f r s lo) :
    ∃ d, ∀ g : Nat → Int, (∀ i, i < d → g i = f i) → Alt g r s lo := by sorry
theorem variation (b : Nat → Int) (r : Nat) (s : Bool)
    (a : Alt (output b) r s 0) : Alt b r s 0 := by sorry
def dot (a b : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => dot a b n + a n * b n
def advance (a : Nat → Int) (j : Nat) : Int :=
  (j : Int) * (a j + a (j-1))
def onto : Nat → Nat → Int
  | 0 => fun k => if k = 0 then 1 else 0
  | d+1 => advance (onto d)
theorem support (d k : Nat) (h : d < k) : onto d k = 0 := by sorry
theorem adjoint (a b : Nat → Int) (n : Nat) :
    dot a (step b) n =
    dot (advance a) b n + (n:Int) * a (n-1) * b n := by sorry
theorem shift (b : Nat → Int) (d : Nat) :
    row b (d+1) = row (step b) d := by sorry
theorem fibres (b : Nat → Int) (d : Nat) :
    output b d = dot (onto d) b (d+1) := by sorry
theorem variation_fibres (b : Nat → Int) (r : Nat) (s : Bool)
    (h : Alt (fun d => dot (onto d) b (d+1)) r s 0) : Alt b r s 0 := by sorry
end Coupon
namespace Coupon
def slot (j : Nat) (side : Bool) : List Nat :=
  if side then [2*j, 2*j, 4*j+4] else [4*j, 2*j+2, 2*j+2]
theorem slot_size (j : Nat) (side : Bool) :
    (slot j side).length = 3 ∧ (slot j side).sum = 8*j+4 := by sorry
theorem slot_legal (j h : Nat) (side : Bool) (lo : h ≤ j) (minimum : 2 ≤ h) :
    ∀ r ∈ slot j side, 2*h ≤ r ∧ r % 2 = 0 ∧ 4 ≤ r := by sorry
def build (keys : List Nat) (side : Nat → Bool) :=
  keys.flatMap fun j => slot j (side j)
theorem build_size (keys : List Nat) (side : Nat → Bool) :
    (build keys side).length = 3*keys.length ∧
    (build keys side).sum = (keys.map fun j => 8*j+4).sum := by sorry
open Lean.Grind Std
section Ordered
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
theorem log_error (a b z : R)
    (ha : 2*z-z*z ≤ 2*a) (ha' : a ≤ z)
    (hb : 0 ≤ b) (hb' : b ≤ z*z) :
    -(2*(z*z)) ≤ 2*a-b-2*z ∧ 2*a-b-2*z ≤ 0 := by sorry
theorem adjacent (x z f g : R)
    (hf : -(2*(z*z)) ≤ f-2*z ∧ f-2*z ≤ 0)
    (hg : -(2*(z*z)) ≤ g-2*(x*z) ∧ g-2*(x*z) ≤ 0) :
    -(2*(z*z)) ≤ (f-g)-2*(1-x)*z ∧ (f-g)-2*(1-x)*z ≤ 2*(z*z) := by sorry
def score (v : Nat → R) : List (Nat × Bool) → R
  | [] => 0
  | (i,s)::xs => (if s then v i else -(v i)) + score v xs
def budget (v : Nat → R) : List (Nat × Bool) → R
  | [] => 0
  | (i,_)::xs => v i + budget v xs
theorem sum_error (v w e : Nat → R) (xs : List (Nat × Bool))
    (err : ∀ i, -(e i) ≤ v i - w i ∧ v i - w i ≤ e i) :
    -(budget e xs) ≤ score v xs - score w xs ∧
    score v xs - score w xs ≤ budget e xs := by sorry
theorem sum_wins (v w e : Nat → R) (xs : List (Nat × Bool))
    (err : ∀ i, -(e i) ≤ v i - w i ∧ v i - w i ≤ e i)
    (margin : budget e xs < score w xs) : 0 < score v xs := by sorry
theorem minimum_gap (a b c δ : R) (win : δ ≤ a-b) (other : c ≤ b) :
    δ ≤ a-c := by sorry
end Ordered
end Coupon
namespace Coupon
open Lean.Grind
variable {R : Type} [CommRing R]
def cycle (y : R) : Nat → R
  | 0 => 2
  | 1 => y
  | r+2 => y*(cycle y (r+1) + cycle y r)
theorem trace (y u v : R) (a : u+v = y) (b : u*v = -y) (r : Nat) :
    cycle y r = u^r + v^r := by sorry
theorem paired (y u v : R) (a : u+v = y) (b : u*v = -y) (j r : Nat) :
    v^(j+j)*u^(r+(j+j)) + u^(j+j)*v^(r+(j+j)) =
      y^(j+j)*cycle y r := by sorry
theorem midpoint (y u v : R) (b : u*v = -y) (j : Nat) :
    u^(j+j)*v^(j+j) = y^(j+j) := by sorry
def pairs : List Nat → List (Nat × Nat)
  | [] => [(0,0)]
  | r::rs => (pairs rs).map (fun (i,j) => (r+i,j)) ++
      (pairs rs).map (fun (i,j) => (i,r+j))
def termSum (w : Nat × Nat → R) : List (Nat × Nat) → R
  | [] => 0
  | p::ps => w p + termSum w ps
theorem sum_append (w : Nat × Nat → R) (ps qs : List (Nat × Nat)) :
    termSum w (ps ++ qs) = termSum w ps + termSum w qs := by sorry
theorem term_map (w : Nat × Nat → R) (f : Nat × Nat → Nat × Nat)
    (s : R) (h : ∀ p, w (f p) = s*w p) (ps : List (Nat × Nat)) :
    termSum w (ps.map f) = s * termSum w ps := by sorry
def coverProduct (y : R) : List Nat → R
  | [] => 1
  | r::rs => cycle y r * coverProduct y rs
theorem expand (y u v : R) (a : u+v = y) (b : u*v = -y) (rs : List Nat) :
    coverProduct y rs = termSum (fun (i,j) => u^i * v^j) (pairs rs) := by sorry
end Coupon
namespace Coupon
def coeff : Nat → Nat → Nat
  | 0, k => if k = 0 then 2 else 0
  | 1, k => if k = 1 then 1 else 0
  | _+2, 0 => 0
  | r+2, k+1 => coeff (r+1) k + coeff r k
def trimmed (r k : Nat) : Nat :=
  if r = 0 then (if k = 0 then 1 else 0) else coeff r k
theorem coeff_shift (r k : Nat) (pos : 1 ≤ r) :
    coeff r k ≤ coeff (r+1) (k+1) := by sorry
theorem four (r k : Nat) :
    trimmed r k ≤ trimmed (r+4) (k+4) := by sorry
theorem dominate (r k : Nat) :
    (if k < 4 then 0 else trimmed r (k-4)) ≤ trimmed (r+4) k := by sorry
theorem remainder (n r : Nat) (hn : 12 ≤ n) (hr : r ≤ (n-8)/6) (even : n%2 = 0) :
    4 + (n-4) = n ∧ 8 ≤ n-4 ∧ (n-4)%2 = 0 ∧
    6*r + (n-6*r) = n ∧ 8 ≤ n-6*r ∧ (n-6*r)%2 = 0 := by sorry
end Coupon
namespace Coupon.Example
def G : List Nat := [4,4,10,10,12,12,12,12,20,32,36]
def H : List Nat := [6,6,6,6,8,16,16,18,18,24,40]
theorem geometry :
    G.sum = 164 ∧ H.sum = 164 ∧ G.length = 11 ∧ H.length = 11 ∧
    (G ++ H).all (fun r => r % 2 == 0 && 4 ≤ r) = true := by sorry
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
theorem initial :
    List.zipWith sign (matching G) (matching H) =
    List.replicate 4 0 ++ List.replicate 68 1 ++ List.replicate 7 (-1) ++ [1,1,-1,0] := by sorry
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
    List.replicate 83 0 ++ [-1,1,1,1] ++ List.replicate 10 (-1) ++ [1] := by sorry
end Coupon.Example
namespace Coupon.Example
open Coupon
def base (g : List Nat) := List.replicate 82 0 ++ (matching g).reverse
def atIndex (xs : List Nat) (i : Nat) : Int :=
  (xs[i]?.getD 0 : Nat)
def coeffDiff (i : Nat) := atIndex (base G) i - atIndex (base H) i
theorem four_witnesses :
    output coeffDiff 83 < 0 ∧ 0 < output coeffDiff 84 ∧
    output coeffDiff 87 < 0 ∧ 0 < output coeffDiff 97 := by sorry
def pattern (i : Nat) (x : Int) :=
  (x < 0 → (i = 83 ∨ (86 ≤ i ∧ i ≤ 92))) ∧
  (0 < x → (84 ≤ i ∧ i ≤ 85) ∨ (93 ≤ i ∧ i ≤ 160))
instance (i : Nat) (x : Int) : Decidable (pattern i x) := by unfold pattern; infer_instance
theorem all_indices (i : Nat) : pattern i (coeffDiff i) := by sorry
theorem block (s : Bool) (i : Nat) (h : Sign s (coeffDiff i)) :
    (s = false ∧ (i = 83 ∨ (86 ≤ i ∧ i ≤ 92))) ∨
    (s = true ∧ ((84 ≤ i ∧ i ≤ 85) ∨ (93 ≤ i ∧ i ≤ 160))) := by sorry
theorem no_five (s : Bool) : ¬ Alt (output coeffDiff) 5 s 0 := by sorry
theorem exact_alternation :
    Alt (output coeffDiff) 4 false 0 ∧
    (∀ s, ¬ Alt (output coeffDiff) 5 s 0) := by sorry
theorem exact_prefix :
    ∀ d : Fin 98,
      (if output coeffDiff d.val < 0 then (-1:Int)
       else if 0 < output coeffDiff d.val then 1 else 0) =
      (if d.val < 83 then 0 else if d.val = 83 then -1
       else if d.val < 87 then 1 else if d.val < 97 then -1 else 1) := by sorry
end Coupon.Example
namespace Coupon.Late
theorem volume (xs : List Nat) (j : Nat) : xs.count j * j ≤ xs.sum := by sorry
def delta (g h : List Nat) (j : Nat) : Int := (g.count j : Int) - h.count j
theorem delta_volume (g h : List Nat) (j n : Nat) (hg : g.sum = n) (hh : h.sum = n) :
    (delta g h j).natAbs * j ≤ n := by sorry
theorem omitted (g h : List Nat) (m k s : Nat) (hg : g.sum = m) (hh : h.sum = m)
    (hk : 2*k ≤ m) (far : m < 2*(k+2*s)) :
    1 ≤ s ∧ (delta g h (k+2*s)).natAbs ≤ 1 := by sorry
theorem nonzero_omission : delta [8,10] [18] 10 = 1 ∧ 18 < 2*10 := by sorry
def blocks (k : Nat) (side : Bool) : List Int → List Nat
  | [] => []
  | c :: cs => List.replicate (if side then c.toNat else (-c).toNat) k ++
      blocks (k+2) side cs
theorem lengths (k : Nat) (b : Bool) (cs : List Int) (hk : k%2 = 0) :
    ∀ j ∈ blocks k b cs, k ≤ j ∧ j%2 = 0 := by sorry
theorem counts (k : Nat) (b : Bool) (cs : List Int) (hk : k%2 = 0)
    (i : Nat) (hi : i < cs.length) :
    (blocks k b cs).count (k+2*i) =
      if b then cs[i].toNat else (-cs[i]).toNat := by sorry
def valid (n : Nat) (xs : List Nat) :=
  xs.sum = n ∧ ∀ j ∈ xs, 4 ≤ j ∧ j%2 = 0
def fill (n : Nat) (xs : List Nat) := (n-xs.sum) :: xs
theorem even_sum (xs : List Nat) (h : ∀ j ∈ xs, j%2 = 0) : xs.sum % 2 = 0 := by sorry
theorem realize (n : Nat) (cs : List Int) (even : n%2 = 0)
    (room : ∀ b, (blocks 4 b cs).sum + 4 + 2*cs.length ≤ n) :
    ∃ g h, valid n g ∧ valid n h ∧
      ∀ i (hi : i < cs.length), delta g h (4+2*i) = cs[i] := by sorry
end Coupon.Late
namespace Coupon
def Covers {V E : Type} (a b : V → E) (seen : E → Prop) :=
  ∀ v, seen (a v) ∨ seen (b v)
def UnseenMatching {V E : Type} (a b : V → E) (seen : E → Prop) :=
  ∀ v, ¬ (¬ seen (a v) ∧ ¬ seen (b v))
theorem cover_iff_matching {V E : Type} (a b : V → E) (seen : E → Prop) :
    Covers a b seen ↔ UnseenMatching a b seen := by sorry
end Coupon
