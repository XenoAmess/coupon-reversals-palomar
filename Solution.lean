module
public import Std
@[expose] public section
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
namespace Coupon
def slot (j : Nat) (side : Bool) : List Nat :=
  if side then [2*j, 2*j, 4*j+4] else [4*j, 2*j+2, 2*j+2]
theorem slot_size (j : Nat) (side : Bool) :
    (slot j side).length = 3 ∧ (slot j side).sum = 8*j+4 := by
  cases side <;> simp [slot] <;> omega
theorem slot_legal (j h : Nat) (side : Bool) (lo : h ≤ j) (minimum : 2 ≤ h) :
    ∀ r ∈ slot j side, 2*h ≤ r ∧ r % 2 = 0 ∧ 4 ≤ r := by
  cases side <;> simp [slot] <;> omega
def build (keys : List Nat) (side : Nat → Bool) :=
  keys.flatMap fun j => slot j (side j)
theorem build_size (keys : List Nat) (side : Nat → Bool) :
    (build keys side).length = 3*keys.length ∧
    (build keys side).sum = (keys.map fun j => 8*j+4).sum := by
  induction keys with
  | nil => simp [build]
  | cons j t ih =>
    simp only [build, List.flatMap_cons, List.length_append, List.sum_append,
      List.length_cons, List.map_cons, List.sum_cons, (slot_size j (side j)).1,
      (slot_size j (side j)).2] at *
    omega
open Lean.Grind Std
section Ordered
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
theorem log_error (a b z : R)
    (ha : 2*z-z*z ≤ 2*a) (ha' : a ≤ z)
    (hb : 0 ≤ b) (hb' : b ≤ z*z) :
    -(2*(z*z)) ≤ 2*a-b-2*z ∧ 2*a-b-2*z ≤ 0 := by
  grind only
theorem adjacent (x z f g : R)
    (hf : -(2*(z*z)) ≤ f-2*z ∧ f-2*z ≤ 0)
    (hg : -(2*(z*z)) ≤ g-2*(x*z) ∧ g-2*(x*z) ≤ 0) :
    -(2*(z*z)) ≤ (f-g)-2*(1-x)*z ∧ (f-g)-2*(1-x)*z ≤ 2*(z*z) := by
  grind only
def score (v : Nat → R) : List (Nat × Bool) → R
  | [] => 0
  | (i,s)::xs => (if s then v i else -(v i)) + score v xs
def budget (v : Nat → R) : List (Nat × Bool) → R
  | [] => 0
  | (i,_)::xs => v i + budget v xs
theorem sum_error (v w e : Nat → R) (xs : List (Nat × Bool))
    (err : ∀ i, -(e i) ≤ v i - w i ∧ v i - w i ≤ e i) :
    -(budget e xs) ≤ score v xs - score w xs ∧
    score v xs - score w xs ≤ budget e xs := by
  induction xs with
  | nil => simp only [score, budget]; grind only
  | cons p xs ih =>
    obtain ⟨i,s⟩ := p
    have hi := err i
    cases s <;> simp only [score, budget, Bool.false_eq_true, ite_false, ite_true] <;> grind only
theorem sum_wins (v w e : Nat → R) (xs : List (Nat × Bool))
    (err : ∀ i, -(e i) ≤ v i - w i ∧ v i - w i ≤ e i)
    (margin : budget e xs < score w xs) : 0 < score v xs := by
  have := (sum_error v w e xs err).1
  grind only
theorem minimum_gap (a b c δ : R) (win : δ ≤ a-b) (other : c ≤ b) :
    δ ≤ a-c := by grind only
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
    cycle y r = u^r + v^r := by
  induction r using Nat.strongRecOn with
  | ind r hyp =>
    match r with
    | 0 => simp only [cycle, Semiring.pow_zero]; grind only
    | 1 => simp only [cycle, Semiring.pow_one]; exact a.symm
    | n+2 =>
      rw [cycle, hyp n (by omega), hyp (n+1) (by omega)]
      have hu : u*u = y*(u+1) := by grind only
      have hv : v*v = y*(v+1) := by grind only
      simp only [Semiring.pow_succ]
      grind only
theorem paired (y u v : R) (a : u+v = y) (b : u*v = -y) (j r : Nat) :
    v^(j+j)*u^(r+(j+j)) + u^(j+j)*v^(r+(j+j)) =
      y^(j+j)*cycle y r := by
  have key : u^(j+j)*v^(j+j) = y^(j+j) := by
    rw [← CommSemiring.mul_pow, b]
    have neg : (-y)^j * (-y)^j = y^j * y^j := by
      rw [← CommSemiring.mul_pow, ← CommSemiring.mul_pow, show -y * -y = y*y by grind only]
    rw [Semiring.pow_add, Semiring.pow_add, neg]
  rw [trace y u v a b r, Semiring.pow_add u r, Semiring.pow_add v r, ← key]
  grind only
theorem midpoint (y u v : R) (b : u*v = -y) (j : Nat) :
    u^(j+j)*v^(j+j) = y^(j+j) := by
  rw [← CommSemiring.mul_pow, b, Semiring.pow_add, Semiring.pow_add,
      ← CommSemiring.mul_pow, ← CommSemiring.mul_pow, show -y * -y = y*y by grind only]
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
  | nil => simp only [coverProduct, pairs, termSum, Semiring.pow_zero]; grind only
  | cons r rs ih =>
    rw [coverProduct, trace y u v a b r, ih, pairs, sum_append]
    rw [term_map _ _ (u^r) (by intro p; cases p; simp only [Semiring.pow_add]; grind only)]
    rw [term_map _ _ (v^r) (by intro p; cases p; simp only [Semiring.pow_add]; grind only)]
    grind only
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
    coeff r k ≤ coeff (r+1) (k+1) := by
  cases r with
  | zero => omega
  | succ r => rw [coeff]; omega
theorem four (r k : Nat) :
    trimmed r k ≤ trimmed (r+4) (k+4) := by
  unfold trimmed
  rw [ite_eq_right (show r+4 ≠ 0 by omega)]
  by_cases h : r = 0
  · subst r
    rw [ite_eq_left rfl]
    by_cases z : k = 0
    · subst k; decide
    · rw [ite_eq_right z]; exact Nat.zero_le _
  · rw [ite_eq_right h]
    have s0 := coeff_shift r k (by omega)
    have s1 := coeff_shift (r+1) (k+1) (by omega)
    have s2 := coeff_shift (r+2) (k+2) (by omega)
    have s3 := coeff_shift (r+3) (k+3) (by omega)
    exact Nat.le_trans s0 (Nat.le_trans s1 (Nat.le_trans s2 s3))
theorem dominate (r k : Nat) :
    (if k < 4 then 0 else trimmed r (k-4)) ≤ trimmed (r+4) k := by
  split
  · exact Nat.zero_le _
  · simpa only [show k-4+4 = k by omega] using four r (k-4)
theorem remainder (n r : Nat) (hn : 12 ≤ n) (hr : r ≤ (n-8)/6) (even : n%2 = 0) :
    4 + (n-4) = n ∧ 8 ≤ n-4 ∧ (n-4)%2 = 0 ∧
    6*r + (n-6*r) = n ∧ 8 ≤ n-6*r ∧ (n-6*r)%2 = 0 := by
  omega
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
def delta (g h : List Nat) (j : Nat) : Int := (g.count j : Int) - h.count j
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
def blocks (k : Nat) (side : Bool) : List Int → List Nat
  | [] => []
  | c :: cs => List.replicate (if side then c.toNat else (-c).toNat) k ++
      blocks (k+2) side cs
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
def valid (n : Nat) (xs : List Nat) :=
  xs.sum = n ∧ ∀ j ∈ xs, 4 ≤ j ∧ j%2 = 0
def fill (n : Nat) (xs : List Nat) := (n-xs.sum) :: xs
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
namespace Coupon
def Covers {V E : Type} (a b : V → E) (seen : E → Prop) :=
  ∀ v, seen (a v) ∨ seen (b v)
def UnseenMatching {V E : Type} (a b : V → E) (seen : E → Prop) :=
  ∀ v, ¬ (¬ seen (a v) ∧ ¬ seen (b v))
theorem cover_iff_matching {V E : Type} (a b : V → E) (seen : E → Prop) :
    Covers a b seen ↔ UnseenMatching a b seen := by
  constructor
  · intro h v hn
    exact (h v).elim hn.1 hn.2
  · intro h v
    by_cases ha : seen (a v)
    · exact Or.inl ha
    · exact Or.inr (Classical.byContradiction fun hb => h v ⟨ha, hb⟩)
end Coupon
