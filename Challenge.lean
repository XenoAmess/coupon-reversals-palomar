module
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section
namespace Coupon
def Sign (s : Bool) (x : Int) : Prop := if s then 0 < x else x < 0
def Alt (f : Nat → Int) : Nat → Bool → Nat → Prop
  | 0, _, _ => True
  | r+1, s, lo => ∃ i, lo ≤ i ∧ Sign s (f i) ∧ Alt f r (!s) (i+1)
def Local (f g : Nat → Int) :=
  ∀ i s, Sign s (g i) → ∃ j, j ≤ i ∧ i ≤ j+1 ∧ Sign s (f j)
def step (b : Nat → Int) (i : Nat) : Int :=
  (i : Int) * b i + ((i+1 : Nat) : Int) * b (i+1)
def row (b : Nat → Int) : Nat → Nat → Int
  | 0 => b
  | d+1 => step (row b d)
def output (b : Nat → Int) (i : Nat) : Int := row b i 0
def frontier (b : Nat → Int) (d i : Nat) : Int :=
  if i < d then output b i else row b d (i-d)
def dot (a b : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => dot a b n + a n * b n
def advance (a : Nat → Int) (j : Nat) : Int :=
  (j : Int) * (a j + a (j-1))
def onto : Nat → Nat → Int
  | 0 => fun k => if k = 0 then 1 else 0
  | d+1 => advance (onto d)
end Coupon
namespace Coupon.Example
def G : List Nat := [4,4,10,10,12,12,12,12,20,32,36]
def H : List Nat := [6,6,6,6,8,16,16,18,18,24,40]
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
end Coupon.Example
namespace Coupon.Example
open Coupon
def base (g : List Nat) := List.replicate 82 0 ++ (matching g).reverse
def atIndex (xs : List Nat) (i : Nat) : Int :=
  (xs[i]?.getD 0 : Nat)
def coeffDiff (i : Nat) := atIndex (base G) i - atIndex (base H) i
def pattern (i : Nat) (x : Int) :=
  (x < 0 → (i = 83 ∨ (86 ≤ i ∧ i ≤ 92))) ∧
  (0 < x → (84 ≤ i ∧ i ≤ 85) ∨ (93 ≤ i ∧ i ≤ 160))
instance (i : Nat) (x : Int) : Decidable (pattern i x) := by unfold pattern; infer_instance
end Coupon.Example
namespace Coupon.CycleCount
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)
def valid (l r : Bool) : List Bool → Bool
  | [] => !(l && r)
  | b :: w => !(l && b) && valid b r w
def cyclic : List Bool → Bool
  | [] => true
  | b :: w => valid b b w
def count (l r : Bool) (n k : Nat) : Nat :=
  (words n).countP fun w => valid l r w && (w.count true == k)
def coeff (n k : Nat) : Nat :=
  (words n).countP fun w => cyclic w && (w.count true == k)
def matchings (n k : Nat) : List (List Bool) :=
  (words n).filter fun w => cyclic w && (w.count true == k)
def path (n k : Nat) := count false false n k
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n (k+1) + binom n k
def entry (p : List Nat) (i : Nat) := p[i]?.getD 0
end Coupon.CycleCount
namespace Coupon.Words
def words (A : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | d+1 => A.flatMap (fun x => (words A d).map (x :: ·))
def seen (w : List Nat) : Nat → Prop := fun x => x ∈ w
def total {α : Type} (L : List α) (f : α → Int) : Int := (L.map f).sum
noncomputable def flag (P : Prop) : Int := by
  classical
  exact if P then 1 else 0
noncomputable def count {α : Type} (L : List α) (p : α → Prop) : Nat := by
  classical
  exact (L.filter (fun x => decide (p x))).length
def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: A => subsets A ++ (subsets A).map (x :: ·)
def picked (A w : List Nat) := A.filter (fun x => decide (x ∈ w))
noncomputable def successes (A : List Nat) (ok : (Nat → Prop) → Prop) (d : Nat) : Nat :=
  count (words A d) (fun w => ok (seen w))
noncomputable def feasible (A : List Nat) (ok : (Nat → Prop) → Prop) (k : Nat) : Nat :=
  count (subsets A) (fun S => S.length = k ∧ ok (seen S))
def complement (A S : List Nat) := A.filter (fun x => decide (x ∉ S))
def covered {V : Type} (a b : V → Nat) (P : Nat → Prop) : Prop :=
  ∀ v, P (a v) ∨ P (b v)
def matching {V : Type} (a b : V → Nat) (M : List Nat) : Prop :=
  ∀ v, ¬(a v ∈ M ∧ b v ∈ M)
noncomputable def matchings {V : Type} (A : List Nat) (a b : V → Nat) (j : Nat) : Nat :=
  count (subsets A) (fun M => M.length = j ∧ matching a b M)
end Coupon.Words
namespace Coupon.Words
def mask (A S : List Nat) : List Bool := A.map fun x => decide (x ∈ S)
end Coupon.Words
namespace Coupon.Unions
open CycleCount
def ok : List Nat → List Bool → Prop
  | [], w => w = []
  | n :: g, w => n ≤ w.length ∧ cyclic (w.take n) = true ∧ ok g (w.drop n)
def block (P Q : List (List Bool)) :=
  P.flatMap (fun u => Q.map (u ++ ·))
def split (n : Nat) (R : Nat → List (List Bool)) (j : Nat) : Nat → List (List Bool)
  | 0 => block (matchings n 0) (R j)
  | k+1 => block (matchings n (k+1)) (R j) ++ split n R (j+1) k
def masks : List Nat → Nat → List (List Bool)
  | [], 0 => [[]]
  | [], _+1 => []
  | n::g, k => split n (masks g) 0 k
def admissible (g : List Nat) : Prop := ∀ n ∈ g, n % 2 = 0 ∧ 4 ≤ n
def supports (g : List Nat) : List Nat :=
  List.replicate (g.sum/2) 0 ++ (Example.matching g).reverse
def following : List Nat → Nat → Nat
  | [], i => i
  | n::g, i => if i < n then (i+1) % n else n + following g (i-n)
def left (g : List Nat) (v : Fin g.sum) : Nat := v.val
def right (g : List Nat) (v : Fin g.sum) : Nat := following g v.val
noncomputable def successes (g : List Nat) (d : Nat) : Nat :=
  Words.successes (List.range g.sum) (Words.covered (left g) (right g)) d
def incident (g : List Nat) (x : Nat) (v : Fin g.sum) : Prop :=
  left g v = x ∨ right g v = x
end Coupon.Unions
namespace Coupon.DrawExample
open Example Unions
def alphabet := List.range 164
noncomputable def diff (d : Nat) : Int := (successes G d : Int) - successes H d
def lower (b : Nat → Int) (m : Int) (i : Nat) : Int :=
  m * b i - (if i = 83 then 1 else 0)
end Coupon.DrawExample
namespace Coupon.GraphVariation
open Unions
noncomputable def m (g : List Nat) (j : Nat) : Nat :=
  Words.matchings (List.range g.sum) (left g) (right g) j
noncomputable def matchDiff (g h : List Nat) (j : Nat) : Int := (m g j : Int) - m h j
noncomputable def drawDiff (g h : List Nat) (d : Nat) : Int :=
  (successes g d : Int) - successes h d
def factorial : Nat → Nat
  | 0 => 1
  | i+1 => (i+1) * factorial i
def stirling : Nat → Nat → Nat
  | 0, i => if i = 0 then 1 else 0
  | _+1, 0 => 0
  | d+1, i+1 => (i+1) * stirling d (i+1) + stirling d i
def reversedDiff (g h : List Nat) (i : Nat) : Int :=
  ((supports g)[i]?.getD 0 : Int) - (supports h)[i]?.getD 0
def denominator (g : List Nat) (d : Nat) : Nat := (Words.words (List.range g.sum) d).length
noncomputable def cross (g h : List Nat) (d : Nat) : Int :=
  ((successes g d * denominator h d : Nat) : Int) -
  ((successes h d * denominator g d : Nat) : Int)
def atLeast (f : Nat → Int) (r : Nat) : Prop := r = 0 ∨ ∃ s, Alt f (r+1) s 0
def changeCount (f : Nat → Int) (r : Nat) : Prop :=
  atLeast f r ∧ ∀ q, atLeast f q → q ≤ r
end Coupon.GraphVariation
namespace Coupon.LogSwitch
open Real Finset
noncomputable section
def F (u v : ℝ) (G : List ℕ) : ℝ :=
  (G.map fun l => u^l + v^l).prod
def A (j : ℕ) : List ℕ := [2*j, 2*j, 2*(2*(j+1))]
def B (j : ℕ) : List ℕ := [2*(2*j), 2*(j+1), 2*(j+1)]
def f (w : ℝ) : ℝ := 2 * log (1+w) - log (1+w^2)
theorem log_remainder {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ w - log (1+w) ∧ w - log (1+w) ≤ w^2/2 := by sorry
theorem f_error {w : ℝ} (hw : 0 ≤ w) :
    |f w - 2*w| ≤ 2*w^2 := by sorry
theorem adjacent_error {x : ℝ} (hx : 0 < x) (hx' : x < 1) (j : ℕ) :
    |f (x^j) - f (x^(j+1)) - 2*(1-x)*x^j| ≤ 4*x^(2*j) := by sorry
variable {u v x : ℝ}
theorem even_factor (hu : 0 < u) (hx : x = (v/u)^2) (i : ℕ) :
    u^(2*i) + v^(2*i) = u^(2*i) * (1+x^i) := by sorry
theorem even_pos (hu : 0 < u) (v : ℝ) (i : ℕ) :
    0 < u^(2*i) + v^(2*i) := by sorry
theorem even_log (hu : 0 < u) (hx : x = (v/u)^2) (i : ℕ) :
    log (u^(2*i) + v^(2*i)) = (2:ℝ)*i*log u + log (1+x^i) := by sorry
theorem pos_A (hu : 0 < u) (v : ℝ) (j : ℕ) : 0 < F u v (A j) := by sorry
theorem pos_B (hu : 0 < u) (v : ℝ) (j : ℕ) : 0 < F u v (B j) := by sorry
theorem triple_log (hu : 0 < u) (hx : x = (v/u)^2) (a b c : ℕ) :
    log (F u v [2*a,2*b,2*c]) =
      2*((a:ℝ)+b+c)*log u + log (1+x^a) + log (1+x^b) + log (1+x^c) := by sorry
theorem slot_identity (hu : 0 < u) (hx : x = (v/u)^2) (j : ℕ) :
    log (F u v (A j) / F u v (B j)) = f (x^j) - f (x^(j+1)) := by sorry
theorem slot_error (hu : 0 < u) (hx : x = (v/u)^2) (hp : 0 < x) (hl : x < 1) (j : ℕ) :
    |log (F u v (A j) / F u v (B j)) - 2*(1-x)*x^j| ≤ 4*x^(2*j) := by sorry
def Legal (h : ℕ) (G : List ℕ) : Prop := ∀ j ∈ G, 2*h ≤ j ∧ j % 2 = 0
theorem legal_append {G H : List ℕ} {h : ℕ} (p : Legal h G) (q : Legal h H) :
    Legal h (G ++ H) := by sorry
def copies (G : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => copies G n ++ G
theorem legal_copies {G : List ℕ} {h : ℕ} (p : Legal h G) (n : ℕ) :
    Legal h (copies G n) := by sorry
theorem sizes_copies (G : List ℕ) (n : ℕ) :
    (copies G n).sum = G.sum * n ∧ (copies G n).length = G.length * n := by sorry
theorem F_append (u v : ℝ) (G H : List ℕ) :
    F u v (G ++ H) = F u v G * F u v H := by sorry
theorem F_copies (u v : ℝ) (G : List ℕ) (n : ℕ) :
    F u v (copies G n) = (F u v G)^n := by sorry
variable {σ : Type} [Fintype σ] [Nonempty σ] (a : σ → ℕ → ℤ)
def low (i : ℕ) : ℤ :=
  (univ.image fun s => a s i).min' (univ_nonempty.image _)
def high (i : ℕ) : ℤ :=
  (univ.image fun s => a s i).max' (univ_nonempty.image _)
theorem between (s : σ) (i : ℕ) : low a i ≤ a s i ∧ a s i ≤ high a i := by sorry
def width (i : ℕ) := (high a i - low a i).toNat
def nA (s : σ) (i : ℕ) := (a s i - low a i).toNat
def nB (s : σ) (i : ℕ) := (high a i - a s i).toNat
theorem counts (s : σ) (i : ℕ) : nA a s i + nB a s i = width a i := by sorry
theorem cast_count {p q : ℤ} (h : q ≤ p) :
    ((p-q).toNat : ℝ) = (p : ℝ) - q := by sorry
def slots (K : ℕ) (s : σ) (i : ℕ) : List ℕ :=
  copies (A (K+i)) (nA a s i) ++ copies (B (K+i)) (nB a s i)
theorem slots_legal {K h : ℕ} (hk : h ≤ K) (s : σ) (i : ℕ) :
    Legal h (slots a K s i) := by sorry
theorem slots_sizes (K : ℕ) (s : σ) (i : ℕ) :
    (slots a K s i).sum = (8*(K+i)+4) * width a i ∧
    (slots a K s i).length = 3 * width a i := by sorry
theorem slots_F (K : ℕ) (s : σ) (i : ℕ) :
    F u v (slots a K s i) =
      (F u v (A (K+i)))^(nA a s i) * (F u v (B (K+i)))^(nB a s i) := by sorry
theorem slots_pos (hu : 0 < u) (v : ℝ) (K : ℕ) (s : σ) (i : ℕ) :
    0 < F u v (slots a K s i) := by sorry
theorem slots_log (hu : 0 < u) (v : ℝ) (K : ℕ) (s : σ) (i : ℕ) :
    log (F u v (slots a K s i)) =
      ((a s i : ℝ) - low a i) * log (F u v (A (K+i))) +
      ((high a i : ℝ) - a s i) * log (F u v (B (K+i))) := by sorry
theorem slots_diff (hu : 0 < u) (v : ℝ) (K : ℕ) (s l : σ) (i : ℕ) :
    log (F u v (slots a K s i)) - log (F u v (slots a K l i)) =
      ((a s i : ℝ) - a l i) * log (F u v (A (K+i)) / F u v (B (K+i))) := by sorry
def graph (K : ℕ) (s : σ) : ℕ → List ℕ
  | 0 => []
  | m+1 => graph K s m ++ slots a K s m
theorem graph_legal {K h : ℕ} (hk : h ≤ K) (s : σ) (m : ℕ) :
    Legal h (graph a K s m) := by sorry
theorem graph_sizes (K : ℕ) (s : σ) (m : ℕ) :
    (graph a K s m).sum = ∑ i ∈ range m, (8*(K+i)+4) * width a i ∧
    (graph a K s m).length = 3 * ∑ i ∈ range m, width a i := by sorry
theorem graph_pos (hu : 0 < u) (v : ℝ) (K : ℕ) (s : σ) (m : ℕ) :
    0 < F u v (graph a K s m) := by sorry
theorem graph_log (hu : 0 < u) (v : ℝ) (K : ℕ) (s l : σ) (m : ℕ) :
    log (F u v (graph a K s m) / F u v (graph a K l m)) =
      ∑ i ∈ range m, ((a s i : ℝ) - a l i) * log (F u v (A (K+i)) / F u v (B (K+i))) := by sorry
def poly (s : σ) (m : ℕ) (x : ℝ) := ∑ i ∈ range m, (a s i : ℝ) * x^i
def distance (s l : σ) (m : ℕ) := ∑ i ∈ range m, |(a s i : ℝ) - a l i|
theorem graph_error (hu : 0 < u) (hx : x = (v/u)^2) (hp : 0 < x) (hl : x < 1)
    (K : ℕ) (s l : σ) (m : ℕ) :
    |log (F u v (graph a K s m) / F u v (graph a K l m)) -
      2*(1-x)*x^K*(poly a s m x - poly a l m x)| ≤ 4*x^(2*K) * distance a s l m := by sorry
def U (y : ℝ) := (y + √(y^2 + 4*y))/2
def V (y : ℝ) := (y - √(y^2 + 4*y))/2
def X (y : ℝ) := (V y / U y)^2
theorem root_bounds {y : ℝ} (hy : 0 < y) :
    0 < U y ∧ V y < 0 ∧ 0 < X y ∧ X y < 1 := by sorry
theorem root_relations {y : ℝ} (hy : 0 < y) :
    U y + V y = y ∧ U y * V y = -y ∧ y = (1 - √(X y))^2 / √(X y) := by sorry
theorem lemma5 (K h r : ℕ) (hk : h ≤ K) :
    ∃ G : σ → List ℕ, (∀ s, Legal h (G s) ∧
      (G s).sum = ∑ i ∈ range (r+1), (8*(K+i)+4) * width a i ∧
      (G s).length = 3 * ∑ i ∈ range (r+1), width a i) ∧
    ∀ y : ℝ, 0 < y → ∀ s l : σ,
      |log (F (U y) (V y) (G s) / F (U y) (V y) (G l)) -
        2*(1-X y)*X y^K*(poly a s (r+1) (X y) - poly a l (r+1) (X y))| ≤
          4*X y^(2*K) * distance a s l (r+1) := by sorry
def transfer (y : ℝ) : ℕ → Bool → Bool → ℝ
  | 0, b, c => if b = c then 1 else 0
  | n+1, b, c => y * transfer y n false c + (if b then 0 else 1) * transfer y n true c
def trace (y : ℝ) (n : ℕ) := transfer y n false false + transfer y n true true
theorem transfer_step (y : ℝ) (n : ℕ) (b c : Bool) :
    transfer y (n+2) b c = y * (transfer y (n+1) b c + transfer y n b c) := by sorry
theorem trace_step (y : ℝ) (n : ℕ) :
    trace y (n+2) = y * (trace y (n+1) + trace y n) := by sorry
theorem trace_roots {y : ℝ} (hy : 0 < y) (n : ℕ) :
    trace y n = U y^n + V y^n := by sorry
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)
theorem words_mem (n : ℕ) (w : List Bool) : w ∈ words n ↔ w.length = n := by sorry
theorem words_nodup (n : ℕ) : (words n).Nodup := by sorry
def valid (b c : Bool) : List Bool → Bool
  | [] => !(b && c)
  | d::w => !(b && d) && valid d c w
def cyclic : List Bool → Bool
  | [] => true
  | b :: w => valid b b w
theorem valid_iff (l r : Bool) (w : List Bool) :
    valid l r w = true ↔
      ∀ i, i ≤ w.length → ¬ ((l::w)[i]? = some true ∧ (w ++ [r])[i]? = some true) := by sorry
theorem next_bit (b : Bool) (w : List Bool) (i : Nat) (hi : i < (b::w).length) :
    (w ++ [b])[i]? = (b::w)[(i+1) % (b::w).length]? := by sorry
theorem cyclic_iff (w : List Bool) :
    cyclic w = true ↔
      ∀ i, i < w.length → ¬ (w[i]? = some true ∧ w[(i+1) % w.length]? = some true) := by sorry
def weight (y : ℝ) (b c : Bool) (w : List Bool) : ℝ :=
  if valid b c w then y^(w.count false) else 0
def interval (y : ℝ) (n : ℕ) (b c : Bool) : ℝ :=
  ((words n).map (weight y b c)).sum
theorem weight_false (y : ℝ) (b c : Bool) :
    weight y b c ∘ (false :: ·) = fun w => y * weight y false c w := by sorry
theorem weight_true (y : ℝ) (b c : Bool) :
    weight y b c ∘ (true :: ·) = fun w => (if b then 0 else 1) * weight y true c w := by sorry
theorem interval_step (y : ℝ) (n : ℕ) (b c : Bool) :
    interval y (n+1) b c =
      y * interval y n false c + (if b then 0 else 1) * interval y n true c := by sorry
theorem transfer_interval (y : ℝ) (n : ℕ) (b c : Bool) :
    transfer y (n+1) b c = (if c then 1 else y) * interval y n b c := by sorry
def cycle (y : ℝ) : ℕ → ℝ
  | 0 => 2
  | n+1 => y * interval y n false false + interval y n true true
def cyclicWeight (y : ℝ) (w : List Bool) : ℝ :=
  if cyclic w then y^(w.count false) else 0
theorem cycle_sum (y : ℝ) (n : ℕ) :
    cycle y (n+1) = ((words (n+1)).map (cyclicWeight y)).sum := by sorry
theorem cycle_trace (y : ℝ) (n : ℕ) : cycle y n = trace y n := by sorry
def coverProduct (y : ℝ) (G : List ℕ) : ℝ := (G.map (cycle y)).prod
theorem cover_eq_F {y : ℝ} (hy : 0 < y) (G : List ℕ) :
    coverProduct y G = F (U y) (V y) G := by sorry
theorem switch {t : ℝ} (ht : 0 < t) (j : ℕ) :
    let y := exp t - 1
    let x := X y
    let D := log (coverProduct y (A j) / coverProduct y (B j))
    (A j).sum = 8*j+4 ∧ (B j).sum = 8*j+4 ∧
    (A j).length = 3 ∧ (B j).length = 3 ∧
    D = f (x^j) - f (x^(j+1)) ∧ |D - 2*(1-x)*x^j| ≤ 4*x^(2*j) := by sorry
def coeff (z : σ → List ℤ) (s : σ) (i : ℕ) := (z s)[i]?.getD 0
def columns (z : σ → List ℤ) := univ.sup fun s => (z s).length
def evalList (w : List ℤ) (x : ℝ) :=
  ∑ i ∈ range w.length, ((w[i]?.getD 0 : ℤ) : ℝ) * x^i
omit [Nonempty σ] in
theorem eval_padded (z : σ → List ℤ) (s : σ) (x : ℝ) :
    evalList (z s) x = poly (coeff z) s (columns z) x := by sorry
theorem lemma5_lists (z : σ → List ℤ) (K h : ℕ) (hmin : 2 ≤ h) (hk : h ≤ K) :
    ∃ G : σ → List ℕ,
    (∀ s, (∀ j ∈ G s, 2*h ≤ j ∧ j % 2 = 0 ∧ 4 ≤ j) ∧
      (G s).sum = ∑ i ∈ range (columns z), (8*(K+i)+4) * width (coeff z) i ∧
      (G s).length = 3 * ∑ i ∈ range (columns z), width (coeff z) i) ∧
    ∀ t : ℝ, 0 < t →
      let y := exp t - 1
      let x := X y
      (∀ s, 0 < coverProduct y (G s)) ∧
      ∀ s l : σ,
       |log (coverProduct y (G s) / coverProduct y (G l)) -
         2*(1-x)*x^K*(evalList (z s) x - evalList (z l) x)| ≤
           4*x^(2*K) * ∑ i ∈ range (columns z), |(coeff z s i : ℝ) - coeff z l i| := by sorry
end
end Coupon.LogSwitch
namespace Coupon.WordSeries
open Finset Real
noncomputable section
def diff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, a => f a
  | k+1, f, a => diff k f (a+1) - diff k f a
theorem diff_coord (f : ℕ → ℝ) (k a : ℕ) :
    diff (k+1) (fun b => (b:ℝ)*f b) a =
      (a:ℝ) * diff (k+1) f a + (k+1 : ℝ) * diff k f (a+1) := by sorry
theorem diff_one (k a : ℕ) : diff k (fun _ => 1) a = if k = 0 then 1 else 0 := by sorry
def stirling : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _+1, 0 => 0
  | d+1, k+1 => (k+1) * stirling d (k+1) + stirling d k
theorem diff_pow (d k : ℕ) : diff k (fun b => (b:ℝ)^d) 0 =
    (k.factorial : ℝ) * (stirling d k : ℝ) := by sorry
theorem diff_hasSum (k a : ℕ) (t : ℝ) :
    HasSum (fun d : ℕ => diff k (fun b => (b:ℝ)^d) a * t^d / d.factorial)
      (exp ((a:ℝ)*t) * (exp t - 1)^k) := by sorry
theorem onto_hasSum (k : ℕ) (t : ℝ) :
    HasSum (fun d : ℕ => (k.factorial:ℝ) * (stirling d k : ℝ) * t^d / d.factorial)
      ((exp t - 1)^k) := by sorry
def CountLaw (n r : ℕ) (m W : ℕ → ℕ) : Prop :=
  ∀ d, W d = ((List.range (r+1)).map
    (fun j => m j * (n-j).factorial * stirling d (n-j))).sum
def Q (n r : ℕ) (m : ℕ → ℕ) (y : ℝ) :=
  ∑ j ∈ range (r+1), (m j:ℝ) * y^(n-j)
def probability (n : ℕ) (W : ℕ → ℕ) (d : ℕ) := (W d:ℝ) / (n:ℝ)^d
variable {n r : ℕ} {m W : ℕ → ℕ}
theorem law_real (law : CountLaw n r m W) (d : ℕ) :
    (W d:ℝ) = ∑ j ∈ range (r+1), (m j:ℝ) * (n-j).factorial * stirling d (n-j) := by sorry
theorem count_hasSum (law : CountLaw n r m W) (t : ℝ) :
    HasSum (fun d : ℕ => (W d:ℝ) * t^d / d.factorial) (Q n r m (exp t - 1)) := by sorry
theorem probability_hasSum (hn : 0 < n) (law : CountLaw n r m W) (t : ℝ) :
    HasSum (fun d : ℕ => (n:ℝ)^d * probability n W d * t^d / d.factorial)
      (Q n r m (exp t - 1)) := by sorry
def atom (p : ℝ) (A M : List ℕ) : ℝ :=
  (A.map fun i => if i ∈ M then 1-p else p).prod
theorem atom_formula (p : ℝ) (A M : List ℕ)
    (hm : A.filter (fun i => decide (i ∈ M)) = M) :
    atom p A M = p^(A.length-M.length) * (1-p)^M.length := by sorry
def event (p : ℝ) (A : List ℕ) (L : List (List ℕ)) :=
  (L.map fun M => atom p A M).sum
def hist (L : List (List ℕ)) (j : ℕ) :=
  (L.filter fun M => decide (M.length = j)).length
theorem hist_cons (L : List (List ℕ)) (M : List ℕ) (j : ℕ) :
    (hist (M::L) j : ℝ) = (if M.length = j then 1 else 0) + (hist L j : ℝ) := by sorry
theorem by_size (L : List (List ℕ)) (w : ℕ → ℝ)
    (bound : ∀ M ∈ L, M.length ≤ r) :
    (L.map fun M => w M.length).sum = ∑ j ∈ range (r+1), (hist L j:ℝ) * w j := by sorry
theorem group_atoms (A : List ℕ) (L : List (List ℕ)) (p : ℝ)
    (hm : ∀ M ∈ L, A.filter (fun i => decide (i ∈ M)) = M)
    (bound : ∀ M ∈ L, M.length ≤ r) :
    event p A L = ∑ j ∈ range (r+1),
      (hist L j:ℝ) * (p^(A.length-j) * (1-p)^j) := by sorry
theorem cutoff_length (L : List (List ℕ)) (cut : ∀ j, r < j → hist L j = 0)
    (M : List ℕ) (hM : M ∈ L) : M.length ≤ r := by sorry
theorem exp_atom (t : ℝ) (j : ℕ) (hj : j ≤ n) :
    (1-exp (-t))^(n-j) * (1-(1-exp (-t)))^j =
      exp (-(n:ℝ)*t) * (exp t - 1)^(n-j) := by sorry
theorem keep_range {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1-exp (-t) ∧ 1-exp (-t) ≤ 1 := by sorry
theorem event_formula (A : List ℕ) (L : List (List ℕ))
    (hm : ∀ M ∈ L, A.filter (fun i => decide (i ∈ M)) = M)
    (counts : ∀ j, hist L j = m j) (cut : ∀ j, r < j → m j = 0)
    (hr : r ≤ A.length) (t : ℝ) :
    event (1-exp (-t)) A L = exp (-(A.length:ℝ)*t) * Q A.length r m (exp t - 1) := by sorry
theorem Q_by_support (n : ℕ) (L : List (List ℕ)) (counts : ∀ j, hist L j = m j)
    (cut : ∀ j, r < j → m j = 0) (y : ℝ) :
    Q n r m y = (L.map fun M => y^(n-M.length)).sum := by sorry
theorem atom_nonneg {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (A M : List ℕ) :
    0 ≤ atom p A M := by sorry
theorem event_total (sets : List ℕ → List (List ℕ))
    (base : sets [] = [[]])
    (step : ∀ x A, sets (x::A) = sets A ++ (sets A).map (x :: ·))
    (sub : ∀ A M, M ∈ sets A → M.Sublist A)
    (A : List ℕ) (ha : A.Nodup) (p : ℝ) :
    event p A (sets A) = 1 := by sorry
end
end Coupon.WordSeries
namespace Coupon.WordBridgeTest
open WordSeries Unions Real
noncomputable section
theorem factorial_eq (k : ℕ) : GraphVariation.factorial k = k.factorial := by sorry
theorem stirling_eq (d k : ℕ) :
    GraphVariation.stirling d k = WordSeries.stirling d k := by sorry
theorem count_law (g : List ℕ) (hg : admissible g) :
    CountLaw g.sum (g.sum/2) (GraphVariation.m g) (successes g) := by sorry
theorem graph_series (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum) (t : ℝ) :
    HasSum (fun d : ℕ => (g.sum:ℝ)^d *
      ((successes g d:ℝ) / GraphVariation.denominator g d) * t^d / d.factorial)
      (Q g.sum (g.sum/2) (GraphVariation.m g) (exp t - 1)) := by sorry
def good (g : List ℕ) : List (List ℕ) := by
  classical
  let A := List.range g.sum
  exact (Words.subsets A).filter (fun M =>
    decide (Words.covered (left g) (right g) (Words.seen (Words.complement A M))))
theorem good_mem (g M : List ℕ) : M ∈ good g ↔
    M.Sublist (List.range g.sum) ∧ Words.matching (left g) (right g) M := by sorry
theorem good_nodup (g : List ℕ) : (good g).Nodup := by sorry
theorem hist_good (g : List ℕ) (j : ℕ) : hist (good g) j = GraphVariation.m g j := by sorry
theorem full_event (g : List ℕ) (p : ℝ) :
    event p (List.range g.sum) (Words.subsets (List.range g.sum)) = 1 := by sorry
theorem graph_retention (g : List ℕ) (hg : admissible g) (t : ℝ) (ht : 0 ≤ t) :
    let p := 1-exp (-t)
    0 ≤ p ∧ p ≤ 1 ∧
    event p (List.range g.sum) (good g) =
      exp (-(g.sum:ℝ)*t) * Q g.sum (g.sum/2) (GraphVariation.m g) (exp t - 1) := by sorry
def wt (g : List ℕ) (y : ℝ) (w : List Bool) : ℝ := by
  classical
  exact if ok g w then y^(w.count false) else 0
theorem count_bits (w : List Bool) : w.count false + w.count true = w.length := by sorry
open scoped Classical in
theorem wt_mask (g : List ℕ) (y : ℝ) (M : List ℕ)
    (hm : M ∈ Words.subsets (List.range g.sum)) :
    wt g y (Words.mask (List.range g.sum) M) =
      (if Words.covered (left g) (right g)
        (Words.seen (Words.complement (List.range g.sum) M)) then y^(g.sum-M.length) else 0) := by sorry
theorem Q_masks (g : List ℕ) (hg : admissible g) (y : ℝ) :
    Q g.sum (g.sum/2) (GraphVariation.m g) y =
      ((CycleCount.words g.sum).map (wt g y)).sum := by sorry
theorem same_valid (a b : Bool) (w : List Bool) :
    CycleCount.valid a b w = LogSwitch.valid a b w := by sorry
theorem same_cyclic (w : List Bool) :
    CycleCount.cyclic w = LogSwitch.cyclic w := by sorry
theorem same_words (n : ℕ) :
    CycleCount.words n = LogSwitch.words n := by sorry
theorem wt_append (g : List ℕ) (y : ℝ) (u v : List Bool) :
    wt (u.length::g) y (u++v) =
      LogSwitch.cyclicWeight y u * wt g y v := by sorry
theorem map_block (b : Bool) (P R : List (List Bool)) :
    block (P.map (b :: ·)) R = (block P R).map (b :: ·) := by sorry
theorem words_block (n m : ℕ) :
    CycleCount.words (n+m) = block (CycleCount.words n) (CycleCount.words m) := by sorry
theorem block_sum (g : List ℕ) (y : ℝ) (n : ℕ) (P R : List (List Bool))
    (size : ∀ u ∈ P, u.length = n) :
    ((block P R).map (wt (n::g) y)).sum =
      (P.map (LogSwitch.cyclicWeight y)).sum * (R.map (wt g y)).sum := by sorry
theorem masks_product (g : List ℕ) (hg : admissible g) (y : ℝ) :
    ((CycleCount.words g.sum).map (wt g y)).sum = LogSwitch.coverProduct y g := by sorry
theorem Q_product (g : List ℕ) (hg : admissible g) (y : ℝ) :
    Q g.sum (g.sum/2) (GraphVariation.m g) y = LogSwitch.coverProduct y g := by sorry
theorem union_product (g h : List ℕ) (hg : admissible g) (hh : admissible h) (y : ℝ) :
    Q (g++h).sum ((g++h).sum/2) (GraphVariation.m (g++h)) y =
      Q g.sum (g.sum/2) (GraphVariation.m g) y * Q h.sum (h.sum/2) (GraphVariation.m h) y := by sorry
theorem graph_series_product (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum) (t : ℝ) :
    HasSum (fun d : ℕ => (g.sum:ℝ)^d *
      ((successes g d:ℝ) / GraphVariation.denominator g d) * t^d / d.factorial)
      (LogSwitch.coverProduct (exp t - 1) g) := by sorry
theorem graph_retention_product (g : List ℕ) (hg : admissible g) (t : ℝ) (ht : 0 ≤ t) :
    event (1-exp (-t)) (List.range g.sum) (good g) =
      exp (-(g.sum:ℝ)*t) * LogSwitch.coverProduct (exp t - 1) g := by sorry
end
end Coupon.WordBridgeTest
namespace Coupon.SmallProbability
open Real LogSwitch Unions
noncomputable section
theorem log_step (x : ℝ) (hx : 0 < x) :
    1 ≤ (x + 1/2) * (log (x+1) - log x) := by sorry
theorem factorial_bound (n : ℕ) (hn : 0 < n) :
    log (n.factorial : ℝ) ≤ 1 + ((n:ℝ)+1/2) * log n - n := by sorry
theorem poisson_mass (n : ℕ) (hn : 0 < n) :
    exp (-1) / √(n:ℝ) ≤ exp (-(n:ℝ)) * (n:ℝ)^n / n.factorial := by sorry
theorem power_sum (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) (hj : 1 ≤ j) :
    a^j+b^j ≤ (a+b)^j := by sorry
theorem pair_cap (g : List ℕ) (hg : admissible g) (a b : ℝ) :
    0 ≤ F a b g ∧ F a b g ≤ (a^2+b^2)^(g.sum/2) := by sorry
theorem signed_counts :
    DrawExample.diff 83 = -4096 * (Nat.factorial 83 : ℤ) ∧
    DrawExample.diff 84 = 58060800 * (Nat.factorial 83 : ℤ) := by sorry
def prob (g : List ℕ) (d : ℕ) : ℝ := (successes g d:ℝ) / GraphVariation.denominator g d
theorem cap (g : List ℕ) (hg : admissible g) (t : ℝ) (ht : 0 < t) :
    exp (-(g.sum:ℝ)*t) * coverProduct (exp t-1) g ≤ (1-exp (-2*t))^(g.sum/2) := by sorry
theorem single (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum)
    (d : ℕ) (t : ℝ) (ht : 0 < t) (hh : (g.sum:ℝ)*t=d) :
    exp (-(d:ℝ)) * (d:ℝ)^d / d.factorial * prob g d ≤ (1-exp (-2*t))^(g.sum/2) := by sorry
theorem compact_cap (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum)
    (d : ℕ) (hd : 0 < d) (b : ℝ) (hdn : (d:ℝ) ≤ b * g.sum) :
    exp (-1) / √(d:ℝ) * prob g d ≤ exp (-(exp (-2*b)/2) * g.sum) := by sorry
theorem exponential (b : ℝ) (hb : 0 < b) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ g : List ℕ, admissible g → 0 < g.sum →
      ∀ d : ℕ, 0 < d → (d:ℝ) ≤ b * g.sum → prob g d ≤ C * exp (-c * g.sum) := by sorry
end
end Coupon.SmallProbability
