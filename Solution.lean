module
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Thickening
@[expose] public section
namespace Coupon.LogSwitch
open Real Finset
noncomputable section
def F (u v : ℝ) (G : List ℕ) : ℝ :=
  (G.map fun l => u^l + v^l).prod
def A (j : ℕ) : List ℕ := [2*j, 2*j, 2*(2*(j+1))]
def B (j : ℕ) : List ℕ := [2*(2*j), 2*(j+1), 2*(j+1)]
def f (w : ℝ) : ℝ := 2 * log (1+w) - log (1+w^2)
theorem log_remainder {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ w - log (1+w) ∧ w - log (1+w) ≤ w^2/2 := by
  have p : 0 < 2+w := by linarith
  have pos : 0 < 1+w := by linarith
  have low : 0 ≤ w/(2+w) := div_nonneg hw p.le
  have high : w/(2+w) < 1 := (div_lt_one p).mpr (by linarith)
  have e : (1+w/(2+w))/(1-w/(2+w)) = 1+w := by
    rw [div_eq_iff (by linarith : 1-w/(2+w) ≠ 0)]
    field_simp
    ring
  have s := Real.sum_range_le_log_div low high 1
  rw [e] at s
  simp at s
  have t : w - w^2/2 ≤ 2 * (w/(2+w)) := by
    rw [← mul_div_assoc, le_div_iff₀ p]
    nlinarith [show 0 ≤ w^3 by positivity]
  constructor
  · linarith [Real.log_le_sub_one_of_pos pos]
  · linarith
theorem f_error {w : ℝ} (hw : 0 ≤ w) :
    |f w - 2*w| ≤ 2*w^2 := by
  obtain ⟨e₁,e₂⟩ := log_remainder hw
  have t := (log_remainder (sq_nonneg w)).1
  have q := Real.log_nonneg (show 1 ≤ 1+w^2 by linarith [sq_nonneg w])
  unfold f
  rw [abs_le]
  constructor <;> linarith [sq_nonneg w]
theorem adjacent_error {x : ℝ} (hx : 0 < x) (hx' : x < 1) (j : ℕ) :
    |f (x^j) - f (x^(j+1)) - 2*(1-x)*x^j| ≤ 4*x^(2*j) := by
  have e (k : ℕ) : |f (x^k) - 2*x^k| ≤ 2*x^(2*k) := by
    rw [Nat.mul_comm 2 k, pow_mul]
    exact f_error (pow_nonneg hx.le k)
  have a := abs_le.mp (e j)
  have b := abs_le.mp (e (j+1))
  have c : x^(2*(j+1)) ≤ x^(2*j) := pow_le_pow_of_le_one hx.le hx'.le (by omega)
  rw [abs_le]
  rw [pow_succ x j] at b ⊢
  constructor <;> linarith
variable {u v x : ℝ}
theorem even_factor (hu : 0 < u) (hx : x = (v/u)^2) (i : ℕ) :
    u^(2*i) + v^(2*i) = u^(2*i) * (1+x^i) := by
  rw [hx, ← pow_mul, div_pow]
  field_simp
theorem even_pos (hu : 0 < u) (v : ℝ) (i : ℕ) :
    0 < u^(2*i) + v^(2*i) := by
  rw [even_factor hu (rfl : (v/u)^2 = _)]
  positivity
theorem even_log (hu : 0 < u) (hx : x = (v/u)^2) (i : ℕ) :
    log (u^(2*i) + v^(2*i)) = (2:ℝ)*i*log u + log (1+x^i) := by
  have x0 : 0 ≤ x := hx.symm ▸ sq_nonneg (v/u)
  rw [even_factor hu hx, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  rfl
theorem pos_A (hu : 0 < u) (v : ℝ) (j : ℕ) : 0 < F u v (A j) := by
  simp only [F, A, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact mul_pos (even_pos hu v _) (mul_pos (even_pos hu v _) (even_pos hu v _))
theorem pos_B (hu : 0 < u) (v : ℝ) (j : ℕ) : 0 < F u v (B j) := by
  simp only [F, B, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact mul_pos (even_pos hu v _) (mul_pos (even_pos hu v _) (even_pos hu v _))
theorem triple_log (hu : 0 < u) (hx : x = (v/u)^2) (a b c : ℕ) :
    log (F u v [2*a,2*b,2*c]) =
      2*((a:ℝ)+b+c)*log u + log (1+x^a) + log (1+x^b) + log (1+x^c) := by
  simp only [F, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Real.log_mul (even_pos hu v a).ne' (mul_pos (even_pos hu v b) (even_pos hu v c)).ne',
      Real.log_mul (even_pos hu v b).ne' (even_pos hu v c).ne',
      even_log hu hx a, even_log hu hx b, even_log hu hx c]
  ring
theorem slot_identity (hu : 0 < u) (hx : x = (v/u)^2) (j : ℕ) :
    log (F u v (A j) / F u v (B j)) = f (x^j) - f (x^(j+1)) := by
  rw [Real.log_div (pos_A hu v j).ne' (pos_B hu v j).ne']
  unfold A B f
  rw [triple_log hu hx, triple_log hu hx, Nat.mul_comm 2 (j+1), Nat.mul_comm 2 j,
    pow_mul x (j+1) 2, pow_mul x j 2]
  push_cast
  ring
theorem slot_error (hu : 0 < u) (hx : x = (v/u)^2) (hp : 0 < x) (hl : x < 1) (j : ℕ) :
    |log (F u v (A j) / F u v (B j)) - 2*(1-x)*x^j| ≤ 4*x^(2*j) := by
  rw [slot_identity hu hx]
  exact adjacent_error hp hl j
def Legal (h : ℕ) (G : List ℕ) : Prop := ∀ j ∈ G, 2*h ≤ j ∧ j % 2 = 0
theorem legal_append {G H : List ℕ} {h : ℕ} (p : Legal h G) (q : Legal h H) :
    Legal h (G ++ H) := by
  intro j hj
  rcases List.mem_append.mp hj with hj | hj
  · exact p j hj
  · exact q j hj
def copies (G : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => copies G n ++ G
theorem legal_copies {G : List ℕ} {h : ℕ} (p : Legal h G) (n : ℕ) :
    Legal h (copies G n) := by
  induction n with
  | zero => simp [copies, Legal]
  | succ n ih => exact legal_append ih p
theorem sizes_copies (G : List ℕ) (n : ℕ) :
    (copies G n).sum = G.sum * n ∧ (copies G n).length = G.length * n := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, ih.1, ih.2, Nat.mul_succ]
theorem F_append (u v : ℝ) (G H : List ℕ) :
    F u v (G ++ H) = F u v G * F u v H := by
  simp [F]
theorem F_copies (u v : ℝ) (G : List ℕ) (n : ℕ) :
    F u v (copies G n) = (F u v G)^n := by
  induction n with
  | zero => simp [copies, F]
  | succ n ih => rw [copies, F_append, ih, pow_succ]
variable {σ : Type} [Fintype σ] [Nonempty σ] (a : σ → ℕ → ℤ)
def low (i : ℕ) : ℤ :=
  (univ.image fun s => a s i).min' (univ_nonempty.image _)
def high (i : ℕ) : ℤ :=
  (univ.image fun s => a s i).max' (univ_nonempty.image _)
theorem between (s : σ) (i : ℕ) : low a i ≤ a s i ∧ a s i ≤ high a i := by
  have m : a s i ∈ (univ.image fun t => a t i) := mem_image.mpr ⟨s, mem_univ s, rfl⟩
  exact ⟨min'_le _ _ m, le_max' _ _ m⟩
def width (i : ℕ) := (high a i - low a i).toNat
def nA (s : σ) (i : ℕ) := (a s i - low a i).toNat
def nB (s : σ) (i : ℕ) := (high a i - a s i).toNat
theorem counts (s : σ) (i : ℕ) : nA a s i + nB a s i = width a i := by
  have := between a s i
  unfold nA nB width
  omega
theorem cast_count {p q : ℤ} (h : q ≤ p) :
    ((p-q).toNat : ℝ) = (p : ℝ) - q := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_sub]
def slots (K : ℕ) (s : σ) (i : ℕ) : List ℕ :=
  copies (A (K+i)) (nA a s i) ++ copies (B (K+i)) (nB a s i)
theorem slots_legal {K h : ℕ} (hk : h ≤ K) (s : σ) (i : ℕ) :
    Legal h (slots a K s i) := by
  apply legal_append <;> apply legal_copies
  · simp [Legal, A]
    omega
  · simp [Legal, B]
    omega
theorem slots_sizes (K : ℕ) (s : σ) (i : ℕ) :
    (slots a K s i).sum = (8*(K+i)+4) * width a i ∧
    (slots a K s i).length = 3 * width a i := by
  have eA : (A (K+i)).sum = 8*(K+i)+4 := by simp [A]; omega
  have eB : (B (K+i)).sum = 8*(K+i)+4 := by simp [B]; omega
  unfold slots
  rw [List.sum_append, List.length_append, (sizes_copies _ _).1, (sizes_copies _ _).1,
    (sizes_copies _ _).2, (sizes_copies _ _).2, eA, eB, ← counts a s i, Nat.mul_add (8*(K+i)+4),
    Nat.mul_add 3]
  exact ⟨rfl,rfl⟩
theorem slots_F (K : ℕ) (s : σ) (i : ℕ) :
    F u v (slots a K s i) =
      (F u v (A (K+i)))^(nA a s i) * (F u v (B (K+i)))^(nB a s i) := by
  rw [slots, F_append, F_copies, F_copies]
theorem slots_pos (hu : 0 < u) (v : ℝ) (K : ℕ) (s : σ) (i : ℕ) :
    0 < F u v (slots a K s i) := by
  rw [slots_F]
  exact mul_pos (pow_pos (pos_A hu v _) _) (pow_pos (pos_B hu v _) _)
theorem slots_log (hu : 0 < u) (v : ℝ) (K : ℕ) (s : σ) (i : ℕ) :
    log (F u v (slots a K s i)) =
      ((a s i : ℝ) - low a i) * log (F u v (A (K+i))) +
      ((high a i : ℝ) - a s i) * log (F u v (B (K+i))) := by
  rw [slots_F, Real.log_mul (pow_pos (pos_A hu v _) _).ne' (pow_pos (pos_B hu v _) _).ne',
    Real.log_pow, Real.log_pow, nA, nB, cast_count (between a s i).1, cast_count (between a s i).2]
theorem slots_diff (hu : 0 < u) (v : ℝ) (K : ℕ) (s l : σ) (i : ℕ) :
    log (F u v (slots a K s i)) - log (F u v (slots a K l i)) =
      ((a s i : ℝ) - a l i) * log (F u v (A (K+i)) / F u v (B (K+i))) := by
  rw [slots_log a hu, slots_log a hu, Real.log_div (pos_A hu v _).ne' (pos_B hu v _).ne']
  ring
def graph (K : ℕ) (s : σ) : ℕ → List ℕ
  | 0 => []
  | m+1 => graph K s m ++ slots a K s m
theorem graph_legal {K h : ℕ} (hk : h ≤ K) (s : σ) (m : ℕ) :
    Legal h (graph a K s m) := by
  induction m with
  | zero => simp [Legal, graph]
  | succ m ih => exact legal_append ih (slots_legal a hk s m)
theorem graph_sizes (K : ℕ) (s : σ) (m : ℕ) :
    (graph a K s m).sum = ∑ i ∈ range m, (8*(K+i)+4) * width a i ∧
    (graph a K s m).length = 3 * ∑ i ∈ range m, width a i := by
  induction m with
  | zero => simp [graph]
  | succ m ih =>
    rw [graph, List.sum_append, List.length_append, ih.1, ih.2, (slots_sizes a K s m).1,
      (slots_sizes a K s m).2, sum_range_succ, sum_range_succ, Nat.mul_add 3]
    exact ⟨rfl,rfl⟩
theorem graph_pos (hu : 0 < u) (v : ℝ) (K : ℕ) (s : σ) (m : ℕ) :
    0 < F u v (graph a K s m) := by
  induction m with
  | zero => simp [graph, F]
  | succ m ih =>
    rw [graph, F_append]
    exact mul_pos ih (slots_pos a hu v K s m)
theorem graph_log (hu : 0 < u) (v : ℝ) (K : ℕ) (s l : σ) (m : ℕ) :
    log (F u v (graph a K s m) / F u v (graph a K l m)) =
      ∑ i ∈ range m, ((a s i : ℝ) - a l i) * log (F u v (A (K+i)) / F u v (B (K+i))) := by
  rw [Real.log_div (graph_pos a hu v K s m).ne' (graph_pos a hu v K l m).ne']
  induction m with
  | zero => simp [graph]
  | succ m ih =>
    rw [graph, graph, F_append, F_append,
      Real.log_mul (graph_pos a hu v K s m).ne' (slots_pos a hu v K s m).ne',
      Real.log_mul (graph_pos a hu v K l m).ne' (slots_pos a hu v K l m).ne',
      sum_range_succ, ← ih, ← slots_diff a hu v K s l m]
    ring
def poly (s : σ) (m : ℕ) (x : ℝ) := ∑ i ∈ range m, (a s i : ℝ) * x^i
def distance (s l : σ) (m : ℕ) := ∑ i ∈ range m, |(a s i : ℝ) - a l i|
theorem graph_error (hu : 0 < u) (hx : x = (v/u)^2) (hp : 0 < x) (hl : x < 1)
    (K : ℕ) (s l : σ) (m : ℕ) :
    |log (F u v (graph a K s m) / F u v (graph a K l m)) -
      2*(1-x)*x^K*(poly a s m x - poly a l m x)| ≤ 4*x^(2*K) * distance a s l m := by
  unfold poly distance
  rw [graph_log a hu, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  have cmp : x^(2*(K+i)) ≤ x^(2*K) := pow_le_pow_of_le_one hp.le hl.le (by omega)
  have d := slot_error hu hx hp hl (K+i)
  rw [pow_add x K i] at d
  have e := mul_le_mul_of_nonneg_left
    (d.trans (mul_le_mul_of_nonneg_left cmp (by norm_num))) (abs_nonneg ((a s i : ℝ) - a l i))
  rw [← abs_mul, mul_comm |(a s i : ℝ) - a l i|] at e
  convert e using 2
  ring
def U (y : ℝ) := (y + √(y^2 + 4*y))/2
def V (y : ℝ) := (y - √(y^2 + 4*y))/2
def X (y : ℝ) := (V y / U y)^2
theorem root_bounds {y : ℝ} (hy : 0 < y) :
    0 < U y ∧ V y < 0 ∧ 0 < X y ∧ X y < 1 := by
  have h : y < √(y^2 + 4*y) := by
    have e := Real.sq_sqrt (show 0 ≤ y^2 + 4*y by positivity)
    nlinarith [Real.sqrt_nonneg (y^2 + 4*y)]
  have p : 0 < U y := by unfold U; linarith
  have q : V y < 0 := by unfold V; linarith
  have r : -U y < V y := by unfold U V; linarith
  have neg := div_neg_of_neg_of_pos q p
  have low : -1 < V y / U y := (lt_div_iff₀ p).mpr (by linarith)
  have high := sq_lt_sq' low (show V y / U y < 1 by linarith)
  rw [one_pow] at high
  exact ⟨p,q,sq_pos_of_ne_zero neg.ne,high⟩
theorem root_relations {y : ℝ} (hy : 0 < y) :
    U y + V y = y ∧ U y * V y = -y ∧ y = (1 - √(X y))^2 / √(X y) := by
  have e := Real.sq_sqrt (show 0 ≤ y^2 + 4*y by positivity)
  have sum : U y + V y = y := by unfold U V; ring
  have prod : U y * V y = -y := by unfold U V; nlinarith
  obtain ⟨p,q,_⟩ := root_bounds hy
  refine ⟨sum,prod,?_⟩
  rw [X, Real.sqrt_sq_eq_abs, abs_of_neg (div_neg_of_neg_of_pos q p)]
  have z : V y ≠ 0 := q.ne
  field_simp
  nlinarith [congrArg (fun t : ℝ => t^2) sum, congrArg (fun t : ℝ => t*y) prod]
theorem lemma5 (K h r : ℕ) (hk : h ≤ K) :
    ∃ G : σ → List ℕ, (∀ s, Legal h (G s) ∧
      (G s).sum = ∑ i ∈ range (r+1), (8*(K+i)+4) * width a i ∧
      (G s).length = 3 * ∑ i ∈ range (r+1), width a i) ∧
    ∀ y : ℝ, 0 < y → ∀ s l : σ,
      |log (F (U y) (V y) (G s) / F (U y) (V y) (G l)) -
        2*(1-X y)*X y^K*(poly a s (r+1) (X y) - poly a l (r+1) (X y))| ≤
          4*X y^(2*K) * distance a s l (r+1) := by
  refine ⟨fun s => graph a K s (r+1), fun s =>
    ⟨graph_legal a hk s _, graph_sizes a K s _⟩, ?_⟩
  intro y hy s l
  obtain ⟨p,_,hp,hl⟩ := root_bounds hy
  exact graph_error a p (show X y = (V y / U y)^2 from rfl) hp hl K s l _
def transfer (y : ℝ) : ℕ → Bool → Bool → ℝ
  | 0, b, c => if b = c then 1 else 0
  | n+1, b, c => y * transfer y n false c + (if b then 0 else 1) * transfer y n true c
def trace (y : ℝ) (n : ℕ) := transfer y n false false + transfer y n true true
theorem transfer_step (y : ℝ) (n : ℕ) (b c : Bool) :
    transfer y (n+2) b c = y * (transfer y (n+1) b c + transfer y n b c) := by
  cases b <;> simp [transfer]
  ring
theorem trace_step (y : ℝ) (n : ℕ) :
    trace y (n+2) = y * (trace y (n+1) + trace y n) := by
  unfold trace
  rw [transfer_step, transfer_step]
  ring
theorem trace_roots {y : ℝ} (hy : 0 < y) (n : ℕ) :
    trace y n = U y^n + V y^n := by
  obtain ⟨sum,prod,_⟩ := root_relations hy
  have e₁ : U y^2 = y*U y+y := by
    nlinarith [congrArg (fun t : ℝ => t * U y) sum]
  have e₂ : V y^2 = y*V y+y := by
    nlinarith [congrArg (fun t : ℝ => t * V y) sum]
  induction n using Nat.twoStepInduction with
  | zero => simp [trace, transfer]
  | one => simp [trace, transfer, sum]
  | more n ih₁ ih₂ =>
    rw [trace_step, ih₂, ih₁, pow_add (U y) n 2, pow_add (V y) n 2, e₁, e₂,
      pow_succ (U y) n, pow_succ (V y) n]
    ring
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)
theorem words_mem (n : ℕ) (w : List Bool) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]
theorem words_nodup (n : ℕ) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.Nodup, List.pairwise_map]
      exact ih.imp fun h he => h (List.cons.inj he).2
    · rw [List.Nodup, List.pairwise_map]
      exact ih.imp fun h he => h (List.cons.inj he).2
    · simp
def valid (b c : Bool) : List Bool → Bool
  | [] => !(b && c)
  | d::w => !(b && d) && valid d c w
def cyclic : List Bool → Bool
  | [] => true
  | b :: w => valid b b w
theorem valid_iff (l r : Bool) (w : List Bool) :
    valid l r w = true ↔
      ∀ i, i ≤ w.length → ¬ ((l::w)[i]? = some true ∧ (w ++ [r])[i]? = some true) := by
  induction w generalizing l with
  | nil => cases l <;> cases r <;> simp [valid]
  | cons b w ih =>
    rw [valid, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, hw⟩ i hi
      cases i with
      | zero => cases l <;> cases b <;> simp_all
      | succ i =>
        simp only [List.getElem?_cons_succ, List.cons_append]
        exact hw i (Nat.le_of_succ_le_succ hi)
    · intro h
      constructor
      · have h0 := h 0 (Nat.zero_le _)
        cases l <;> cases b <;> simp at h0 ⊢
      · intro i hi
        exact h (i+1) (Nat.succ_le_succ hi)
theorem next_bit (b : Bool) (w : List Bool) (i : Nat) (hi : i < (b::w).length) :
    (w ++ [b])[i]? = (b::w)[(i+1) % (b::w).length]? := by
  rw [List.length_cons] at hi ⊢
  by_cases h : i < w.length
  · rw [List.getElem?_append_left h, Nat.mod_eq_of_lt (Nat.succ_lt_succ h)]
    rfl
  · rw [show i = w.length by omega, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, Nat.mod_self]
    rfl
theorem cyclic_iff (w : List Bool) :
    cyclic w = true ↔
      ∀ i, i < w.length → ¬ (w[i]? = some true ∧ w[(i+1) % w.length]? = some true) := by
  cases w with
  | nil => simp [cyclic]
  | cons b w =>
    rw [cyclic, valid_iff]
    constructor
    · intro h i hi
      rw [← next_bit b w i hi]
      exact h i (Nat.le_of_lt_succ hi)
    · intro h i hi
      rw [next_bit b w i (Nat.lt_succ_of_le hi)]
      exact h i (Nat.lt_succ_of_le hi)
def weight (y : ℝ) (b c : Bool) (w : List Bool) : ℝ :=
  if valid b c w then y^(w.count false) else 0
def interval (y : ℝ) (n : ℕ) (b c : Bool) : ℝ :=
  ((words n).map (weight y b c)).sum
theorem weight_false (y : ℝ) (b c : Bool) :
    weight y b c ∘ (false :: ·) = fun w => y * weight y false c w := by
  funext w
  cases h : valid false c w <;> simp [weight, valid, h, pow_succ, mul_comm]
theorem weight_true (y : ℝ) (b c : Bool) :
    weight y b c ∘ (true :: ·) = fun w => (if b then 0 else 1) * weight y true c w := by
  funext w
  cases b <;> simp [weight, valid]
theorem interval_step (y : ℝ) (n : ℕ) (b c : Bool) :
    interval y (n+1) b c =
      y * interval y n false c + (if b then 0 else 1) * interval y n true c := by
  unfold interval
  rw [words, List.map_append, List.sum_append, List.map_map, List.map_map,
    weight_false, weight_true, List.sum_map_mul_left, List.sum_map_mul_left]
theorem transfer_interval (y : ℝ) (n : ℕ) (b c : Bool) :
    transfer y (n+1) b c = (if c then 1 else y) * interval y n b c := by
  induction n generalizing b with
  | zero => cases b <;> cases c <;> simp [transfer, interval, words, weight, valid]
  | succ n ih =>
    rw [transfer, interval_step, ih, ih]
    ring
def cycle (y : ℝ) : ℕ → ℝ
  | 0 => 2
  | n+1 => y * interval y n false false + interval y n true true
def cyclicWeight (y : ℝ) (w : List Bool) : ℝ :=
  if cyclic w then y^(w.count false) else 0
theorem cycle_sum (y : ℝ) (n : ℕ) :
    cycle y (n+1) = ((words (n+1)).map (cyclicWeight y)).sum := by
  have a : cyclicWeight y ∘ (false :: ·) = fun w => y * weight y false false w := by
    funext w
    cases h : valid false false w <;> simp [cyclicWeight,cyclic,weight,h,pow_succ,mul_comm]
  have b : cyclicWeight y ∘ (true :: ·) = weight y true true := by
    funext w
    simp [cyclicWeight,cyclic,weight]
  rw [words, List.map_append, List.sum_append, List.map_map, List.map_map,
    a, b, List.sum_map_mul_left, cycle, interval, interval]
theorem cycle_trace (y : ℝ) (n : ℕ) : cycle y n = trace y n := by
  cases n with
  | zero => norm_num [cycle, trace, transfer]
  | succ n => simp [cycle, trace, transfer_interval]
def coverProduct (y : ℝ) (G : List ℕ) : ℝ := (G.map (cycle y)).prod
theorem cover_eq_F {y : ℝ} (hy : 0 < y) (G : List ℕ) :
    coverProduct y G = F (U y) (V y) G := by
  have c : cycle y = fun n => U y^n + V y^n := by
    funext n
    rw [cycle_trace, trace_roots hy]
  rw [coverProduct, c, F]
theorem switch {t : ℝ} (ht : 0 < t) (j : ℕ) :
    let y := exp t - 1
    let x := X y
    let D := log (coverProduct y (A j) / coverProduct y (B j))
    (A j).sum = 8*j+4 ∧ (B j).sum = 8*j+4 ∧
    (A j).length = 3 ∧ (B j).length = 3 ∧
    D = f (x^j) - f (x^(j+1)) ∧ |D - 2*(1-x)*x^j| ≤ 4*x^(2*j) := by
  have p : 0 < exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  obtain ⟨u0,_,x0,x1⟩ := root_bounds p
  dsimp only
  rw [cover_eq_F p, cover_eq_F p]
  exact ⟨by simp [A]; omega, by simp [B]; omega, rfl, rfl,
    slot_identity u0 rfl j, slot_error u0 rfl x0 x1 j⟩
def coeff (z : σ → List ℤ) (s : σ) (i : ℕ) := (z s)[i]?.getD 0
def columns (z : σ → List ℤ) := univ.sup fun s => (z s).length
def evalList (w : List ℤ) (x : ℝ) :=
  ∑ i ∈ range w.length, ((w[i]?.getD 0 : ℤ) : ℝ) * x^i
omit [Nonempty σ] in
theorem eval_padded (z : σ → List ℤ) (s : σ) (x : ℝ) :
    evalList (z s) x = poly (coeff z) s (columns z) x := by
  unfold evalList poly coeff
  have len : (z s).length ≤ columns z := le_sup (f := fun j => (z j).length) (mem_univ s)
  refine sum_subset (range_mono len) ?_
  intro i _ h
  simp [List.getElem?_eq_none (show (z s).length ≤ i by simpa using h)]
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
           4*x^(2*K) * ∑ i ∈ range (columns z), |(coeff z s i : ℝ) - coeff z l i| := by
  refine ⟨fun s => graph (coeff z) K s (columns z), ?_, ?_⟩
  · intro s
    refine ⟨?_,graph_sizes _ _ _ _⟩
    intro j hj
    obtain ⟨lo,even⟩ := graph_legal (coeff z) hk s (columns z) j hj
    exact ⟨lo,even,by omega⟩
  · intro t ht
    have p : 0 < exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
    obtain ⟨u0,_,x0,x1⟩ := root_bounds p
    dsimp only
    constructor
    · intro s
      rw [cover_eq_F p]
      exact graph_pos _ u0 _ _ _ _
    · intro s l
      rw [cover_eq_F p, cover_eq_F p, eval_padded z s, eval_padded z l]
      exact graph_error (coeff z) u0 rfl x0 x1 K s l _
end
end Coupon.LogSwitch
namespace Coupon.RootOrder
open Real Filter Topology
theorem region {r : ℕ} (x : Fin r → ℝ) (a b k : ℝ)
    (ha : 1 ≤ |a|) (hk : 4 ≤ k) (hb : (k + 2*r)*|b| ≤ 1)
    (roots : |b| * (∏ i, exp (-x i)) = |a|) :
    ∑ i, x i ≤ -log (4 + 2*(r:ℝ)) := by
  have hb' : (4 + 2*(r:ℝ))*|b| ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith : 4+2*(r:ℝ) ≤ k+2*r) (abs_nonneg b)) hb
  have h : 4 + 2*(r:ℝ) ≤ ∏ i, exp (-x i) := by
    calc
      _ ≤ (4+2*(r:ℝ))*|a| := le_mul_of_one_le_right (by positivity) ha
      _ = ((4+2*(r:ℝ))*|b|) * ∏ i, exp (-x i) := by rw [← roots, mul_assoc]
      _ ≤ 1 * ∏ i, exp (-x i) := mul_le_mul_of_nonneg_right hb' (by positivity)
      _ = _ := one_mul _
  have hlog := Real.log_le_log (by positivity) h
  rw [← Real.exp_sum, Real.log_exp, Finset.sum_neg_distrib] at hlog
  linarith
theorem first_bound {r : ℕ} (hr : 0 < r) (x : Fin r → ℝ) (sorted : Monotone x)
    (hx : ∑ i, x i ≤ -log (4 + 2*(r:ℝ))) :
    x ⟨0,hr⟩ ≤ -log (4+2*(r:ℝ)) / (r:ℝ) := by
  have h : ∑ _i : Fin r, x ⟨0,hr⟩ ≤ ∑ i, x i :=
    Finset.sum_le_sum (fun i _ => sorted (show (⟨0,hr⟩ : Fin r) ≤ i from Nat.zero_le _))
  rw [le_div_iff₀ (by positivity : 0 < (r:ℝ)), mul_comm]
  simpa using h.trans hx
theorem diagonal {r : ℕ} (hr : 0 < r) :
    (∑ _i : Fin r, -log (4+2*(r:ℝ)) / (r:ℝ)) = -log (4+2*(r:ℝ)) := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by positivity)
def inside {r : ℕ} (x : Fin r → ℝ) (δ : ℝ) (i : Fin r) :=
  x i - δ * ((r:ℝ) - i.val)
theorem inside_order {r : ℕ} (x : Fin r → ℝ) (sorted : Monotone x)
    (δ : ℝ) (hδ : 0 < δ) : StrictMono (inside x δ) := by
  intro i j hij
  have hs := sorted hij.le
  have h : (i.val : ℝ) < j.val := Nat.cast_lt.mpr hij
  unfold inside
  nlinarith [mul_pos hδ (sub_pos.mpr h)]
theorem inside_budget {r : ℕ} (hr : 0 < r) (x : Fin r → ℝ)
    (hx : ∑ i, x i ≤ -log (4 + 2*(r:ℝ))) (δ : ℝ) (hδ : 0 < δ) :
    ∑ i, inside x δ i < -log (4+2*(r:ℝ)) := by
  refine lt_of_lt_of_le (Finset.sum_lt_sum_of_nonempty
    (s := Finset.univ) ⟨⟨0,hr⟩,Finset.mem_univ _⟩ ?_) hx
  intro i _
  exact sub_lt_self _ (mul_pos hδ (sub_pos.mpr (Nat.cast_lt.mpr i.isLt)))
theorem inside_limit {r : ℕ} (x : Fin r → ℝ) (i : Fin r) :
    Tendsto (fun δ : ℝ => inside x δ i) (𝓝[>] 0) (𝓝 (x i)) := by
  have h : Continuous (fun δ : ℝ => inside x δ i) :=
    continuous_const.sub (continuous_id.mul continuous_const)
  simpa [inside] using (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
theorem leading_budget {r : ℕ} (x : Fin r → ℝ)
    (hx : ∑ i, x i < -log (4 + 2*(r:ℝ))) :
    (4+2*(r:ℝ)) * (∏ i, exp (x i)) < 1 := by
  rw [← Real.exp_sum]
  have h := Real.exp_lt_exp.mpr hx
  rw [Real.exp_neg, Real.exp_log (by positivity)] at h
  rw [mul_comm]
  rw [← one_div] at h
  exact (lt_div_iff₀ (by positivity : 0 < 4+2*(r:ℝ))).mp h
theorem root_iff {r : ℕ} (x : Fin r → ℝ) (w : ℝ) :
    (∏ i, (1 - exp (x i) * w)) = 0 ↔ ∃ i, w = exp (-x i) := by
  rw [Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero, exp_neg]
  apply exists_congr
  intro i
  rw [← one_div, eq_div_iff (exp_ne_zero _), mul_comm w]
  exact eq_comm
theorem diagonal_inside {r : ℕ} (hr : 0 < r) :
    let x : Fin r → ℝ := fun _ => -log (4+2*(r:ℝ)) / (r:ℝ)
    (∀ δ > 0, StrictMono (inside x δ) ∧ (4+2*(r:ℝ)) * (∏ i, exp (inside x δ i)) < 1)
    ∧ (∀ i, Tendsto (fun δ : ℝ => inside x δ i) (𝓝[>] 0) (𝓝 (x i))) := by
  intro x
  refine ⟨fun δ hδ => ⟨inside_order x monotone_const δ hδ, ?_⟩, inside_limit x⟩
  exact leading_budget _ (inside_budget hr x (diagonal hr).le δ hδ)
theorem after_normalization {r : ℕ} {a b : ℝ} (u v k m : ℕ → ℝ)
    (lower : ∀ n, 1 ≤ |u n|) (upper : ∀ n, (k n + 2*r)*|v n| ≤ 1)
    (short : ∀ n, 4 ≤ k n) (pos : ∀ n, 0 < m n)
    (lim₀ : Tendsto (fun n => u n / m n) atTop (𝓝 a))
    (lim₁ : Tendsto (fun n => v n / m n) atTop (𝓝 b)) :
    (4+2*(r:ℝ))*|b| ≤ |a| := by
  apply le_of_tendsto_of_tendsto (lim₁.abs.const_mul _) lim₀.abs
  filter_upwards with n
  simp only [abs_div, abs_of_pos (pos n), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right
       (show 4+2*(r:ℝ) ≤ k n+2*r by linarith [short n]) (abs_nonneg _)).trans
        ((upper n).trans (lower n))) (pos n).le
theorem normalized_region {r : ℕ} (x : Fin r → ℝ) (a b : ℝ) (hb : b ≠ 0)
    (bound : (4+2*(r:ℝ))*|b| ≤ |a|)
    (roots : |b| * (∏ i, exp (-x i)) = |a|) :
    ∑ i, x i ≤ -log (4 + 2*(r:ℝ)) := by
  rw [← roots, mul_comm _ |b|] at bound
  have h := le_of_mul_le_mul_left bound (abs_pos.mpr hb)
  have hh := Real.log_le_log (by positivity) h
  rw [← Real.exp_sum, Real.log_exp, Finset.sum_neg_distrib] at hh
  linarith
end Coupon.RootOrder
namespace Coupon.RolleZeros
open Filter Set
open scoped Topology
abbrev Domains := ℕ → Set ℝ
abbrev Field := ℕ → ℝ → ℝ
abbrev Frame := ℕ → Field
def along (I : Domains) : Filter (ℕ × ℝ) :=
  (atTop : Filter ℕ).bind fun n => (𝓟 (I n)).map (Prod.mk n)
theorem along_iff (I : Domains) (p : ℕ × ℝ → Prop) :
    (∀ᶠ t in along I, p t) ↔ ∀ᶠ n in atTop, ∀ x ∈ I n, p (n,x) := by
  simp only [along, eventually_bind, eventually_map, eventually_principal]
def Limit (I : Domains) (c : ℝ) (h : Field) :=
  Tendsto (fun t : ℕ × ℝ => h t.1 t.2) (along I) (𝓝 c)
def Euler (I : Domains) (h k : Field) :=
  ∀ᶠ t in along I, HasDerivAt (h t.1) (k t.1 t.2 / t.2) t.2
def Jet (I : Domains) : ℕ → ℝ → Field → Prop
  | 0, c, h => Limit I c h
  | m+1, c, h => Limit I c h ∧ ∃ k, Euler I h k ∧ Jet I m 0 k
variable {I : Domains} {m : ℕ} {c d : ℝ} {h g : Field}
theorem jet_limit (u : Jet I m c h) : Limit I c h := by
  cases m with
  | zero => exact u
  | succ m => exact u.1
theorem jet_trim (u : Jet I (m+1) c h) : Jet I m c h := by
  induction m generalizing c h with
  | zero => exact jet_limit u
  | succ m ih =>
    obtain ⟨l, k, e, v⟩ := u
    exact ⟨l, k, e, ih v⟩
theorem jet_const (I : Domains) (m : ℕ) (c : ℝ) :
    Jet I m c (fun _ _ => c) := by
  induction m generalizing c with
  | zero => exact tendsto_const_nhds
  | succ m ih =>
    refine ⟨tendsto_const_nhds, fun _ _ => (0 : ℝ), ?_, ih 0⟩
    exact Eventually.of_forall fun t => by simpa using hasDerivAt_const t.2 c
theorem jet_add (u : Jet I m c h) (v : Jet I m d g) :
    Jet I m (c+d) (fun n x => h n x + g n x) := by
  induction m generalizing c d h g with
  | zero => exact Tendsto.add (jet_limit u) (jet_limit v)
  | succ m ih =>
    obtain ⟨l, k, e, p⟩ := u
    obtain ⟨l', k', e', p'⟩ := v
    refine ⟨Tendsto.add l l', fun n x => k n x + k' n x, ?_, by simpa using ih p p'⟩
    exact (e.and e').mono fun t a => by
      rw [add_div]
      exact a.1.add a.2
theorem jet_mul (u : Jet I m c h) (v : Jet I m d g) :
    Jet I m (c*d) (fun n x => h n x * g n x) := by
  induction m generalizing c d h g with
  | zero => exact Tendsto.mul (jet_limit u) (jet_limit v)
  | succ m ih =>
    have u' := jet_trim u
    have v' := jet_trim v
    obtain ⟨l, k, e, p⟩ := u
    obtain ⟨l', k', e', p'⟩ := v
    refine ⟨Tendsto.mul l l', fun n x => k n x * g n x + h n x * k' n x,
      ?_, by simpa using jet_add (ih p v') (ih u' p')⟩
    exact (e.and e').mono fun t a => by
      rw [show (k t.1 t.2 * g t.1 t.2 + h t.1 t.2 * k' t.1 t.2) / t.2 =
        k t.1 t.2 / t.2 * g t.1 t.2 + h t.1 t.2 * (k' t.1 t.2 / t.2) by ring]
      exact a.1.mul a.2
theorem jet_div (u : Jet I m c h) (v : Jet I m d g) (hd : d ≠ 0) :
    Jet I m (c/d) (fun n x => h n x / g n x) := by
  induction m generalizing c d h g with
  | zero => exact Tendsto.div (jet_limit u) (jet_limit v) hd
  | succ m ih =>
    have u' := jet_trim u
    have v' := jet_trim v
    obtain ⟨l, k, e, p⟩ := u
    obtain ⟨l', k', e', p'⟩ := v
    refine ⟨Tendsto.div l l' hd,
      fun n x => k n x / g n x + (-1) * ((h n x / g n x) * (k' n x / g n x)), ?_, ?_⟩
    · have nz := Tendsto.eventually_ne l' hd
      exact ((e.and e').and nz).mono fun t a => by
        rw [show (k t.1 t.2 / g t.1 t.2 + (-1) * ((h t.1 t.2 / g t.1 t.2) *
          (k' t.1 t.2 / g t.1 t.2))) / t.2 =
          (k t.1 t.2 / t.2 * g t.1 t.2 - h t.1 t.2 * (k' t.1 t.2 / t.2)) /
          g t.1 t.2 ^ 2 by
            have hn : g t.1 t.2 ≠ 0 := a.2
            simp only [div_eq_mul_inv]
            field_simp
            ring]
        exact a.1.1.div a.1.2 a.2
    · simpa using jet_add (ih p v' hd)
        (jet_mul (jet_const I m (-1)) (jet_mul (ih u' v' hd) (ih p' v' hd)))
def Good (I : Domains) (r : ℕ) (H : Frame) :=
  ∀ j ≤ r, Jet I r 1 (H j)
noncomputable def mix (r : ℕ) (H : Frame) (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range (r+1), c j * x^j * H j n x
noncomputable def next (a : ℕ → ℝ) (j : ℕ) := ((j+1 : ℕ) : ℝ) * a (j+1)
noncomputable def normalized (r : ℕ) (H : Frame) (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  (∑ j ∈ Finset.range (r+1), c (j+1) * x^(j+1) * (H (j+1) n x / H 0 n x)) + c 0
theorem normalized_zero {r n : ℕ} {H : Frame} {a : ℕ → ℝ} {x : ℝ}
    (hne : H 0 n x ≠ 0) (hz : mix (r+1) H a n x = 0) :
    normalized r H a n x = 0 := by
  unfold mix at hz
  rw [Finset.sum_range_succ'] at hz
  have h := congrArg (fun y => y / H 0 n x) hz
  simp only [add_div, zero_div, pow_zero, mul_one,
    mul_div_cancel_right₀ _ hne] at h
  simpa only [normalized, div_eq_mul_inv, Finset.sum_mul, mul_assoc] using h
theorem term_derivative {x : ℝ} (hx : 0 < x) (j : ℕ) (c k : ℝ) (f : ℝ → ℝ)
    (hf : HasDerivAt f (k/x) x) :
    HasDerivAt (fun y => c * y^(j+1) * f y)
      (((j+1 : ℕ) : ℝ) * c * x^j * (f x + k / ((j+1 : ℕ) : ℝ))) x := by
  have hp := ((hasDerivAt_id' x).pow (j+1)).const_mul c
  have he : c * (↑(j+1) * x ^ (j+1-1) * 1) * f x + c * x ^ (j+1) * (k / x) =
      ((j+1 : ℕ) : ℝ) * c * x^j * (f x + k / ((j+1 : ℕ) : ℝ)) := by
    rw [pow_succ, Nat.add_sub_cancel]
    have hj : ((j+1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [← he]
  exact hp.mul hf
theorem descent {r : ℕ} {H : Frame} (hp : ∀ n, ∀ x ∈ I n, 0 < x)
    (u : Good I (r+1) H) :
    ∃ G : Frame, Good I r G ∧
      ∀ᶠ n in atTop, ∀ x ∈ I n, H 0 n x ≠ 0 ∧ ∀ a : ℕ → ℝ,
        HasDerivAt (normalized r H a n) (mix r G (next a) n x) x := by
  have jets (j : ℕ) : ∃ k : Field, j ≤ r →
      Euler I (fun n x => H (j+1) n x / H 0 n x) k ∧ Jet I r 0 k := by
    by_cases hj : j ≤ r
    · have v := jet_div (u (j+1) (by omega)) (u 0 (by omega)) one_ne_zero
      obtain ⟨k, e⟩ := v.2
      exact ⟨k, fun _ => e⟩
    · exact ⟨fun _ _ => 0, fun h => False.elim (hj h)⟩
  choose K hk using jets
  let G : Frame := fun j n x => H (j+1) n x / H 0 n x + K j n x / ((j+1 : ℕ) : ℝ)
  refine ⟨G, ?_, ?_⟩
  · intro j hj
    have v := jet_trim (jet_div (u (j+1) (by omega)) (u 0 (by omega)) one_ne_zero)
    have p := jet_div (hk j hj).2 (jet_const I r ((j+1 : ℕ) : ℝ)) (by positivity)
    simpa [G] using jet_add v p
  · have all : ∀ᶠ t in along I, ∀ j ∈ Finset.range (r+1),
        HasDerivAt (fun x => H (j+1) t.1 x / H 0 t.1 x) (K j t.1 t.2 / t.2) t.2 := by
      rw [eventually_all_finset]
      exact fun j hj => (hk j (by simpa using Finset.mem_range.mp hj)).1
    have nz := Tendsto.eventually_ne (jet_limit (u 0 (by omega))) one_ne_zero
    apply ((along_iff I _).mp (nz.and all)).mono
    intro n hn x hx
    refine ⟨(hn x hx).1, fun a => ?_⟩
    unfold normalized mix
    apply HasDerivAt.add_const
    apply HasDerivAt.fun_sum
    intro j hj
    exact term_derivative (hp n x hx) j (a (j+1)) (K j n x)
      (fun y => H (j+1) n y / H 0 n y) ((hn x hx).2 j hj)
def Roots (J : Set ℝ) (f : ℝ → ℝ) (p : ℕ) (x : ℕ → ℝ) : Prop :=
  (∀ i < p, x i ∈ J ∧ f (x i) = 0) ∧ ∀ i, i+1 < p → x i < x (i+1)
def Between (p : ℕ) (x y : ℕ → ℝ) := ∀ i < p, y i ∈ Ioo (x i) (x (i+1))
theorem rolle_step {p : ℕ} {J : Set ℝ} {f F g : ℝ → ℝ} {x : ℕ → ℝ}
    (hc : J.OrdConnected) (hx : Roots J f (p+1) x)
    (hz : ∀ t ∈ J, f t = 0 → F t = 0)
    (hd : ∀ t ∈ J, HasDerivAt F (g t) t) :
    ∃ y, Roots J g p y ∧ Between p x y := by
  have sub (i : ℕ) (hi : i < p) : Icc (x i) (x (i+1)) ⊆ J :=
    hc.out (hx.1 i (by omega)).1 (hx.1 (i+1) (by omega)).1
  have gap (i : ℕ) : ∃ t, i < p → t ∈ Ioo (x i) (x (i+1)) ∧ g t = 0 := by
    by_cases hi : i < p
    · have h1 := hx.1 i (by omega)
      have h2 := hx.1 (i+1) (by omega)
      obtain ⟨t, ht, htg⟩ := exists_hasDerivAt_eq_zero (f := F) (f' := g)
        (hx.2 i (by omega))
        (fun z h => (hd z (sub i hi h)).continuousAt.continuousWithinAt)
        ((hz _ h1.1 h1.2).trans (hz _ h2.1 h2.2).symm)
        (fun z h => hd z (sub i hi (Ioo_subset_Icc_self h)))
      exact ⟨t, fun _ => ⟨ht, htg⟩⟩
    · exact ⟨0, fun h => False.elim (hi h)⟩
  choose y hy using gap
  refine ⟨y, ⟨?_, ?_⟩, fun i hi => (hy i hi).1⟩
  · exact fun i hi => ⟨sub i hi (Ioo_subset_Icc_self (hy i hi).1), (hy i hi).2⟩
  · exact fun i hi => lt_trans (hy i (by omega)).1.2 (hy (i+1) hi).1.1
theorem mix_step {r p n : ℕ} {H G : Frame} {x : ℕ → ℝ} {a : ℕ → ℝ}
    (hc : (I n).OrdConnected) (hx : Roots (I n) (mix (r+1) H a n) (p+1) x)
    (hd : ∀ t ∈ I n, H 0 n t ≠ 0 ∧ ∀ b : ℕ → ℝ,
      HasDerivAt (normalized r H b n) (mix r G (next b) n t) t) :
    ∃ y, Roots (I n) (mix r G (next a) n) p y ∧ Between p x y :=
  rolle_step hc hx (fun t ht z => normalized_zero (hd t ht).1 z)
    (fun t ht => (hd t ht).2 a)
theorem zero_bound {r : ℕ} {H : Frame} (hc : ∀ n, (I n).OrdConnected)
    (hp : ∀ n, ∀ x ∈ I n, 0 < x) (u : Good I r H) :
    ∀ᶠ n in atTop, ∀ a x, Roots (I n) (mix r H a n) (r+2) x → ∀ i ≤ r, a i = 0 := by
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
def Cluster (I : Domains) (F : Field) (p : ℕ) (z : ℝ) :=
  ∃ x : ℕ → ℕ → ℝ, (∀ᶠ n in atTop, Roots (I n) (F n) p (x n)) ∧
    ∀ i < p, Tendsto (fun n => x n i) atTop (𝓝 z)
noncomputable def poly (r : ℕ) (c : ℕ → ℝ) (x : ℝ) :=
  ∑ j ∈ Finset.range (r+1), c j * x^j
theorem poly_deriv (r : ℕ) (a : ℕ → ℝ) :
    deriv (poly (r+1) a) = poly r (next a) := by
  have h : poly (r+1) a = fun x =>
      (∑ j ∈ Finset.range (r+1), a (j+1) * x^(j+1)) + a 0 := by
    funext x
    unfold poly
    rw [Finset.sum_range_succ']
    simp
  rw [h]
  funext x
  apply HasDerivAt.deriv
  unfold poly
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro j _
  have e : next a j * x^j = a (j+1) * (↑(j+1) * x^(j+1-1)) := by
    simp only [next, Nat.add_sub_cancel]
    ring
  rw [e]
  exact (hasDerivAt_pow (j+1) x).const_mul _
theorem sample_limit {z : ℝ} {F : Field} (h : Limit I z F) {x : ℕ → ℝ}
    (hx : ∀ᶠ n in atTop, x n ∈ I n) : Tendsto (fun n => F n (x n)) atTop (𝓝 z) := by
  rw [tendsto_def]
  intro U hU
  have he : ∀ᶠ p in along I, F p.1 p.2 ∈ U := h hU
  exact (hx.and ((along_iff I _).mp he)).mono fun n hn => hn.2 _ hn.1
theorem cluster_root {r p : ℕ} {H : Frame} {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ} {z : ℝ}
    (u : Good I r H) (ha : ∀ i ≤ r, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (cl : Cluster I (fun n => mix r H (a n) n) (p+1) z) : poly r b z = 0 := by
  obtain ⟨x, hx, hl⟩ := cl
  have h0 := hx.mono fun n hn => hn.1 0 (by omega)
  have hmix : Tendsto (fun n => mix r H (a n) n (x n 0)) atTop (𝓝 (poly r b z)) := by
    apply tendsto_finsetSum
    intro i hi
    have le : i ≤ r := by simpa using Finset.mem_range.mp hi
    have hf := sample_limit (jet_limit (u i le)) (x := fun n => x n 0)
      (h0.mono fun _ hn => hn.1)
    simpa using ((ha i le).mul ((hl 0 (by omega)).pow i)).mul hf
  have hz : Tendsto (fun n => mix r H (a n) n (x n 0)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr' (h0.mono fun _ hn => hn.2.symm)
  exact tendsto_nhds_unique hmix hz
theorem cluster_step {r p : ℕ} {H : Frame} {a : ℕ → ℕ → ℝ} {z : ℝ}
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ x ∈ I n, 0 < x)
    (u : Good I (r+1) H) (cl : Cluster I (fun n => mix (r+1) H (a n) n) (p+1) z) :
    ∃ G, Good I r G ∧ Cluster I (fun n => mix r G (next (a n)) n) p z := by
  obtain ⟨x, hx, hl⟩ := cl
  obtain ⟨G, hG, hd⟩ := descent hp u
  have pick (n : ℕ) : ∃ y, (Roots (I n) (mix (r+1) H (a n) n) (p+1) (x n) ∧
      ∀ t ∈ I n, H 0 n t ≠ 0 ∧ ∀ c : ℕ → ℝ,
        HasDerivAt (normalized r H c n) (mix r G (next c) n t) t) →
      Roots (I n) (mix r G (next (a n)) n) p y ∧ Between p (x n) y := by
    classical
    by_cases h : Roots (I n) (mix (r+1) H (a n) n) (p+1) (x n) ∧
      ∀ t ∈ I n, H 0 n t ≠ 0 ∧ ∀ c : ℕ → ℝ,
        HasDerivAt (normalized r H c n) (mix r G (next c) n t) t
    · obtain ⟨y, hy⟩ := mix_step (hc n) h.1 h.2
      exact ⟨y, fun _ => hy⟩
    · exact ⟨fun _ => 0, fun u => False.elim (h u)⟩
  choose y hy using pick
  have he := (hx.and hd).mono fun n hn => hy n hn
  refine ⟨G, hG, y, he.mono (fun _ h => h.1), ?_⟩
  intro i hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hl i (by omega)) (hl (i+1) (by omega))
    (he.mono fun n hn => (hn.2 i hi).1.le) (he.mono fun n hn => (hn.2 i hi).2.le)
theorem iterated_zero (j : ℕ) :
    (deriv^[j]) (fun _ : ℝ => (0 : ℝ)) = (fun _ : ℝ => (0 : ℝ)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    exact deriv_const x 0
theorem cluster_multiplicity {r p : ℕ} {H : Frame} {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ} {z : ℝ}
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ x ∈ I n, 0 < x)
    (u : Good I r H) (ha : ∀ i ≤ r, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (cl : Cluster I (fun n => mix r H (a n) n) p z) :
    ∀ j < p, ((deriv^[j]) (poly r b)) z = 0 := by
  intro j
  induction j generalizing r p H a b with
  | zero =>
    cases p with
    | zero => omega
    | succ p => exact fun _ => cluster_root u ha cl
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply]
    cases r with
    | zero =>
      have he : deriv (poly 0 b) = fun _ : ℝ => (0 : ℝ) := by
        have h0 : poly 0 b = fun _ : ℝ => b 0 := by funext t; simp [poly]
        rw [h0]
        funext x
        exact deriv_const x _
      rw [he, iterated_zero]
    | succ r =>
      cases p with
      | zero => omega
      | succ p =>
        obtain ⟨G, hG, cG⟩ := cluster_step hc hp u cl
        rw [poly_deriv]
        apply ih hG _ cG (by omega)
        intro i hi
        exact tendsto_const_nhds.mul (ha (i+1) (by omega))
noncomputable def eulerD (f : Field) : Field := fun n x => x * deriv (f n) x
def Small (I : Domains) (r : ℕ) (f : Field) :=
  (∀ j ≤ r, Limit I 0 ((eulerD^[j]) f)) ∧
  (∀ j < r, ∀ᶠ t in along I, DifferentiableAt ℝ (((eulerD^[j]) f) t.1) t.2)
theorem jet_of_small (hp : ∀ n, ∀ x ∈ I n, 0 < x) (u : Small I m h) :
    Jet I m 0 h := by
  induction m generalizing h with
  | zero => exact u.1 0 (by omega)
  | succ m ih =>
    refine ⟨u.1 0 (by omega), eulerD h, ?_, ih ?_⟩
    · have hpos : ∀ᶠ t in along I, 0 < t.2 :=
        (along_iff I _).mpr (Eventually.of_forall hp)
      refine ((u.2 0 (by omega)).and hpos).mono fun t ht => ?_
      have der : DifferentiableAt ℝ (h t.1) t.2 := ht.1
      rw [eulerD, mul_div_cancel_left₀ _ ht.2.ne']
      exact der.hasDerivAt
    · constructor
      · intro j hj
        rw [← Function.iterate_succ_apply]
        exact u.1 (j+1) (by omega)
      · intro j hj
        rw [← Function.iterate_succ_apply]
        exact u.2 (j+1) (by omega)
theorem good_errors {r : ℕ} {ε : Frame} (hp : ∀ n, ∀ x ∈ I n, 0 < x)
    (small : ∀ i ≤ r, Small I r (ε i)) :
    Good I r (fun i n x => 1 + ε i n x) := by
  intro i hi
  simpa using jet_add (jet_const I r 1) (jet_of_small hp (small i hi))
theorem perturbed_monomials {r : ℕ} {ε : Frame}
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ x ∈ I n, 0 < x)
    (small : ∀ i ≤ r, Small I r (ε i)) :
    (∀ᶠ n in atTop, ∀ (a x : ℕ → ℝ), Roots (I n)
      (fun y => ∑ i ∈ Finset.range (r+1), a i * y^i * (1 + ε i n y)) (r+2) x →
        ∀ i ≤ r, a i = 0) ∧
    (∀ (p : ℕ) (z : ℝ) (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ),
      (∀ i ≤ r, Tendsto (fun n => a n i) atTop (𝓝 (b i))) →
      Cluster I (fun n y => ∑ i ∈ Finset.range (r+1), a n i * y^i * (1 + ε i n y)) p z →
      ∀ j < p, ((deriv^[j]) (poly r b)) z = 0) := by
  have hg := good_errors hp small
  exact ⟨zero_bound hc hp hg, fun _ _ _ _ ha cl => cluster_multiplicity hc hp hg ha cl⟩
end Coupon.RolleZeros
namespace Coupon.RootParam
open Real Set Filter Coupon.LogSwitch
open scoped Topology ContDiff
noncomputable def param (t : ℝ) : ℝ := X (exp t - 1)
noncomputable def back (x : ℝ) : ℝ := (1 - √x)^2 / √x
theorem sqrt_bounds {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < √x ∧ √x < 1 := by
  exact ⟨Real.sqrt_pos.mpr hx.1, by simpa using Real.sqrt_lt_sqrt hx.1.le hx.2⟩
theorem back_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < back x := by
  obtain ⟨hp, hl⟩ := sqrt_bounds hx
  exact div_pos (pow_pos (sub_pos.mpr hl) 2) hp
theorem back_strict : StrictAntiOn back (Ioo (0 : ℝ) 1) := by
  intro x hx z hz h
  obtain ⟨hp, hl⟩ := sqrt_bounds hx
  have ha := Real.sqrt_lt_sqrt hx.1.le h
  have hb := (sqrt_bounds hz).2
  exact div_lt_div₀ ((sq_lt_sq₀ (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hl.le)).mpr
    (sub_lt_sub_left ha 1)) ha.le (sq_nonneg _) hp
theorem X_mem {y : ℝ} (hy : 0 < y) : X y ∈ Ioo (0 : ℝ) 1 :=
  (root_bounds hy).2.2
theorem back_X {y : ℝ} (hy : 0 < y) : back (X y) = y :=
  (root_relations hy).2.2.symm
theorem X_back {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : X (back x) = x :=
  back_strict.injOn (X_mem (back_pos hx)) hx (back_X (back_pos hx))
theorem X_strict : StrictAntiOn X (Ioi (0 : ℝ)) := by
  intro y hy z hz h
  apply (back_strict.lt_iff_gt (X_mem hy) (X_mem hz)).mp
  rwa [back_X hy, back_X hz]
theorem X_image : X '' Ioi (0 : ℝ) = Ioo 0 1 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact X_mem hy
  · intro x hx
    exact ⟨back x, back_pos hx, X_back hx⟩
theorem exp_sub_pos {t : ℝ} (ht : 0 < t) : 0 < exp t - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
theorem param_mem {t : ℝ} (ht : 0 < t) : param t ∈ Ioo (0 : ℝ) 1 :=
  X_mem (exp_sub_pos ht)
theorem param_strict : StrictAntiOn param (Ioi (0 : ℝ)) := by
  intro t ht s hs h
  exact X_strict (exp_sub_pos ht) (exp_sub_pos hs) (sub_lt_sub_right (Real.exp_lt_exp.mpr h) 1)
theorem param_preimage {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < log (back x + 1) ∧ param (log (back x + 1)) = x := by
  have hp := back_pos hx
  refine ⟨Real.log_pos (by linarith), ?_⟩
  rw [param, Real.exp_log (by linarith), add_sub_cancel_right, X_back hx]
theorem param_image : param '' Ioi (0 : ℝ) = Ioo 0 1 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact param_mem ht
  · intro x hx
    exact ⟨log (back x + 1), param_preimage hx⟩
theorem sqrt_smooth {z : ℝ} (hz : 0 < z) : ContDiffAt ℝ ∞ Real.sqrt z := by
  have h : ContDiffAt ℝ ∞ (fun a : ℝ => exp (log a / 2)) z :=
    Real.contDiff_exp.contDiffAt.comp z
      ((Real.contDiffAt_log.mpr hz.ne').div_const 2)
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hz] with a ha
  rw [Real.exp_half, Real.exp_log ha]
theorem X_smooth {y : ℝ} (hy : 0 < y) : ContDiffAt ℝ ∞ X y := by
  have hd : ContDiffAt ℝ ∞ (fun a : ℝ => a^2 + 4*a) y :=
    (contDiffAt_id.pow 2).add (contDiffAt_const.mul contDiffAt_id)
  have hs : ContDiffAt ℝ ∞ (fun a : ℝ => √(a^2 + 4*a)) y :=
    (sqrt_smooth (by positivity)).comp y hd
  have hu : ContDiffAt ℝ ∞ U y := (contDiffAt_id.add hs).div_const 2
  have hv : ContDiffAt ℝ ∞ V y := (contDiffAt_id.sub hs).div_const 2
  exact (hv.div hu (root_bounds hy).1.ne').pow 2
theorem back_smooth {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ ∞ back x := by
  have hs := sqrt_smooth hx
  exact ((contDiffAt_const.sub hs).pow 2).div hs (Real.sqrt_pos.mpr hx).ne'
theorem param_smooth {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ ∞ param t :=
  (X_smooth (exp_sub_pos ht)).comp t (Real.contDiff_exp.contDiffAt.sub contDiffAt_const)
theorem param_smoothOn : ContDiffOn ℝ ∞ param (Ioi (0 : ℝ)) :=
  fun _ ht => (param_smooth ht).contDiffWithinAt
theorem param_continuous : ContinuousOn param (Ioi (0 : ℝ)) :=
  param_smoothOn.continuousOn
theorem X_continuous : ContinuousOn X (Ioi (0 : ℝ)) :=
  fun _ hy => (X_smooth hy).continuousAt.continuousWithinAt
theorem inverse_derivative {y : ℝ} (hy : 0 < y) :
    deriv back (X y) * deriv X y = 1 := by
  have hb := (back_smooth (X_mem hy).1).differentiableAt (by simp)
  have hx := (X_smooth hy).differentiableAt (by simp)
  have h : (back ∘ X) =ᶠ[𝓝 y] id := by
    filter_upwards [eventually_gt_nhds hy] with z hz
    exact back_X hz
  rw [← deriv_comp y hb hx, h.deriv_eq, deriv_id]
theorem X_deriv_neg {y : ℝ} (hy : 0 < y) : deriv X y < 0 := by
  have hd := X_strict.antitoneOn.derivWithin_nonpos (x := y)
  rw [derivWithin_of_mem_nhds (Ioi_mem_nhds hy)] at hd
  apply lt_of_le_of_ne hd
  intro he
  have hh := inverse_derivative hy
  rw [he, mul_zero] at hh
  exact zero_ne_one hh
theorem param_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt param (deriv X (exp t - 1) * exp t) t := by
  have hx := (X_smooth (exp_sub_pos ht)).differentiableAt (by simp)
  exact hx.hasDerivAt.comp t ((Real.hasDerivAt_exp t).sub_const 1)
theorem param_deriv_neg {t : ℝ} (ht : 0 < t) : deriv param t < 0 := by
  rw [(param_deriv ht).deriv]
  exact mul_neg_of_neg_of_pos (X_deriv_neg (exp_sub_pos ht)) (Real.exp_pos t)
theorem param_deriv_ne {t : ℝ} (ht : 0 < t) : deriv param t ≠ 0 :=
  (param_deriv_neg ht).ne
theorem param_at_zero : Tendsto param (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨u, hu, hu'⟩ := exists_between (max_lt (show (0 : ℝ) < 1 by norm_num) hb)
    obtain ⟨t, ht, htu⟩ := (show Ioo (0 : ℝ) 1 ⊆ param '' Ioi 0 from param_image.ge)
      (show u ∈ Ioo (0 : ℝ) 1 from ⟨(max_lt_iff.mp hu).1, hu'⟩)
    have ht' : 0 < t := ht
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds ht').filter_mono nhdsWithin_le_nhds] with z hz hzt
    exact lt_trans (max_lt_iff.mp hu).2 (htu ▸ param_strict hz ht hzt)
  · intro b hb
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    exact lt_trans (param_mem hz).2 hb
theorem param_at_top : Tendsto param atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    exact lt_trans hb (param_mem hz).1
  · intro b hb
    obtain ⟨u, hu, hu'⟩ := exists_between (lt_min hb (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨t, ht, htu⟩ := (show Ioo (0 : ℝ) 1 ⊆ param '' Ioi 0 from param_image.ge)
      (show u ∈ Ioo (0 : ℝ) 1 from ⟨hu, (lt_min_iff.mp hu').2⟩)
    filter_upwards [eventually_gt_atTop t] with z hz
    have hp : 0 < z := lt_trans ht hz
    exact lt_trans (htu ▸ param_strict ht hp hz) (lt_min_iff.mp hu').1
end Coupon.RootParam
namespace Coupon.DiskZeros
open Metric Set
variable {s M : ℝ} {c : ℂ} {f : ℂ → ℂ}
theorem max_closed {K : Set ℂ} (hc : IsClosed K) (hb : Bornology.IsBounded K)
    (hd : DifferentiableOn ℂ f K) (h : ∀ z ∈ frontier K, ‖f z‖ ≤ M) :
    ∀ z ∈ K, ‖f z‖ ≤ M := by
  intro z hz
  exact Complex.norm_le_of_forall_mem_frontier_norm_le hb
    (DifferentiableOn.diffContOnCl (by rwa [hc.closure_eq])) h (subset_closure hz)
theorem remove_one (hs : 0 < s) {a : ℂ} (ha : dist a c ≤ s) (hz : f a = 0)
    (hd : DifferentiableOn ℂ f (closedBall c (5*s)))
    (hb : ∀ z ∈ closedBall c (5*s), ‖f z‖ ≤ M) :
    DifferentiableOn ℂ (dslope f a) (closedBall c (5*s)) ∧
    ∀ z ∈ closedBall c (5*s), ‖dslope f a z‖ ≤ M / (4*s) := by
  have hmem : a ∈ ball c (5*s) := mem_ball.mpr (by linarith)
  have hD := (Complex.differentiableOn_dslope (closedBall_mem_nhds_of_mem hmem)).mpr hd
  refine ⟨hD, max_closed isClosed_closedBall isBounded_closedBall hD ?_⟩
  intro z h
  have hdist := mem_sphere.mp (frontier_closedBall_subset_sphere h)
  have hz' := hb z (mem_closedBall.mpr hdist.le)
  rw [← sub_smul_dslope_of_zero hz z, norm_smul, ← dist_eq_norm_sub] at hz'
  rw [le_div_iff₀ (by positivity : 0 < 4*s), mul_comm]
  exact (mul_le_mul_of_nonneg_right (by linarith [dist_triangle z a c] : 4*s ≤ dist z a)
    (norm_nonneg _)).trans hz'
theorem disk_decay (hs : 0 < s) (Z : Finset ℂ)
    (hd : DifferentiableOn ℂ f (closedBall c (5*s)))
    (hb : ∀ z ∈ closedBall c (5*s), ‖f z‖ ≤ M)
    (hz : ∀ z ∈ Z, dist z c ≤ s ∧ f z = 0) :
    ∀ z ∈ closedBall c s, ‖f z‖ ≤ M / 2^Z.card := by
  classical
  induction Z using Finset.induction_on generalizing f M with
  | empty =>
    intro z h
    simpa using hb z (mem_closedBall.mpr (by linarith [mem_closedBall.mp h]))
  | @insert a Z ha ih =>
    obtain ⟨hda, hza⟩ := hz a (Finset.mem_insert_self _ _)
    obtain ⟨hD, hM⟩ := remove_one hs hda hza hd hb
    have hr (w : ℂ) (hw : w ∈ Z) : dist w c ≤ s ∧ dslope f a w = 0 := by
      obtain ⟨hdw, hzw⟩ := hz w (Finset.mem_insert_of_mem hw)
      have hne : w ≠ a := fun h => ha (h ▸ hw)
      exact ⟨hdw, by rw [dslope_of_ne _ hne, slope_def_module, hzw, hza, sub_zero, smul_zero]⟩
    intro z h
    have hdist : dist z a ≤ 2*s := by
      linarith [mem_closedBall.mp h, dist_triangle z c a, dist_comm c a]
    rw [← sub_smul_dslope_of_zero hza z, norm_smul, ← dist_eq_norm_sub,
      Finset.card_insert_of_notMem ha]
    calc
      _ ≤ 2*s * (M / (4*s) / 2^Z.card) :=
        mul_le_mul hdist (ih hD hM hr z h) (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ]; field_simp; ring
theorem double_disk (hs : 0 < s) (hm : 0 ≤ M) (q : ℕ)
    (hd : DifferentiableOn ℂ f (closedBall c (5*s)))
    (hb : ∀ z ∈ closedBall c (5*s), ‖f z‖ ≤ M)
    (hi : ∀ z ∈ closedBall c s, ‖f z‖ ≤ M / 2^(2*q)) :
    ∀ z ∈ closedBall c (2*s), ‖f z‖ ≤ M / 2^q := by
  let K := closedBall c (4*s) ∩ (ball c s)ᶜ
  let g := fun z : ℂ => f z / (z-c)^q
  have inner (z : ℂ) (hz : z ∈ K) : s ≤ dist z c :=
    not_lt.mp (fun h => hz.2 (mem_ball.mpr h))
  have sub : K ⊆ closedBall c (5*s) := fun z hz =>
    mem_closedBall.mpr (by linarith [mem_closedBall.mp hz.1])
  have d : DifferentiableOn ℂ g K := by
    apply (hd.mono sub).div ((differentiableOn_id.sub_const c).pow q)
    intro z hz
    have hne : z ≠ c := dist_pos.mp (lt_of_lt_of_le hs (inner z hz))
    exact pow_ne_zero _ (sub_ne_zero.mpr hne)
  have bound : ∀ z ∈ K, ‖g z‖ ≤ M / (4*s)^q := by
    apply max_closed (isClosed_closedBall.inter isOpen_ball.isClosed_compl)
      (isBounded_closedBall.subset inter_subset_left) d
    intro z hz
    simp only [g, norm_div, norm_pow, ← dist_eq_norm_sub]
    rcases frontier_inter_subset _ _ hz with ho | hi'
    · have eq := mem_sphere.mp (frontier_closedBall_subset_sphere ho.1)
      rw [eq]
      exact div_le_div_of_nonneg_right (hb z (mem_closedBall.mpr (by linarith))) (by positivity)
    · have hfr := hi'.2
      rw [frontier_compl] at hfr
      have eq := mem_sphere.mp (frontier_ball_subset_sphere hfr)
      rw [eq, show (4*s)^q = 2^(2*q)*s^q by rw [mul_pow, pow_mul]; norm_num, ← div_div]
      exact div_le_div_of_nonneg_right (hi z (mem_closedBall.mpr eq.le)) (by positivity)
  intro z hz
  by_cases h : dist z c < s
  · exact (hi z (mem_closedBall.mpr h.le)).trans (div_le_div_of_nonneg_left hm
      (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))
  · have h2 := mem_closedBall.mp hz
    have hk : z ∈ K := ⟨mem_closedBall.mpr (by linarith), fun p => h (mem_ball.mp p)⟩
    have hh := bound z hk
    simp only [g, norm_div, norm_pow, ← dist_eq_norm_sub] at hh
    have hpos := hs.trans_le (inner z hk)
    calc
      _ ≤ M / (4*s)^q * dist z c ^ q := (div_le_iff₀ (by positivity)).mp hh
      _ ≤ M / (4*s)^q * (2*s)^q := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ dist_nonneg h2 _) (by positivity)
      _ = _ := by
        rw [show (4*s)^q = 2^q*(2*s)^q by rw [← mul_pow]; ring, ← div_div,
          div_mul_cancel₀ _ (by positivity)]
theorem dist_real (x y : ℝ) : dist (x : ℂ) (y : ℂ) = |x-y| := by
  rw [dist_eq_norm_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
theorem step_center {a b x y : ℝ} {k : ℕ} (hs : 0 < s)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (h : |x-y| ≤ (↑(k+1 : ℕ) : ℝ)*s) :
    ∃ t ∈ Icc a b, |t-x| ≤ s ∧ |t-y| ≤ (k : ℝ)*s := by
  rw [Nat.cast_add, Nat.cast_one, add_mul] at h
  have hk : 0 ≤ (k : ℝ)*s := by positivity
  obtain ⟨ha, hb⟩ := hx
  obtain ⟨hc, hd⟩ := hy
  rw [abs_le] at h
  by_cases h1 : |x-y| ≤ s
  · exact ⟨y, ⟨hc, hd⟩, by rwa [abs_sub_comm], by simpa using hk⟩
  · by_cases hxy : x ≤ y
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at h1
      refine ⟨x+s, ?_, ?_, ?_⟩ <;> simp only [mem_Icc, abs_le] <;> constructor <;> linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (not_le.mp hxy).le)] at h1
      refine ⟨x-s, ?_, ?_, ?_⟩ <;> simp only [mem_Icc, abs_le] <;> constructor <;> linarith
theorem chain {a b x y : ℝ} (k q : ℕ) (hs : 0 < s) (hm : 0 ≤ M)
    (hd : ∀ t ∈ Icc a b, DifferentiableOn ℂ f (closedBall (t : ℂ) (5*s)))
    (hb : ∀ t ∈ Icc a b, ∀ z ∈ closedBall (t : ℂ) (5*s), ‖f z‖ ≤ M)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (h : |x-y| ≤ (k : ℝ)*s)
    (hi : ∀ z ∈ closedBall (x : ℂ) s, ‖f z‖ ≤ M / 2^(2^k*q)) :
    ‖f (y : ℂ)‖ ≤ M / 2^q := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, one_mul] at hi
    apply hi
    rw [mem_closedBall, dist_real, abs_sub_comm]
    simpa using h.trans (by simpa using hs.le : (↑(0 : ℕ) : ℝ)*s ≤ s)
  | succ k ih =>
    obtain ⟨t, ht, ht1, ht2⟩ := step_center hs hx hy h
    rw [pow_succ', mul_assoc] at hi
    apply ih ht ht2
    intro z hz
    apply double_disk hs hm _ (hd x hx) (hb x hx) hi
    rw [mem_closedBall]
    have htri := dist_triangle z (t : ℂ) (x : ℂ)
    rw [dist_real] at htri
    linarith [mem_closedBall.mp hz]
theorem disk_count {a b x y C N : ℝ} (k : ℕ) (hs : 0 < s) (hn : 2 ≤ N)
    (hd : ∀ t ∈ Icc a b, DifferentiableOn ℂ f (closedBall (t : ℂ) (5*s)))
    (hb : ∀ t ∈ Icc a b, ∀ z ∈ closedBall (t : ℂ) (5*s), ‖f z‖ ≤ N^C)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (h : |x-y| ≤ (k : ℝ)*s)
    (hl : N^(-C) ≤ ‖f (y : ℂ)‖) (Z : Finset ℂ)
    (hz : ∀ z ∈ Z, dist z (x : ℂ) ≤ s ∧ f z = 0) :
    (Z.card : ℝ) ≤ (2:ℝ)^k * (2*C + 1) / Real.log 2 * Real.log N := by
  have hn' : 0 < N := by linarith
  let q := Z.card / 2^k
  have hq : 2^k*q ≤ Z.card := Nat.mul_div_le _ _
  have small := disk_decay hs Z (hd x hx) (hb x hx) hz
  have bound : N^(-C) ≤ N^C / (2:ℝ)^q := by
    apply hl.trans
    refine chain k q hs (by positivity) hd hb hx hy h ?_
    exact fun z hh => (small z hh).trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_right₀ (by norm_num) hq))
  have hlog := Real.log_le_log (by positivity) bound
  rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hn',
    Real.log_rpow hn', Real.log_pow] at hlog
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn2 := Real.log_le_log (by norm_num) hn
  have hnq : (q:ℝ)+1 ≤ (2*C + 1) / Real.log 2 * Real.log N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h2]
    linarith
  have hc : Z.card < 2^k * (q+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^k)).mp (Nat.lt_succ_self q)
  have hc' : (Z.card : ℝ) < (2 : ℝ)^k * ((q:ℝ)+1) := by exact_mod_cast hc
  exact hc'.le.trans ((mul_le_mul_of_nonneg_left hnq (by positivity : 0 ≤ (2:ℝ)^k)).trans_eq
    (by ring))
theorem cover_count {a b B : ℝ} (k : ℕ) (hs : 0 < s) (hB : 0 ≤ B)
    (hlen : b-a ≤ (k:ℝ)*s) (Z : Finset ℝ) (hz : ∀ z ∈ Z, z ∈ Icc a b)
    (localBound : ∀ x ∈ Icc a b, ∀ T : Finset ℝ, T ⊆ Z →
      (∀ z ∈ T, |z-x| ≤ s) → (T.card : ℝ) ≤ B) :
    (Z.card : ℝ) ≤ ((k:ℝ)+1) * B := by
  induction k generalizing a Z with
  | zero =>
    by_cases hab : a ≤ b
    · have ha := localBound a ⟨le_rfl, hab⟩ Z (Finset.Subset.refl Z) (by
        intro z h
        obtain ⟨h1,h2⟩ := hz z h
        simp only [Nat.cast_zero, zero_mul] at hlen
        rw [abs_le]
        constructor <;> linarith)
      simpa using ha
    · have e : Z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z h =>
        hab ((hz z h).1.trans (hz z h).2)
      simpa [e] using hB
  | succ k ih =>
    by_cases hab : a ≤ b
    · let L := Z.filter (fun z => z ≤ a+s)
      let R := Z.filter (fun z => ¬z ≤ a+s)
      have hl : (L.card : ℝ) ≤ B := by
        apply localBound a ⟨le_rfl, hab⟩ L (Finset.filter_subset _ _)
        intro z h
        obtain ⟨hz', hle⟩ := Finset.mem_filter.mp h
        rw [abs_le]
        constructor <;> linarith [(hz z hz').1]
      have hr : (R.card : ℝ) ≤ ((k:ℝ)+1) * B := by
        apply ih (a := a+s) _ R
        · intro z h
          obtain ⟨hz', hle⟩ := Finset.mem_filter.mp h
          exact ⟨(not_le.mp hle).le, (hz z hz').2⟩
        · exact fun x hx T ht =>
            localBound x ⟨by linarith [hx.1], hx.2⟩ T (ht.trans (Finset.filter_subset _ _))
        · rw [Nat.cast_succ] at hlen
          linarith
      have hcard : L.card + R.card = Z.card := Finset.card_filter_add_card_filter_not _
      rw [← hcard, Nat.cast_add, Nat.cast_succ]
      linarith
    · have e : Z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z h =>
        hab ((hz z h).1.trans (hz z h).2)
      rw [e, Finset.card_empty, Nat.cast_zero]
      positivity
theorem interval_count {a b y C N : ℝ} (k : ℕ) (hs : 0 < s) (hn : 2 ≤ N)
    (hC : 0 ≤ C) (hlen : b-a ≤ (k:ℝ)*s)
    (hd : ∀ t ∈ Icc a b, DifferentiableOn ℂ f (closedBall (t : ℂ) (5*s)))
    (hb : ∀ t ∈ Icc a b, ∀ z ∈ closedBall (t : ℂ) (5*s), ‖f z‖ ≤ N^C)
    (hy : y ∈ Icc a b) (hl : N^(-C) ≤ ‖f (y : ℂ)‖)
    (Z : Finset ℝ) (hz : ∀ z ∈ Z, z ∈ Icc a b ∧ f (z : ℂ) = 0) :
    (Z.card : ℝ) ≤ ((k:ℝ)+1) * ((2:ℝ)^k * (2*C+1) / Real.log 2) * Real.log N := by
  have hn' : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [mul_assoc]
  apply cover_count k hs (by positivity) hlen Z (fun z h => (hz z h).1)
  intro x hx T ht hr
  have hdist : |x-y| ≤ (k : ℝ)*s := by
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have bound := disk_count k hs hn hd hb hx hy hdist hl (T.image Complex.ofReal)
  rw [Finset.card_image_of_injective _ Complex.ofReal_injective] at bound
  apply bound
  intro z hm
  obtain ⟨t, ht', rfl⟩ := Finset.mem_image.mp hm
  rw [dist_real]
  exact ⟨hr t ht', (hz t (ht ht')).2⟩
theorem logarithmic_zero_bound (a b C : ℝ) (hC : 0 ≤ C) (U : Set ℂ)
    (ho : IsOpen U) (hu : ∀ t ∈ Icc a b, (t : ℂ) ∈ U) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℝ, 2 ≤ N → ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f U → (∀ z ∈ U, ‖f z‖ ≤ N^C) →
      (∃ y ∈ Icc a b, N^(-C) ≤ ‖f (y : ℂ)‖) →
      {x : ℝ | x ∈ Icc a b ∧ f (x : ℂ) = 0}.Finite ∧
      ({x : ℝ | x ∈ Icc a b ∧ f (x : ℂ) = 0}.ncard : ℝ) ≤ B * Real.log N := by
  have hc : IsCompact (Complex.ofReal '' Icc a b) :=
    isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨δ, hδ, ht⟩ := hc.exists_cthickening_subset_open ho
    (by rintro _ ⟨x, hx, rfl⟩; exact hu _ hx)
  let s := δ / 5
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨k, hk⟩ := exists_nat_ge ((b-a)/s)
  have hlen : b-a ≤ (k:ℝ)*s := (div_le_iff₀ hs).mp hk
  have sub (t : ℝ) (h : t ∈ Icc a b) : closedBall (t : ℂ) (5*s) ⊆ U := by
    rw [show 5*s = δ by unfold s; ring]
    exact (closedBall_subset_cthickening (mem_image_of_mem Complex.ofReal h) δ).trans ht
  let B := ((k:ℝ)+1) * ((2:ℝ)^k * (2*C+1) / Real.log 2)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨B, by unfold B; positivity, ?_⟩
  rintro N hn f hd hb ⟨y, hy, hl⟩
  let S := {x : ℝ | x ∈ Icc a b ∧ f (x : ℂ) = 0}
  have bound (T : Finset ℝ) (hT : (T : Set ℝ) ⊆ S) : (T.card : ℝ) ≤ B * Real.log N :=
    interval_count k hs hn hC hlen (fun t h => hd.mono (sub t h))
      (fun t h z hz => hb z (sub t h hz)) hy hl T (fun _ hz => hT hz)
  have hfin : S.Finite := by
    by_contra hi
    obtain ⟨m, hm⟩ := exists_nat_gt (B * Real.log N)
    obtain ⟨T, hT, eq⟩ := Set.Infinite.exists_subset_card_eq hi m
    have h := bound T hT
    rw [eq] at h
    exact (not_le.mpr hm) h
  refine ⟨hfin, ?_⟩
  change (S.ncard : ℝ) ≤ _
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact bound _ (by simp)
end Coupon.DiskZeros
namespace Coupon.WordSeries
open Finset Real
noncomputable section
def diff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, a => f a
  | k+1, f, a => diff k f (a+1) - diff k f a
theorem diff_coord (f : ℕ → ℝ) (k a : ℕ) :
    diff (k+1) (fun b => (b:ℝ)*f b) a =
      (a:ℝ) * diff (k+1) f a + (k+1 : ℝ) * diff k f (a+1) := by
  induction k generalizing a with
  | zero => simp [diff]; ring
  | succ k ih =>
    rw [diff, ih, ih]
    simp only [diff]
    push_cast
    ring
theorem diff_one (k a : ℕ) : diff k (fun _ => 1) a = if k = 0 then 1 else 0 := by
  induction k generalizing a with
  | zero => simp [diff]
  | succ k ih => simp [diff, ih]
def stirling : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _+1, 0 => 0
  | d+1, k+1 => (k+1) * stirling d (k+1) + stirling d k
theorem diff_pow (d k : ℕ) : diff k (fun b => (b:ℝ)^d) 0 =
    (k.factorial : ℝ) * (stirling d k : ℝ) := by
  induction d generalizing k with
  | zero =>
    simp only [pow_zero, diff_one, stirling]
    cases k <;> simp
  | succ d ih =>
    cases k with
    | zero => simp [diff, stirling]
    | succ k =>
      simp only [pow_succ']
      rw [diff_coord (fun b => (b:ℝ)^d) k 0, Nat.cast_zero, zero_mul, zero_add,
        show diff k (fun b => (b:ℝ)^d) (0+1) =
          diff (k+1) (fun b => (b:ℝ)^d) 0 + diff k (fun b => (b:ℝ)^d) 0 by
            rw [diff, sub_add_cancel], ih, ih, stirling, Nat.factorial_succ]
      push_cast
      ring
theorem diff_hasSum (k a : ℕ) (t : ℝ) :
    HasSum (fun d : ℕ => diff k (fun b => (b:ℝ)^d) a * t^d / d.factorial)
      (exp ((a:ℝ)*t) * (exp t - 1)^k) := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero, mul_one, Real.exp_eq_exp_ℝ]
    refine (NormedSpace.expSeries_div_hasSum_exp ((a:ℝ)*t)).congr_fun ?_
    intro d
    rw [diff, mul_pow]
  | succ k ih =>
    have e : exp (((a+1:ℕ):ℝ)*t) * (exp t - 1)^k - exp ((a:ℝ)*t) * (exp t - 1)^k =
        exp ((a:ℝ)*t) * (exp t - 1)^(k+1) := by
      rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, pow_succ]
      ring
    rw [← e]
    refine ((ih (a+1)).sub (ih a)).congr_fun ?_
    intro d
    rw [diff, sub_mul, sub_div]
theorem onto_hasSum (k : ℕ) (t : ℝ) :
    HasSum (fun d : ℕ => (k.factorial:ℝ) * (stirling d k : ℝ) * t^d / d.factorial)
      ((exp t - 1)^k) := by
  simpa only [diff_pow, Nat.cast_zero, zero_mul, Real.exp_zero, one_mul] using diff_hasSum k 0 t
def CountLaw (n r : ℕ) (m W : ℕ → ℕ) : Prop :=
  ∀ d, W d = ((List.range (r+1)).map
    (fun j => m j * (n-j).factorial * stirling d (n-j))).sum
def Q (n r : ℕ) (m : ℕ → ℕ) (y : ℝ) :=
  ∑ j ∈ range (r+1), (m j:ℝ) * y^(n-j)
def probability (n : ℕ) (W : ℕ → ℕ) (d : ℕ) := (W d:ℝ) / (n:ℝ)^d
variable {n r : ℕ} {m W : ℕ → ℕ}
theorem law_real (law : CountLaw n r m W) (d : ℕ) :
    (W d:ℝ) = ∑ j ∈ range (r+1), (m j:ℝ) * (n-j).factorial * stirling d (n-j) := by
  rw [law d, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Nat.cast_sum]
  simp only [Nat.cast_mul]
theorem count_hasSum (law : CountLaw n r m W) (t : ℝ) :
    HasSum (fun d : ℕ => (W d:ℝ) * t^d / d.factorial) (Q n r m (exp t - 1)) := by
  let f : ℕ → ℕ → ℝ := fun j d =>
    (m j:ℝ) * (((n-j).factorial:ℝ) * (stirling d (n-j) : ℝ) * t^d / d.factorial)
  have e : ∀ j ∈ range (r+1), HasSum (f j) ((m j:ℝ) * (exp t - 1)^(n-j)) :=
    fun j _ => (onto_hasSum (n-j) t).mul_left _
  refine (hasSum_sum (f := f) e).congr_fun ?_
  intro d
  rw [law_real law d, div_eq_mul_inv, sum_mul, sum_mul]
  apply sum_congr rfl
  intro j _
  unfold f
  ring
theorem probability_hasSum (hn : 0 < n) (law : CountLaw n r m W) (t : ℝ) :
    HasSum (fun d : ℕ => (n:ℝ)^d * probability n W d * t^d / d.factorial)
      (Q n r m (exp t - 1)) := by
  refine (count_hasSum law t).congr_fun ?_
  intro d
  rw [probability, mul_div_cancel₀ _ (pow_ne_zero d (Nat.cast_ne_zero.mpr hn.ne') : (n:ℝ)^d ≠ 0)]
def atom (p : ℝ) (A M : List ℕ) : ℝ :=
  (A.map fun i => if i ∈ M then 1-p else p).prod
theorem atom_formula (p : ℝ) (A M : List ℕ)
    (hm : A.filter (fun i => decide (i ∈ M)) = M) :
    atom p A M = p^(A.length-M.length) * (1-p)^M.length := by
  have h (L : List ℕ) :
      (L.filter fun i => decide (i ∈ M)).length +
      (L.filter fun i => decide (i ∉ M)).length = L.length := by
    induction L with
    | nil => simp
    | cons i L ih => by_cases hi : i ∈ M <;> simp [hi] at ih ⊢ <;> omega
  have c := h A
  rw [hm] at c
  have z : (A.filter fun i => decide (i ∉ M)).length = A.length - M.length := by omega
  have e (L : List ℕ) (w : ℝ) : (L.map fun _ => w).prod = w^L.length := by
    rw [show (fun _ : ℕ => w) = Function.const ℕ w by rfl, List.map_const, List.prod_replicate]
  rw [atom, List.prod_map_ite, hm, e, e, z, mul_comm]
def event (p : ℝ) (A : List ℕ) (L : List (List ℕ)) :=
  (L.map fun M => atom p A M).sum
def hist (L : List (List ℕ)) (j : ℕ) :=
  (L.filter fun M => decide (M.length = j)).length
theorem hist_cons (L : List (List ℕ)) (M : List ℕ) (j : ℕ) :
    (hist (M::L) j : ℝ) = (if M.length = j then 1 else 0) + (hist L j : ℝ) := by
  by_cases h : M.length = j <;> simp [hist, h, add_comm]
theorem by_size (L : List (List ℕ)) (w : ℕ → ℝ)
    (bound : ∀ M ∈ L, M.length ≤ r) :
    (L.map fun M => w M.length).sum = ∑ j ∈ range (r+1), (hist L j:ℝ) * w j := by
  induction L with
  | nil => simp [hist]
  | cons M L ih =>
    have h : M.length ∈ range (r+1) := mem_range.mpr (Nat.lt_succ_of_le (bound M (by simp)))
    rw [List.map_cons, List.sum_cons, ih (fun x hx => bound x (by simp [hx]))]
    simp only [hist_cons, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq, ite_eq_left h]
theorem group_atoms (A : List ℕ) (L : List (List ℕ)) (p : ℝ)
    (hm : ∀ M ∈ L, A.filter (fun i => decide (i ∈ M)) = M)
    (bound : ∀ M ∈ L, M.length ≤ r) :
    event p A L = ∑ j ∈ range (r+1),
      (hist L j:ℝ) * (p^(A.length-j) * (1-p)^j) := by
  rw [← by_size L (fun j => p^(A.length-j) * (1-p)^j) bound, event]
  exact congrArg List.sum (List.map_congr_left fun M hM => atom_formula p A M (hm M hM))
theorem cutoff_length (L : List (List ℕ)) (cut : ∀ j, r < j → hist L j = 0)
    (M : List ℕ) (hM : M ∈ L) : M.length ≤ r := by
  by_contra! h
  have q : 0 < hist L M.length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hM, by simp⟩)
  exact q.ne' (cut M.length h)
theorem exp_atom (t : ℝ) (j : ℕ) (hj : j ≤ n) :
    (1-exp (-t))^(n-j) * (1-(1-exp (-t)))^j =
      exp (-(n:ℝ)*t) * (exp t - 1)^(n-j) := by
  have h : 1-exp (-t) = exp (-t) * (exp t - 1) := by
    rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [sub_sub_cancel, h, mul_pow, neg_mul, ← mul_neg, Real.exp_natCast_mul n (-t)]
  have z : exp (-t)^n = exp (-t)^(n-j) * exp (-t)^j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  rw [z]
  ring
theorem keep_range {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1-exp (-t) ∧ 1-exp (-t) ≤ 1 := by
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)),
    sub_le_self _ (Real.exp_pos _).le⟩
theorem event_formula (A : List ℕ) (L : List (List ℕ))
    (hm : ∀ M ∈ L, A.filter (fun i => decide (i ∈ M)) = M)
    (counts : ∀ j, hist L j = m j) (cut : ∀ j, r < j → m j = 0)
    (hr : r ≤ A.length) (t : ℝ) :
    event (1-exp (-t)) A L = exp (-(A.length:ℝ)*t) * Q A.length r m (exp t - 1) := by
  have bound := cutoff_length L (r := r) (fun j hj => (counts j).trans (cut j hj))
  rw [group_atoms A L _ hm bound, Q, mul_sum]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  rw [counts j, exp_atom t j (show j ≤ A.length by omega)]
  ring
theorem Q_by_support (n : ℕ) (L : List (List ℕ)) (counts : ∀ j, hist L j = m j)
    (cut : ∀ j, r < j → m j = 0) (y : ℝ) :
    Q n r m y = (L.map fun M => y^(n-M.length)).sum := by
  have bound := cutoff_length L (r := r) (fun j hj => (counts j).trans (cut j hj))
  rw [by_size L (fun j => y^(n-j)) bound, Q]
  simp only [counts]
theorem atom_nonneg {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (A M : List ℕ) :
    0 ≤ atom p A M := by
  induction A with
  | nil => simp [atom]
  | cons x A ih =>
    change 0 ≤ (if x ∈ M then 1-p else p) * atom p A M
    exact mul_nonneg (by split; exact sub_nonneg.mpr hq; exact hp) ih
theorem event_total (sets : List ℕ → List (List ℕ))
    (base : sets [] = [[]])
    (step : ∀ x A, sets (x::A) = sets A ++ (sets A).map (x :: ·))
    (sub : ∀ A M, M ∈ sets A → M.Sublist A)
    (A : List ℕ) (ha : A.Nodup) (p : ℝ) :
    event p A (sets A) = 1 := by
  unfold event
  induction A with
  | nil => simp [base, atom]
  | cons x A ih =>
    obtain ⟨hx,ha⟩ := List.nodup_cons.mp ha
    have h₀ : ((sets A).map fun M => atom p (x::A) M) =
        (sets A).map fun M => p * atom p A M := by
      apply List.map_congr_left
      intro M hM
      have h : x ∉ M := fun e => hx ((sub _ _ hM).subset e)
      simp [atom,h]
    have h₁ : (fun M => atom p (x::A) M) ∘ (x :: ·) = fun M => (1-p) * atom p A M := by
      funext M
      have t : atom p A (x::M) = atom p A M := by
        apply congrArg List.prod
        apply List.map_congr_left
        intro i hi
        have ne : i ≠ x := by intro e; exact hx (e ▸ hi)
        simp [ne]
      change (if x ∈ x::M then 1-p else p) * atom p A (x::M) = _
      simp [t]
    rw [step, List.map_append, List.sum_append, List.map_map, h₀, h₁,
      List.sum_map_mul_left, List.sum_map_mul_left, ih ha]
    ring
end
end Coupon.WordSeries
