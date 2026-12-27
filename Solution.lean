module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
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
namespace Coupon.CauchyGrid
open Finset Metric
open scoped Real
noncomputable section
def weight (s : Finset ℕ) (x : ℕ → ℂ) (i : ℕ) : ℂ :=
  ∏ j ∈ s.erase i, (-x j) / (x i - x j)
theorem partial_fraction {x : ℕ → ℂ} (hx : Function.Injective x) (s : Finset ℕ)
    (z : ℂ) (hz : ∀ i ∈ s, z ≠ x i) :
    (∏ j ∈ s, (-x j) / (z - x j)) =
      1 - ∑ i ∈ s, weight s x i * (z / (z - x i)) := by
  induction s using Finset.induction_on generalizing z with
  | empty => simp
  | @insert a s ha ih =>
    have hza := sub_ne_zero.mpr (hz a (mem_insert_self _ _))
    have hxs (i : ℕ) (hi : i ∈ s) : x a ≠ x i := fun e => ha (hx e ▸ hi)
    have hzs (i : ℕ) (hi : i ∈ s) : z ≠ x i := hz i (mem_insert_of_mem hi)
    have hw : weight (insert a s) x a =
        1 - ∑ i ∈ s, weight s x i * (x a / (x a - x i)) := by
      rw [weight, erase_insert ha, ih (x a) hxs]
    rw [prod_insert ha, ih z hzs, sum_insert ha, hw, mul_sub, mul_one, sub_mul, one_mul,
        ← sub_sub, sub_sub_eq_add_sub, mul_sum, sum_mul]
    have hi : ∀ i ∈ s, weight (insert a s) x i * (z / (z - x i)) =
        weight s x i * (x a / (x a - x i)) * (z / (z - x a)) +
        -x a / (z - x a) * (weight s x i * (z / (z - x i))) := by
      intro i hi
      have hia : i ≠ a := fun e => ha (e ▸ hi)
      have hd := sub_ne_zero.mpr (hxs i hi)
      have hd' := sub_ne_zero.mpr (hzs i hi)
      rw [weight, erase_insert_of_ne hia.symm, prod_insert (fun h => ha (mem_erase.mp h).2),
        weight, ← neg_sub (x a) (x i)]
      field_simp
      ring
    rw [sum_congr rfl hi, sum_add_distrib]
    have he : -x a / (z - x a) = 1 - z / (z - x a) := by field_simp; ring
    rw [he]
    ring
theorem circle_sum (s : Finset ℕ) (g : ℕ → ℂ → ℂ)
    (hg : ∀ i ∈ s, ContinuousOn (g i) (sphere 0 (1/2))) :
    ContinuousOn (fun z => ∑ i ∈ s, g i z) (sphere 0 (1/2)) ∧
    (∮ z in C(0, 1/2), ∑ i ∈ s, g i z) = ∑ i ∈ s, ∮ z in C(0, 1/2), g i z := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨continuousOn_const, by simp [circleIntegral]⟩
  | @insert a s ha ih =>
    obtain ⟨hc, he⟩ := ih (fun i hi => hg i (mem_insert_of_mem hi))
    have hb := hg a (mem_insert_self _ _)
    simp_rw [sum_insert ha]
    exact ⟨hb.add hc, (circleIntegral.integral_add
      (hb.circleIntegrable (by norm_num)) (hc.circleIntegrable (by norm_num))).trans
      (by rw [he])⟩
theorem integral_error {x : ℕ → ℂ} (hx : Function.Injective x) (s : Finset ℕ)
    (hs : ∀ i ∈ s, ‖x i‖ ≤ 1/16) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (closedBall 0 (1/2))) :
    (∮ z in C(0, 1/2), (∏ j ∈ s, -x j / (z - x j)) * (z⁻¹ * f z)) =
      (2 * (π : ℂ) * Complex.I) * (f 0 - ∑ i ∈ s, weight s x i * f (x i)) := by
  let g (i : ℕ) (z : ℂ) := weight s x i * ((z - x i)⁻¹ * f z)
  have hc := hd.continuousOn.mono sphere_subset_closedBall
  have hn (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (1/2)) : ‖z‖ = 1/2 := by
    simpa using mem_sphere.mp hz
  have h0 (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (1/2)) : z ≠ 0 := by
    intro e
    simpa [e] using hn z hz
  have he (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (1/2)) (i : ℕ) (hi : i ∈ s) : z ≠ x i := by
    intro e
    linarith [hs i hi, show ‖x i‖ = 1/2 by rw [← e, hn z hz]]
  obtain ⟨hcont, hsum⟩ := circle_sum s g fun i hi => continuousOn_const.mul
    (((continuousOn_id.sub continuousOn_const).inv₀ (fun z hz =>
      sub_ne_zero.mpr (he z hz i hi))).mul hc)
  have hint : CircleIntegrable (fun z : ℂ => z⁻¹ * f z) 0 (1/2) := ((continuousOn_id.inv₀ h0).mul hc).circleIntegrable (by norm_num)
  have cv {a : ℂ} (ha : ‖a‖ < 1/2) :
      (∮ z in C(0, 1/2), (z-a)⁻¹ * f z) = 2 * (π : ℂ) * Complex.I * f a :=
    hd.circleIntegral_sub_inv_smul (mem_ball.mpr (by simpa using ha))
  have cv0 := cv (a := 0) (by norm_num)
  simp only [sub_zero] at cv0
  trans ∮ z in C(0, 1/2), z⁻¹ * f z - ∑ i ∈ s, g i z
  · apply circleIntegral.integral_congr (by norm_num)
    intro z hz
    dsimp only
    rw [partial_fraction hx s z (he z hz), sub_mul, one_mul, sum_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    dsimp only [g]
    have := h0 z hz
    rw [mul_assoc, div_eq_mul_inv]
    field_simp
  · rw [circleIntegral.integral_sub hint (hcont.circleIntegrable (by norm_num)), hsum,
      cv0, mul_sub, mul_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    dsimp only [g]
    rw [circleIntegral.integral_const_mul, cv (a := x i) (by linarith [hs i hi])]
    ring
theorem remainder {x : ℕ → ℂ} (hx : Function.Injective x) (s : Finset ℕ)
    (hs : ∀ i ∈ s, ‖x i‖ ≤ 1/16) {f : ℂ → ℂ} {M : ℝ}
    (hd : DifferentiableOn ℂ f (closedBall 0 (1/2)))
    (hb : ∀ z ∈ sphere (0 : ℂ) (1/2), ‖f z‖ ≤ M) :
    ‖f 0 - ∑ i ∈ s, weight s x i * f (x i)‖ ≤ M / 7 ^ s.card := by
  let G (z : ℂ) := (∏ j ∈ s, -x j / (z - x j)) * (z⁻¹ * f z)
  have bd (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (1/2)) :
      ‖G z‖ ≤ (1/7)^s.card * ((1/2 : ℝ)⁻¹ * M) := by
    have hn : ‖z‖ = 1/2 := by simpa using mem_sphere.mp hz
    dsimp only [G]
    rw [norm_mul, norm_prod, norm_mul, norm_inv, hn, ← prod_const]
    refine mul_le_mul (prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
      (mul_le_mul_of_nonneg_left (hb z hz) (by norm_num)) (by positivity)
      (prod_nonneg fun _ _ => by norm_num)
    intro i hi
    rw [norm_div, norm_neg]
    have h := hs i hi
    have h' := norm_sub_norm_le z (x i)
    rw [div_le_iff₀ (by linarith : 0 < ‖z - x i‖)]
    linarith
  have H := circleIntegral.norm_integral_le_of_norm_le_const (by norm_num) bd
  dsimp only [G] at H
  rw [integral_error hx s hs hd, norm_mul, norm_mul, norm_mul,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_ofNat, mul_one] at H
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * π)
  exact H.trans_eq (by rw [div_pow, one_pow]; field_simp)
end
end Coupon.CauchyGrid
namespace Coupon.GridWeights
open Finset CauchyGrid
noncomputable section
def point (m i : ℕ) : ℝ := ((m : ℝ) + i) / (32 * m)
def node (m i : ℕ) : ℂ := point m i
theorem node_inj {m : ℕ} (hm : 0 < m) : Function.Injective (node m) := by
  intro i j h
  have eq := Complex.ofReal_injective h
  unfold point at eq
  have e := (div_left_inj₀ (by positivity : (32 : ℝ) * m ≠ 0)).mp eq
  exact Nat.cast_injective (add_left_cancel e)
theorem point_bounds {m i : ℕ} (hm : 0 < m) (hi : i ∈ range (m+1)) :
    1/32 ≤ point m i ∧ point m i ≤ 1/16 := by
  have le : (i : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
  unfold point
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith
theorem distance_prod {m i : ℕ} (hi : i ≤ m) :
    (∏ j ∈ (range (m+1)).erase i, |(i : ℝ) - j|) = i.factorial * ((m-i).factorial : ℝ) := by
  let d (j : ℕ) := if j = i then (1:ℝ) else |(i:ℝ) - j|
  have H (k : ℕ) : (∏ j ∈ range k, ((j:ℝ)+1)) = k.factorial := by
    exact_mod_cast prod_range_add_one_eq_factorial k
  have left : (∏ j ∈ range i, d j) = i.factorial := by
    rw [← H, ← prod_range_reflect d i]
    apply prod_congr rfl
    intro j hj
    have lt := mem_range.mp hj
    have sub : i - 1 - j < i := by omega
    have eq : ((i - 1 - j:ℕ):ℝ) + ((j:ℝ)+1) = i := by
      exact_mod_cast (show i - 1 - j + (j + 1) = i by omega)
    simp only [d, ite_eq_right sub.ne]
    rw [abs_of_nonneg (by linarith)]
    linarith
  have right : (∏ j ∈ range (m-i), d (i+1+j)) = (m-i).factorial := by
    rw [← H]
    apply prod_congr rfl
    intro j _
    simp only [d, ite_eq_right (show i+1+j ≠ i by omega), Nat.cast_add, Nat.cast_one]
    rw [abs_of_nonpos (by linarith)]
    ring
  trans ∏ j ∈ range (m+1), d j
  · rw [← prod_erase_mul _ d (show i ∈ range (m+1) by simp [hi]), show d i = 1 by simp [d], mul_one]
    exact prod_congr rfl fun j hj => (ite_eq_right (mem_erase.mp hj).1).symm
  · rw [show m+1 = i+1+(m-i) by omega, prod_range_add, prod_range_succ, left, right]
    simp [d]
theorem weight_bound {m i : ℕ} (hm : 0 < m) (hi : i ∈ range (m+1)) :
    ‖weight (range (m+1)) (node m) i‖ ≤
      (2 * (m:ℝ))^m / m.factorial * m.choose i := by
  have le : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have he (j : ℕ) :
      ‖-node m j / (node m i - node m j)‖ = ((m:ℝ) + j) / |(i:ℝ) - j| := by
    rw [norm_div, norm_neg, node, node, ← Complex.ofReal_sub, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, point, point, ← sub_div,
        add_sub_add_left_eq_sub, abs_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)+j),
        div_div_div_cancel_right₀ (by positivity)]
  have fac : (m.choose i : ℝ) * i.factorial * (m-i).factorial = m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
  have hmf : 0 < (m.factorial:ℝ) := by positivity
  have hif : 0 < (i.factorial:ℝ) := by positivity
  have hdf : 0 < ((m-i).factorial:ℝ) := by positivity
  rw [weight, norm_prod]
  simp_rw [he]
  rw [prod_div_distrib, distance_prod le]
  calc
    _ ≤ (∏ _j ∈ (range (m+1)).erase i, 2 * (m:ℝ)) /
        (i.factorial * ((m-i).factorial:ℝ)) := by
      refine div_le_div_of_nonneg_right (prod_le_prod₀ (fun _ _ => by positivity) ?_) (by positivity)
      intro j hj
      have hh : (j:ℝ) ≤ m := by
        exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp (mem_erase.mp hj).2)
      linarith
    _ = _ := by
      rw [prod_const, card_erase_of_mem hi, card_range, Nat.add_sub_cancel]
      field_simp
      rw [← fac]
      ring
theorem total {m : ℕ} (hm : 0 < m) :
    (∑ i ∈ range (m+1), ‖weight (range (m+1)) (node m) i‖) ≤
      (4 * Real.exp 1)^m := by
  have sm : (∑ i ∈ range (m+1), (m.choose i:ℝ)) = 2^m := by
    exact_mod_cast Nat.sum_range_choose m
  calc
    _ ≤ ∑ i ∈ range (m+1), (2 * (m:ℝ))^m / m.factorial * m.choose i :=
      sum_le_sum (fun _ hi => weight_bound hm hi)
    _ = 4^m * ((m:ℝ)^m / m.factorial) := by
      rw [← mul_sum, sm, mul_pow, show (4:ℝ) = 2*2 by norm_num, mul_pow]
      ring
    _ ≤ 4^m * Real.exp m :=
      mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) _) (by positivity)
    _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul, mul_one]
theorem at_origin {m : ℕ} (hm : 0 < m) {f : ℂ → ℂ} {M δ : ℝ}
    (hd : DifferentiableOn ℂ f (Metric.closedBall 0 (1/2)))
    (hb : ∀ z ∈ Metric.sphere (0 : ℂ) (1/2), ‖f z‖ ≤ M)
    (hδ : 0 ≤ δ) (small : ∀ i ∈ range (m+1), ‖f (node m i)‖ ≤ δ) :
    ‖f 0‖ ≤ M / 7^(m+1) + (4 * Real.exp 1)^m * δ := by
  have hs (i : ℕ) (hi : i ∈ range (m+1)) : ‖node m i‖ ≤ 1/16 := by
    obtain ⟨h,h'⟩ := point_bounds hm hi
    rw [node, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < point m i)]
    exact h'
  have h := remainder (node_inj hm) _ hs hd hb
  rw [card_range] at h
  calc
    _ ≤ _ := norm_le_norm_sub_add (f 0)
      (∑ i ∈ range (m+1), weight (range (m+1)) (node m) i * f (node m i))
    _ ≤ _ := by
      refine add_le_add h ((norm_sum_le _ _).trans ?_)
      apply le_trans _ (mul_le_mul_of_nonneg_right (total hm) hδ)
      rw [sum_mul]
      exact sum_le_sum fun i hi => by rw [norm_mul]; gcongr; exact small i hi
theorem degree_bounds {n : ℝ} (hn : 8 ≤ n) :
    ∃ m : ℕ, 0 < m ∧ m+1 = ⌈3 * Real.log n⌉₊ ∧
    n^3 ≤ (7:ℝ)^(m+1) ∧ (4 * Real.exp 1)^m ≤ n^9 := by
  have hn' : 0 < n := by linarith
  have e : Real.exp 1 ≤ 4 := by
    have h := Real.exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
    have p := Real.exp_pos (1/2)
    rw [show (1:ℝ) = 1/2+1/2 by norm_num, Real.exp_add]
    nlinarith
  have hl : 1 < Real.log n := by
    apply Real.exp_strictMono.lt_iff_lt.mp
    rw [Real.exp_log hn']
    linarith
  let p := ⌈3 * Real.log n⌉₊
  have hu : (p:ℝ) < 3 * Real.log n + 1 := Nat.ceil_lt_add_one (by linarith)
  have hd : 3 * Real.log n ≤ (p:ℝ) := Nat.le_ceil _
  have hp : 1 < p := by exact_mod_cast (show (1:ℝ) < p by linarith)
  let m := p - 1
  have eq : m+1 = p := by omega
  have hm : (m:ℝ) + 1 = p := by exact_mod_cast eq
  refine ⟨m, by omega, eq, ?_, ?_⟩
  · calc
      _ = Real.exp ((3:ℕ) * Real.log n) := by
        rw [Real.exp_natCast_mul, Real.exp_log hn']
      _ ≤ Real.exp (((m+1:ℕ):ℝ) * 1) := by
        apply Real.exp_le_exp.mpr
        push_cast
        linarith
      _ ≤ _ := by
        rw [Real.exp_natCast_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) _
  · have d : 4 * Real.exp 1 ≤ Real.exp 3 := by
      rw [show (3:ℝ) = 1+1+1 by norm_num, Real.exp_add, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (by nlinarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
    calc
      _ ≤ (Real.exp 3)^m := pow_le_pow_left₀ (by positivity) d _
      _ = Real.exp ((m:ℝ) * 3) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp ((9:ℕ) * Real.log n) := Real.exp_le_exp.mpr (by push_cast; linarith)
      _ = _ := by rw [Real.exp_natCast_mul, Real.exp_log hn']
theorem detect {n : ℝ} (hn : 8 ≤ n) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (Metric.closedBall 0 (1/2)))
    (hb : ∀ z ∈ Metric.sphere (0 : ℂ) (1/2), ‖f z‖ ≤ 4*n)
    (h0 : 1 ≤ ‖f 0‖) :
    ∃ r : ℝ, 1/32 ≤ r ∧ r ≤ 1/16 ∧ 1/n^10 ≤ ‖f (r:ℂ)‖ := by
  obtain ⟨m,hm,_,h₁,h₂⟩ := degree_bounds hn
  have hn' : 0 < n := by linarith
  by_contra! H
  have h := at_origin hm hd hb (by positivity : 0 ≤ 1/n^10)
    (fun i hi => (H (point m i) (point_bounds hm hi).1 (point_bounds hm hi).2).le)
  have hq := h.trans (add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) h₁)
    (mul_le_mul_of_nonneg_right h₂ (by positivity)))
  have ha : 4*n/n^3 ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ n^2-16 by nlinarith) hn'.le]
  have he : n^9*(1/n^10) = 1/n := by field_simp
  rw [he] at hq
  linarith [show 1/n ≤ 1/8 by gcongr]
end
end Coupon.GridWeights
namespace Coupon.LogContrast
open Metric
noncomputable section
def quotient := dslope (fun z : ℂ => Complex.log (1+z)) 0
theorem derivative (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (1/2)) :
    HasDerivAt (fun w : ℂ => Complex.log (1+w)) (1/(1+z)) z := by
  have h : ‖z‖ ≤ 1/2 := by simpa using mem_closedBall.mp hz
  apply ((hasDerivAt_id' z).const_add 1).clog
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  simp only [Complex.add_re, Complex.one_re]
  linarith [(abs_le.mp ((Complex.abs_re_le_norm z).trans h)).1]
theorem at_zero : quotient 0 = 1 := by
  rw [quotient, dslope_same, (derivative 0 (mem_closedBall_self (by norm_num))).deriv]
  norm_num
theorem regular : DifferentiableOn ℂ quotient (closedBall 0 (1/2)) := by
  apply (Complex.differentiableOn_dslope (closedBall_mem_nhds _ (by norm_num))).mpr
  exact fun z hz => (derivative z hz).differentiableAt.differentiableWithinAt
theorem cancel (z : ℂ) : z * quotient z = Complex.log (1+z) := by
  simpa [quotient] using sub_smul_dslope_of_zero
    (f := fun w : ℂ => Complex.log (1+w)) (a := 0) (by simp) z
theorem bound (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (1/2)) : ‖quotient z‖ ≤ 2 := by
  by_cases he : z = 0
  · rw [he, at_zero, norm_one]; norm_num
  have bd (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) (1/2)) : ‖1/(1+w)‖ ≤ 2 := by
    have h : ‖w‖ ≤ 1/2 := by simpa using mem_closedBall.mp hw
    have h' := norm_sub_norm_le (1:ℂ) (-w)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h'
    rw [norm_div, norm_one, div_le_iff₀ (by linarith : 0 < ‖1+w‖)]
    linarith
  have B := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (derivative w hw).hasDerivWithinAt) bd (convex_closedBall 0 (1/2))
    (mem_closedBall_self (by norm_num)) hz
  simp only [add_zero, Complex.log_one, sub_zero, ← cancel z, norm_mul] at B
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr he)
  exact B.trans_eq (mul_comm _ _)
def series (k : ℕ) (l : List ℕ) (z : ℂ) :=
  (l.map fun i => z^(i-k) * quotient (z^i)).sum
theorem inside {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (1/2)) {i : ℕ} (hi : 0 < i) :
    z^i ∈ closedBall (0 : ℂ) (1/2) := by
  have h : ‖z‖ ≤ 1/2 := by simpa using mem_closedBall.mp hz
  rw [mem_closedBall, dist_zero_right, norm_pow]
  exact (pow_le_of_le_one (norm_nonneg _) (by linarith) hi.ne').trans h
theorem series_regular (k : ℕ) (l : List ℕ) (hl : ∀ i ∈ l, 0 < i) :
    DifferentiableOn ℂ (series k l) (closedBall 0 (1/2)) := by
  induction l with
  | nil => exact differentiableOn_const _
  | cons a l ih =>
    have ha := hl a (by simp)
    exact ((differentiableOn_id.pow (a-k)).mul
      (regular.comp (differentiableOn_id.pow a) (fun _ hz => inside hz ha))).add
      (ih (fun i hi => hl i (by simp [hi])))
theorem series_norm (k : ℕ) (l : List ℕ) (hl : ∀ i ∈ l, 0 < i)
    (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (1/2)) : ‖series k l z‖ ≤ 2 * l.length := by
  induction l with
  | nil => simp [series]
  | cons a l ih =>
    have h : ‖z‖ ≤ 1/2 := by simpa using mem_closedBall.mp hz
    have h₁ := ih (fun i hi => hl i (by simp [hi]))
    have h₂ := bound (z^a) (inside hz (hl a (by simp)))
    change ‖z^(a-k) * quotient (z^a) + series k l z‖ ≤ _
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_pow, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h₃ := mul_le_mul (pow_le_one₀ (norm_nonneg z) (by linarith : ‖z‖ ≤ 1) (n := a-k))
      h₂ (norm_nonneg _) zero_le_one
    linarith
theorem series_zero {k : ℕ} (hk : 0 < k) (l : List ℕ) (hl : ∀ i ∈ l, k ≤ i) :
    series k l 0 = l.count k := by
  induction l with
  | nil => simp [series]
  | cons a l ih =>
    have ha := hl a (by simp)
    change (0:ℂ)^(a-k) * quotient (0^a) + series k l 0 = _
    rw [ih (fun i hi => hl i (by simp [hi])), List.count_cons, Nat.cast_add]
    rcases ha.eq_or_lt with rfl | lt
    · simp [zero_pow hk.ne', at_zero, add_comm]
    · simp [lt.ne', zero_pow (show a-k ≠ 0 by omega)]
def factors (l : List ℕ) (r : ℝ) := (l.map fun j => 1 + r^j).prod
theorem factors_one (l : List ℕ) {r : ℝ} (hr : 0 ≤ r) : 1 ≤ factors l r := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    change 1 ≤ (1+r^a)*factors l r
    exact one_le_mul_of_one_le_of_one_le (by simp [pow_nonneg hr]) ih
theorem series_real (k : ℕ) (l : List ℕ) (hl : ∀ i ∈ l, k ≤ i)
    {r : ℝ} (hr : 0 < r) :
    (r:ℂ)^k * series k l (r:ℂ) = (Real.log (factors l r) : ℂ) := by
  induction l with
  | nil => simp [series, factors]
  | cons a l ih =>
    have h := ih (fun i hi => hl i (by simp [hi]))
    have hp : 0 < factors l r := lt_of_lt_of_le zero_lt_one (factors_one l hr.le)
    change (r:ℂ)^k * ((r:ℂ)^(a-k) * quotient ((r:ℂ)^a) + series k l r) =
      (Real.log ((1+r^a) * factors l r) : ℂ)
    rw [mul_add, h, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (hl a (by simp)),
      cancel, Real.log_mul (by positivity) hp.ne', Complex.ofReal_add,
      Complex.ofReal_log (by positivity : 0 ≤ 1 + r^a)]
    push_cast
    rfl
theorem counts {a b : ℕ} (hne : a ≠ b) : 1 ≤ ‖(a:ℂ) - b‖ := by
  have h : (a:ℂ) - b = (((a:ℝ)-b:ℝ):ℂ) := by push_cast; rfl
  rw [h, Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hne with lt|gt
  · exact (show (1:ℝ) ≤ -((a:ℝ)-b) by
      linarith [show (a:ℝ) + 1 ≤ b by exact_mod_cast lt]).trans (neg_le_abs _)
  · exact (show (1:ℝ) ≤ (a:ℝ)-b by
      linarith [show (b:ℝ) + 1 ≤ a by exact_mod_cast gt]).trans (le_abs_self _)
theorem detect {k n : ℕ} (hk : 0 < k) (hn : 8 ≤ n)
    (l r : List ℕ) (hl : ∀ i ∈ l, k ≤ i) (hr : ∀ i ∈ r, k ≤ i)
    (hl' : l.length ≤ n) (hr' : r.length ≤ n) (hne : l.count k ≠ r.count k) :
    ∃ w : ℝ, 1/32 ≤ w ∧ w ≤ 1/16 ∧
      w^k * (1/(n:ℝ)^10) ≤ |Real.log (factors l w) - Real.log (factors r w)| := by
  have a (i : ℕ) (hi : i ∈ l) := hk.trans_le (hl i hi)
  have b (i : ℕ) (hi : i ∈ r) := hk.trans_le (hr i hi)
  let f (z : ℂ) := series k l z - series k r z
  have hd : DifferentiableOn ℂ f (closedBall 0 (1/2)) :=
    (series_regular k l a).sub (series_regular k r b)
  have hb (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (1/2)) : ‖f z‖ ≤ 4*(n:ℝ) := by
    apply (norm_sub_le _ _).trans
    have h₁ := series_norm k l a z (sphere_subset_closedBall hz)
    have h₂ := series_norm k r b z (sphere_subset_closedBall hz)
    linarith [show (l.length:ℝ) ≤ n by exact_mod_cast hl',
      show (r.length:ℝ) ≤ n by exact_mod_cast hr']
  have h₀ : 1 ≤ ‖f 0‖ := by
    rw [show f 0 = (l.count k:ℂ) - r.count k by
      dsimp only [f]; rw [series_zero hk l hl, series_zero hk r hr]]
    exact counts hne
  obtain ⟨w,h₁,h₂,h⟩ := GridWeights.detect (by exact_mod_cast hn) hd hb h₀
  have hw : 0 < w := by linarith
  refine ⟨w,h₁,h₂,?_⟩
  have e : (w:ℂ)^k * f w =
      ((Real.log (factors l w) - Real.log (factors r w) : ℝ) : ℂ) := by
    dsimp only [f]
    rw [mul_sub, series_real k l hl hw, series_real k r hr hw, Complex.ofReal_sub]
  have t := congrArg norm e
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw,
      Complex.norm_real, Real.norm_eq_abs] at t
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ w^k)).trans_eq t
end
end Coupon.LogContrast
namespace Coupon.ContrastField
open LogContrast LogSwitch Real
noncomputable section
def tilt (w : ℝ) := log (1+(1-w)^2 / w)
theorem roots {w : ℝ} (hl : 1/32 ≤ w) (hh : w ≤ 1/16) :
    log 13 ≤ tilt w ∧ tilt w ≤ log 33 ∧ 0 < exp (tilt w)-1 ∧
    V (exp (tilt w)-1) = -w * U (exp (tilt w)-1) ∧
    exp (tilt w)-1 = U (exp (tilt w)-1)^2 * w := by
  have hw : 0 < w := by linarith
  let y := (1-w)^2/w
  have ha : 12 ≤ y := by
    dsimp only [y]
    rw [le_div_iff₀ hw]
    nlinarith
  have hb : y ≤ 32 := by
    dsimp only [y]
    rw [div_le_iff₀ hw]
    nlinarith
  have hp : 0 < y := by linarith
  have he : exp (tilt w)-1 = y := by
    change exp (log (1+y))-1 = y
    rw [exp_log (by linarith)]
    ring
  rw [he]
  refine ⟨log_le_log (by norm_num) (show 13 ≤ 1+y by linarith),
    log_le_log (by linarith : 0 < 1+y) (by linarith), hp, ?_⟩
  have sq : √(y^2+4*y) = (1-w^2)/w := by
    have t : y^2+4*y = ((1-w^2)/w)^2 := by
      dsimp only [y]
      field_simp
      ring
    rw [t, sqrt_sq (div_nonneg (by nlinarith) hw.le)]
  rw [U,V,sq]
  dsimp only [y]
  constructor <;> field_simp <;> ring
theorem factor (u v w : ℝ) (h : v = -w*u) (l : List ℕ)
    (hl : ∀ i ∈ l, i%2 = 0) : F u v l = u^l.sum * factors l w := by
  induction l with
  | nil => simp [F, factors]
  | cons a l ih =>
    have hh := ih (fun i hi => hl i (by simp [hi]))
    have ha := Nat.even_iff.mpr (hl a (by simp))
    change (u^a+v^a) * F u v l = u^(a+l.sum) * ((1+w^a)*factors l w)
    rw [hh, h, mul_pow, ha.neg_pow, pow_add]
    ring
theorem log_gap {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : |log a - log b| ≤ |a-b| := by
  have h (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) : log x - log y ≤ |a-b| ∨ |a-b| < x-y := by
    have p : 0 < x := by linarith
    have q : 0 < y := by linarith
    by_cases h' : x-y ≤ |a-b|
    · left
      rw [← log_div p.ne' q.ne']
      apply (log_le_sub_one_of_pos (div_pos p q)).trans
      rw [sub_le_iff_le_add, div_le_iff₀ q]
      nlinarith [abs_nonneg (a-b)]
    · exact Or.inr (lt_of_not_ge h')
  have hu := (h a b ha hb).resolve_right (not_lt_of_ge (le_abs_self _))
  have hd := (h b a hb ha).resolve_right (not_lt_of_ge (by linarith [neg_le_abs (a-b)]))
  exact abs_le.mpr ⟨by linarith, hu⟩
def base (g : List ℕ) (k q : ℕ) (y : ℝ) :=
  coverProduct y g * y^k * (if q = 0 then 1 else cycle y q)
def extra (w : ℝ) (q : ℕ) := if q = 0 then 1 else 1+w^q
theorem base_eq (g : List ℕ) (m k : ℕ) (hs : 2*k ≤ m) (he : m%2 = 0)
    {w y : ℝ} (hy : 0 < y) (hv : V y = -w * U y) (hu : y = U y^2*w) :
    base g k (m-2*k) y = (coverProduct y g * U y^m) * w^k * extra w (m-2*k) := by
  have hz : (if m-2*k = 0 then 1 else cycle y (m-2*k)) =
      U y^(m-2*k) * extra w (m-2*k) := by
    by_cases h : m-2*k = 0
    · simp [h, extra]
    · have e := Nat.even_iff.mpr (show (m-2*k)%2 = 0 by omega)
      rw [extra, ite_eq_right h, ite_eq_right h, cycle_trace, trace_roots hy, hv, mul_pow, e.neg_pow]
      ring
  rw [base, hz]
  have b : y^k = U y^(2*k) * w^k := by
    calc
      _ = (U y^2*w)^k := congrArg (fun x : ℝ => x^k) hu
      _ = _ := by rw [mul_pow, pow_mul]
  have c : U y^m = U y^(2*k) * U y^(m-2*k) := by
    rw [← pow_add, Nat.add_sub_of_le hs]
  rw [b,c]
  ring
theorem scale {w y : ℝ} (hy : 0 < y) (hw : 0 ≤ w) (hv : V y = -w * U y)
    (g : List ℕ) (hg : ∀ i ∈ g, i%2 = 0) (m : ℕ) :
    0 < coverProduct y g * U y^m := by
  have hp := (root_bounds hy).1
  have h : 0 < factors g w := zero_lt_one.trans_le (factors_one g hw)
  rw [cover_eq_F hy, factor _ _ w hv g hg]
  positivity
theorem decompose {w y : ℝ} (hy : 0 < y) (hv : V y = -w * U y)
    (A g l : List ℕ) (pa : A.Perm (g++l)) (hl : ∀ i ∈ l, i%2 = 0) :
    coverProduct y A = (coverProduct y g * U y^l.sum) * factors l w := by
  have p : F (U y) (V y) A = F (U y) (V y) (g++l) :=
    (pa.map (fun i => U y^i+V y^i)).prod_eq
  rw [cover_eq_F hy, cover_eq_F hy, p, F_append, factor _ _ w hv l hl, mul_assoc]
theorem both {n k : ℕ} (hn : 8 ≤ n) (hk : 0 < k)
    (A B g l r : List ℕ) (pa : A.Perm (g++l)) (pb : B.Perm (g++r))
    (hg : ∀ i ∈ g, i%2 = 0) (hl : ∀ i ∈ l, k ≤ i ∧ i%2 = 0)
    (hr : ∀ i ∈ r, k ≤ i ∧ i%2 = 0) (hl' : l.length ≤ n) (hr' : r.length ≤ n)
    (hcount : l.count k ≠ r.count k) (he : r.sum = l.sum) (hs : 2*k ≤ l.sum)
    (hm : l.sum%2 = 0) :
    ∃ t : ℝ, log 13 ≤ t ∧ t ≤ log 33 ∧
      let y := exp t-1
      let C := base g k (l.sum-2*k) y
      let a := coverProduct y A
      let b := coverProduct y B
      0 < C ∧ 0 < a ∧ 0 < b ∧
      (1/32)^k * (1/(n:ℝ)^10) ≤ |log (a/b)| ∧
      1/(2*(n:ℝ)^10) ≤ |a-b|/C := by
  obtain ⟨w,hw,hw',hd⟩ := detect hk hn l r (fun i hi => (hl i hi).1)
    (fun i hi => (hr i hi).1) hl' hr' hcount
  obtain ⟨ha,hb,hy,hv,hu⟩ := roots hw hw'
  refine ⟨tilt w,ha,hb,?_⟩
  let y := exp (tilt w)-1
  let P := coverProduct y g * U y^l.sum
  let d := extra w (l.sum-2*k)
  have hw₀ : 0 < w := by linarith
  have hP : 0 < P := scale hy hw₀.le hv g hg _
  have hl₁ := factors_one l hw₀.le
  have hr₁ := factors_one r hw₀.le
  have hl₀ := zero_lt_one.trans_le hl₁
  have hr₀ := zero_lt_one.trans_le hr₁
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have de : 1 ≤ d ∧ d ≤ 2 := by
    unfold d extra
    split
    · norm_num
    · have le := pow_le_one₀ hw₀.le (by linarith : w ≤ 1) (n := l.sum-2*k)
      have := pow_nonneg hw₀.le (l.sum-2*k)
      constructor <;> linarith
  have dp := zero_lt_one.trans_le de.1
  dsimp only
  rw [base_eq g l.sum k hs hm hy hv hu, decompose hy hv A g l pa (fun i hi => (hl i hi).2),
      decompose hy hv B g r pb (fun i hi => (hr i hi).2), he]
  change 0 < P*w^k*d ∧ 0 < P*factors l w ∧ 0 < P*factors r w ∧
    _ ≤ |log (P*factors l w/(P*factors r w))| ∧
    _ ≤ |P*factors l w - P*factors r w|/(P*w^k*d)
  refine ⟨by positivity,by positivity,by positivity,?_,?_⟩
  · rw [mul_div_mul_left _ _ hP.ne', log_div hl₀.ne' hr₀.ne']
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hw k)
      (by positivity)).trans hd
  · rw [← mul_sub, abs_mul, abs_of_pos hP, le_div_iff₀ (by positivity)]
    calc
      _ = P * (w^k * (1/(n:ℝ)^10)) * (d/2) := by ring
      _ ≤ P * (w^k * (1/(n:ℝ)^10)) := mul_le_of_le_one_right (by positivity)
        (by linarith [de.2])
      _ ≤ _ := mul_le_mul_of_nonneg_left (hd.trans (log_gap hl₁ hr₁)) hP.le
end
end Coupon.ContrastField
namespace Coupon.ContrastLists
open ContrastField LogSwitch Real
noncomputable section
def common (A B : List ℕ) := A.diff (A.diff B)
theorem split (A B : List ℕ) :
    A.Perm (common A B ++ A.diff B) ∧ B.Perm (common A B ++ B.diff A) := by
  constructor <;> rw [List.perm_iff_count] <;> intro i <;>
    simp only [List.count_append,common,List.count_diff] <;> omega
theorem rest (A B : List ℕ) (k : ℕ) (ha : ∀ i ∈ A, i%2=0)
    (h : ∀ i < k, A.count i = B.count i) : ∀ i ∈ A.diff B, k ≤ i ∧ i%2=0 := by
  intro i hi
  refine ⟨?_,ha i (List.diff_subset _ _ hi)⟩
  by_contra! p
  have w : 0 < (A.diff B).count i := List.count_pos_iff.mpr hi
  rw [List.count_diff,h i p,Nat.sub_self] at w
  omega
theorem length_bound (l : List ℕ) (k : ℕ) (hl : ∀ i ∈ l, k ≤ i ∧ i%2=0) :
    k*l.length ≤ l.sum ∧ l.sum%2=0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨p,q⟩ := ih (fun i hi => hl i (by simp [hi]))
    obtain ⟨s,t⟩ := hl a (by simp)
    rw [List.length_cons, List.sum_cons, Nat.mul_succ]
    omega
theorem size (l : List ℕ) (k : ℕ) (hl : ∀ i ∈ l, k ≤ i ∧ i%2=0)
    (h : l.sum < 2*k) : l = [] ∨ l = [l.sum] := by
  have h₁ : l.length < 2 := by
    by_contra! p
    have := Nat.mul_le_mul_left k p
    have := (length_bound l k hl).1
    rw [Nat.mul_comm 2] at h
    omega
  match l with
  | [] => simp
  | [a] => simp
  | _::_::_ => simp at h₁
theorem detect {n k : ℕ} (hn : 8 ≤ n) (hk : 0 < k)
    (A B : List ℕ) (ha : ∀ i ∈ A, i%2=0) (hb : ∀ i ∈ B, i%2=0)
    (ea : A.sum = n) (eb : B.sum = n)
    (hc : ∀ i < k, A.count i = B.count i) (hne : A.count k ≠ B.count k) :
    ∃ t : ℝ, log 13 ≤ t ∧ t ≤ log 33 ∧
      let y := exp t-1
      let C := base (common A B) k ((A.diff B).sum-2*k) y
      let a := coverProduct y A
      let b := coverProduct y B
      0 < C ∧ 0 < a ∧ 0 < b ∧
      (1/32)^k * (1/(n:ℝ)^10) ≤ |log (a/b)| ∧
      1/(2*(n:ℝ)^10) ≤ |a-b|/C := by
  obtain ⟨pa,pb⟩ := split A B
  have la := rest A B k ha hc
  have lb := rest B A k hb (fun i hi => (hc i hi).symm)
  have x := pa.sum_eq
  have y := pb.sum_eq
  rw [List.sum_append] at x y
  have e : (B.diff A).sum = (A.diff B).sum := by omega
  have ne : (A.diff B).count k ≠ (B.diff A).count k := by
    rw [List.count_diff, List.count_diff]
    omega
  have h₁ := length_bound (A.diff B) k la
  have h₂ := length_bound (B.diff A) k lb
  have ba : (A.diff B).length ≤ n :=
    (Nat.le_mul_of_pos_left _ hk).trans (h₁.1.trans (by omega))
  have bb : (B.diff A).length ≤ n :=
    (Nat.le_mul_of_pos_left _ hk).trans (h₂.1.trans (by omega))
  have hs : 2*k ≤ (A.diff B).sum := by
    by_contra! p
    have ha' := size (A.diff B) k la p
    have hb' := size (B.diff A) k lb (by omega)
    have np : (A.diff B).sum ≠ 0 := by
      intro h
      have eq : (A.diff B).length = 0 := by
        have u := Nat.le_mul_of_pos_left (A.diff B).length hk
        omega
      have eq' : (B.diff A).length = 0 := by
        have u := Nat.le_mul_of_pos_left (B.diff A).length hk
        omega
      exact ne (by rw [List.length_eq_zero_iff.mp eq, List.length_eq_zero_iff.mp eq'])
    have a' := ha'.resolve_left (fun u => np (by rw [u]; rfl))
    have b' := hb'.resolve_left (fun u => np (by rw [← e, u]; rfl))
    exact ne (congrArg (List.count k) (a'.trans ((congrArg (fun i => [i]) e.symm).trans b'.symm)))
  exact both hn hk A B _ _ _ pa pb (fun i hi => ha i (List.diff_subset _ _ hi))
    la lb ba bb ne e hs h₁.2
theorem short_scale {n : ℝ} (hn : 0 < n) (K : ℝ) {k : ℕ} (hk : k ≤ K * log n) :
    n ^ (-(10 + K * log 32)) ≤ (1/32)^k * (1/n^10) := by
  have ht : 0 ≤ log 32 := log_nonneg (by norm_num)
  calc
    _ = exp (log n * (-(10 + K * log 32))) := Real.rpow_def_of_pos hn _
    _ ≤ exp ((k:ℝ) * log (1/32) - (10:ℕ) * log n) := by
      apply exp_le_exp.mpr
      rw [log_div (by norm_num) (by norm_num), log_one]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hk ht]
    _ = _ := by
      rw [exp_sub, exp_natCast_mul, exp_natCast_mul, exp_log hn, exp_log (by norm_num)]
      ring
end
end Coupon.ContrastLists
