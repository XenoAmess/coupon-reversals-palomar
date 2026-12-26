module
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.ContinuousMap.Weierstrass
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
namespace Coupon.SaddleReal
open Set Real
structure Data where
  m : ℕ
  r : ℕ
  a : ℕ → ℝ
  mpos : 0 < m
  a0 : 0 < a 0
  an : ∀ i ≤ r, 0 ≤ a i
noncomputable def mom (P : Data) (j : ℕ) (y : ℝ) :=
  ∑ i ∈ Finset.range (P.r+1), (i:ℝ)^j * P.a i * y^i
noncomputable def degreeMean (P : Data) (y : ℝ) :=
  (P.m:ℝ) + mom P 1 y / mom P 0 y
noncomputable def packet (t : ℝ) := t * exp t / (exp t - 1)
noncomputable def mean (P : Data) (t : ℝ) :=
  packet t * degreeMean P (exp t - 1)
noncomputable def Q (P : Data) (y : ℝ) := y^P.m * mom P 0 y
noncomputable def psi (P : Data) (z : ℝ) := log (Q P (exp (exp z) - 1))
variable (P : Data) {y t : ℝ}
theorem pos_base (hy : 0 ≤ y) : 0 < mom P 0 y := by
  apply Finset.sum_pos'
  · intro i hi
    have h := P.an i (by simpa using Finset.mem_range.mp hi)
    positivity
  · exact ⟨0, by simp, by simpa using P.a0⟩
theorem mom_nonneg (j : ℕ) (hy : 0 ≤ y) : 0 ≤ mom P j y := by
  apply Finset.sum_nonneg
  intro i hi
  have h := P.an i (by simpa using Finset.mem_range.mp hi)
  positivity
theorem mom_deriv (j : ℕ) (hy : 0 < y) :
    HasDerivAt (mom P j) (mom P (j+1) y / y) y := by
  unfold mom
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply HasDerivAt.fun_sum
  intro i _
  have he : (i:ℝ)^(j+1) * P.a i * y^i * y⁻¹ =
      (i:ℝ)^j * P.a i * ((i:ℝ) * y^(i-1)) := by
    cases i with
    | zero => simp
    | succ i =>
      rw [pow_succ, pow_succ y, Nat.add_sub_cancel]
      field_simp
  rw [he]
  exact (hasDerivAt_pow i y).const_mul _
theorem variance (hy : 0 < y) :
    0 ≤ mom P 2 y * mom P 0 y - (mom P 1 y)^2 := by
  let u := mom P 1 y / mom P 0 y
  have h : 0 ≤ mom P 2 y - 2*u * mom P 1 y + u^2 * mom P 0 y := by
    unfold mom
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i hi
    have ha := P.an i (by simpa using Finset.mem_range.mp hi)
    convert mul_nonneg (sq_nonneg ((i:ℝ)-u)) (mul_nonneg ha (pow_nonneg hy.le i)) using 1
    ring
  have h0 := pos_base P hy.le
  have e : (mom P 2 y - 2*u * mom P 1 y + u^2 * mom P 0 y) * mom P 0 y =
      mom P 2 y * mom P 0 y - (mom P 1 y)^2 := by
    unfold u
    field_simp
    ring
  rw [← e]
  exact mul_nonneg h h0.le
theorem degree_deriv (hy : 0 < y) :
    ∃ D, HasDerivAt (degreeMean P) D y ∧ 0 ≤ D := by
  have h0 := pos_base P hy.le
  refine ⟨_, ((mom_deriv P 1 hy).fun_div (mom_deriv P 0 hy) h0.ne').const_add (P.m:ℝ), ?_⟩
  apply div_nonneg _ (sq_nonneg _)
  have h : 0 ≤ (mom P 2 y * mom P 0 y - (mom P 1 y)^2) / y :=
    div_nonneg (variance P hy) hy.le
  convert h using 1
  ring
theorem degree_bounds (hy : 0 ≤ y) :
    (P.m:ℝ) ≤ degreeMean P y ∧ degreeMean P y ≤ (P.m:ℝ) + P.r := by
  have h0 := pos_base P hy
  unfold degreeMean
  refine ⟨le_add_of_nonneg_right (div_nonneg (mom_nonneg P 1 hy) h0.le),
    add_le_add_right ?_ _⟩
  rw [div_le_iff₀ h0]
  unfold mom
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have le : i ≤ P.r := by simpa using Finset.mem_range.mp hi
  have hr : (i:ℝ) ≤ (P.r:ℝ) := by exact_mod_cast le
  simpa only [pow_one, pow_zero, one_mul, mul_assoc] using
    mul_le_mul_of_nonneg_right hr (mul_nonneg (P.an i le) (pow_nonneg hy i))
theorem pos_y (ht : 0 < t) : 0 < exp t - 1 := by linarith [Real.add_one_le_exp t]
theorem packet_bounds (ht : 0 < t) : t ≤ packet t ∧ packet t ≤ exp t := by
  have hy := pos_y ht
  unfold packet
  rw [le_div_iff₀ hy, div_le_iff₀ hy]
  exact ⟨by linarith, by nlinarith [Real.add_one_le_exp t, exp_pos t]⟩
theorem packet_deriv (ht : 0 < t) :
    ∃ D, HasDerivAt packet D t ∧ 0 < D := by
  have hy := pos_y ht
  refine ⟨_, ((hasDerivAt_id' t).fun_mul (hasDerivAt_exp t)).fun_div
    ((hasDerivAt_exp t).sub_const 1) hy.ne', ?_⟩
  apply div_pos _ (sq_pos_of_pos hy)
  have he := mul_pos (exp_pos t) (sub_pos.mpr (Real.add_one_lt_exp ht.ne'))
  linarith
theorem mean_deriv (ht : 0 < t) : ∃ D, HasDerivAt (mean P) D t ∧ 0 < D := by
  obtain ⟨d, hd, hd'⟩ := degree_deriv P (pos_y ht)
  obtain ⟨p, hp, hp'⟩ := packet_deriv ht
  have hg : 0 < degreeMean P (exp t - 1) :=
    lt_of_lt_of_le (by exact_mod_cast P.mpos) (degree_bounds P (pos_y ht).le).1
  have der := hd.comp t ((hasDerivAt_exp t).sub_const 1)
  refine ⟨_, hp.fun_mul der, ?_⟩
  exact add_pos_of_pos_of_nonneg (mul_pos hp' hg)
    (mul_nonneg (ht.le.trans (packet_bounds ht).1) (mul_nonneg hd' (exp_pos t).le))
theorem mean_strict : StrictMonoOn (mean P) (Ioi (0:ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro x hx
    obtain ⟨_, h, _⟩ := mean_deriv P hx
    exact h.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨d, h, hd⟩ := mean_deriv P (interior_subset hx)
    rwa [h.deriv]
theorem mean_bounds (ht : 0 < t) :
    (P.m:ℝ) * packet t ≤ mean P t ∧ mean P t ≤ ((P.m:ℝ)+P.r) * packet t := by
  have hp := ht.le.trans (packet_bounds ht).1
  have h := degree_bounds P (pos_y ht).le
  rw [mean, mul_comm (packet t)]
  exact ⟨mul_le_mul_of_nonneg_right h.1 hp, mul_le_mul_of_nonneg_right h.2 hp⟩
theorem mean_ge (ht : 0 < t) : t ≤ mean P t := by
  have hm : 1 ≤ (P.m:ℝ) := by exact_mod_cast P.mpos
  have h := (packet_bounds ht).1
  exact h.trans ((le_mul_of_one_le_left (ht.le.trans h) hm).trans (mean_bounds P ht).1)
theorem degree_zero : degreeMean P 0 = (P.m:ℝ) := by
  have h : mom P 1 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    cases i <;> simp
  simp [degreeMean, h]
theorem degree_cont : ContinuousAt (degreeMean P) 0 := by
  have cont (j : ℕ) : Continuous (mom P j) := by
    unfold mom
    fun_prop
  exact continuousAt_const.add (((cont 1).continuousAt).div
    (cont 0).continuousAt (pos_base P le_rfl).ne')
theorem mean_small {u : ℝ} (hu : (P.m:ℝ) < u) :
    ∃ t, 0 < t ∧ mean P t < u := by
  have hc : ContinuousAt (fun x => exp x * degreeMean P (exp x - 1)) 0 := by
    have e : ContinuousAt (degreeMean P) (exp 0 - 1) := by simpa using degree_cont P
    have d : ContinuousAt (fun x => exp x - 1) 0 := by fun_prop
    have ec : ContinuousAt (degreeMean P ∘ (fun x => exp x - 1)) 0 := e.comp (f := fun x => exp x - 1) (x := 0) d
    exact continuous_exp.continuousAt.mul ec
  have h0 : exp 0 * degreeMean P (exp 0 - 1) < u := by simpa [degree_zero] using hu
  have h := (hc.eventually (gt_mem_nhds h0))
  have hx : ∀ᶠ x in nhdsWithin 0 (Ioi (0:ℝ)), exp x * degreeMean P (exp x-1) < u :=
    h.filter_mono nhdsWithin_le_nhds
  obtain ⟨x, hp, hb⟩ := (Filter.Eventually.and
    (show ∀ᶠ x in nhdsWithin 0 (Ioi (0:ℝ)), 0 < x from self_mem_nhdsWithin) hx).exists
  have hg := (degree_bounds P (pos_y hp).le).1
  exact ⟨x, hp, lt_of_le_of_lt (mul_le_mul_of_nonneg_right (packet_bounds hp).2
    ((Nat.cast_nonneg _).trans hg)) hb⟩
theorem mean_unique {u : ℝ} (hu : (P.m:ℝ) < u) : ∃! t, 0 < t ∧ mean P t = u := by
  obtain ⟨l, hl, hlow⟩ := mean_small P hu
  have hu' := (mean_ge P hl).trans hlow.le
  have hhi := mean_ge P (hl.trans_le hu')
  have hc : ContinuousOn (mean P) (Icc l u) := by
    intro x hx
    obtain ⟨_, hd, _⟩ := mean_deriv P (hl.trans_le hx.1)
    exact hd.continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hu' hc (show u ∈ Icc _ _ from ⟨hlow.le, hhi⟩)
  have ht' := hl.trans_le ht.1
  exact ⟨t, ⟨ht', he⟩, fun v hv => (mean_strict P).injOn hv.1 ht' (hv.2.trans he.symm)⟩
theorem Q_deriv (hy : 0 < y) :
    HasDerivAt (Q P) (Q P y * degreeMean P y / y) y := by
  have h0 := pos_base P hy.le
  have he : y^(P.m-1) * y = y^P.m := by
    rw [← pow_succ, Nat.sub_add_cancel P.mpos]
  have eq : Q P y * degreeMean P y / y =
      (↑P.m * y^(P.m-1)) * mom P 0 y + y^P.m * (mom P 1 y / y) := by
    unfold Q degreeMean
    rw [← he]
    field_simp
  rw [eq]
  exact (hasDerivAt_pow P.m y).fun_mul (mom_deriv P 0 hy)
theorem psi_deriv (z : ℝ) : HasDerivAt (psi P) (mean P (exp z)) z := by
  have hy := pos_y (exp_pos z)
  have hp : 0 < Q P (exp (exp z)-1) := mul_pos (pow_pos hy _) (pos_base P hy.le)
  have h1 := ((hasDerivAt_exp (exp z)).comp z (hasDerivAt_exp z)).sub_const 1
  have h2 := (Q_deriv P hy).comp z h1
  have h3 := h2.log hp.ne'
  have eq : mean P (exp z) =
      (Q P (exp (exp z)-1) * degreeMean P (exp (exp z)-1) / (exp (exp z)-1) *
        (exp (exp z) * exp z)) / Q P (exp (exp z)-1) := by
    unfold mean packet
    field_simp
  rw [eq]
  exact h3
theorem psi_second_pos (z : ℝ) : 0 < deriv (deriv (psi P)) z := by
  have he : deriv (psi P) = mean P ∘ exp := funext fun x => (psi_deriv P x).deriv
  obtain ⟨D, hd, hp⟩ := mean_deriv P (exp_pos z)
  rw [he, (hd.comp z (hasDerivAt_exp z)).deriv]
  exact mul_pos hp (exp_pos z)
theorem saddle_unique {u : ℝ} (hu : (P.m:ℝ) < u) : ∃! z, deriv (psi P) z = u := by
  obtain ⟨t, ⟨ht, he⟩, huniq⟩ := mean_unique P hu
  refine ⟨log t, ?_, ?_⟩
  · change deriv (psi P) (log t) = u
    rw [(psi_deriv P _).deriv, Real.exp_log ht, he]
  · intro z hz
    rw [(psi_deriv P _).deriv] at hz
    exact exp_injective ((huniq (exp z) ⟨exp_pos z, hz⟩).trans (exp_log ht).symm)
end Coupon.SaddleReal
namespace Coupon.VarianceLower
open Real Coupon.SaddleReal
variable {t t₀ : ℝ}
noncomputable def factor (t : ℝ) := 1 - (1 + t) * exp (-t)
theorem factor_pos (ht : 0 < t) : 0 < factor t := by
  rw [factor, exp_neg, ← div_eq_mul_inv, sub_pos, div_lt_iff₀ (exp_pos t)]
  linarith [add_one_lt_exp ht.ne']
theorem factor_mono (h₀ : 0 < t₀) (ht : t₀ ≤ t) : factor t₀ ≤ factor t := by
  have h : 1+t ≤ (1+t₀) * exp (t-t₀) := by
    have e := mul_le_mul_of_nonneg_left (add_one_le_exp (t-t₀)) (by linarith : 0 ≤ 1+t₀)
    nlinarith [mul_nonneg h₀.le (sub_nonneg.mpr ht)]
  rw [exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos t₀)] at h
  unfold factor
  rw [exp_neg, exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv]
  exact sub_le_sub_left ((div_le_div_iff₀ (exp_pos t) (exp_pos t₀)).mpr h) 1
theorem packet_exact (ht : 0 < t) :
    HasDerivAt packet (factor t * (exp t / (exp t - 1))^2) t := by
  have hy := pos_y ht
  have he : factor t * (exp t / (exp t - 1))^2 =
      ((1 * exp t + t * exp t) * (exp t - 1) - t * exp t * exp t) / (exp t - 1)^2 := by
    rw [factor, exp_neg]
    have hp := exp_pos t
    field_simp
    ring
  rw [he]
  exact ((hasDerivAt_id' t).fun_mul (hasDerivAt_exp t)).fun_div
    ((hasDerivAt_exp t).sub_const 1) hy.ne'
theorem packet_lower (h₀ : 0 < t₀) (ht : t₀ ≤ t) :
    factor t₀ ≤ deriv packet t := by
  have hp := h₀.trans_le ht
  have h : 1 ≤ exp t / (exp t - 1) := by
    rw [le_div_iff₀ (pos_y hp)]
    linarith
  rw [(packet_exact hp).deriv]
  exact (factor_mono h₀ ht).trans (le_mul_of_one_le_right (factor_pos hp).le
    (one_le_pow₀ h))
variable (P : Data)
theorem mean_lower (h₀ : 0 < t₀) (ht : t₀ ≤ t) :
    (P.m : ℝ) * factor t₀ ≤ deriv (mean P) t := by
  have hp := h₀.trans_le ht
  obtain ⟨d, hd, hd'⟩ := degree_deriv P (pos_y hp)
  have der := hd.comp t ((hasDerivAt_exp t).sub_const 1)
  have hpacket := (packet_exact hp).differentiableAt.hasDerivAt
  have he : HasDerivAt (mean P)
      (deriv packet t * degreeMean P (exp t - 1) + packet t * (d * exp t)) t :=
    hpacket.fun_mul der
  rw [he.deriv, mul_comm (P.m:ℝ)]
  refine le_add_of_le_of_nonneg ?_ ?_
  · exact mul_le_mul (packet_lower h₀ ht) (degree_bounds P (pos_y hp).le).1
      (Nat.cast_nonneg _) ((factor_pos h₀).le.trans (packet_lower h₀ ht))
  · exact mul_nonneg (hp.le.trans (packet_bounds hp).1) (mul_nonneg hd' (exp_pos t).le)
theorem psi_lower (z : ℝ) (h₀ : 0 < t₀) (ht : t₀ ≤ exp z) :
    (P.m : ℝ) * exp z * (1 - (1 + t₀) * exp (-t₀)) ≤ deriv (deriv (psi P)) z := by
  have he : deriv (psi P) = mean P ∘ exp := funext fun x => (psi_deriv P x).deriv
  obtain ⟨D, hd, _⟩ := mean_deriv P (exp_pos z)
  have h := mean_lower P h₀ ht
  rw [hd.deriv] at h
  rw [he, (hd.comp z (hasDerivAt_exp z)).deriv, mul_right_comm]
  exact mul_le_mul_of_nonneg_right h (exp_pos z).le
theorem variance_lower (h₀ : 0 < t₀) (ht : t₀ ≤ t) :
    (P.m : ℝ) * t * (1 - (1 + t₀) * exp (-t₀)) ≤ deriv (deriv (psi P)) (log t) := by
  have hp := h₀.trans_le ht
  simpa only [exp_log hp] using psi_lower P (log t) h₀ (by rwa [exp_log hp])
end Coupon.VarianceLower
namespace Coupon.SaddleFamily
open Polynomial Real
noncomputable section
def pair : ℕ → Polynomial ℕ × Polynomial ℕ
  | 0 => (2,1)
  | j+1 => let e := X * (pair j).2 + (pair j).1
           (e,e+(pair j).2)
def ev (p : Polynomial ℕ) (y : ℝ) := p.eval₂ (Nat.castRingHom ℝ) y
theorem nonzero (p : Polynomial ℕ) (h : 0 < p.eval 0) : p ≠ 0 := by
  intro e
  simp [e] at h
theorem pair_shape (j : ℕ) :
    (pair j).1.natDegree = j ∧ (pair j).2.natDegree = j ∧
    (pair j).1.eval 0 = 2 ∧ 0 < (pair j).2.eval 0 := by
  induction j with
  | zero => norm_num [pair]
  | succ j ih =>
    obtain ⟨d,e,h,k⟩ := ih
    have t : (X * (pair j).2).natDegree = j+1 := by
      rw [natDegree_X_mul (nonzero _ k),e]
    have q : (X * (pair j).2 + (pair j).1).natDegree = j+1 := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by omega), t]
    have r : (X * (pair j).2 + (pair j).1 + (pair j).2).natDegree = j+1 := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by omega), q]
    refine ⟨q,r,?_,?_⟩ <;> simp [pair,h]
theorem cycle_formula (j : ℕ) (y : ℝ) :
    LogSwitch.cycle y (2*j) = y^j * ev (pair j).1 y ∧
    LogSwitch.cycle y (2*j+1) = y^(j+1) * ev (pair j).2 y := by
  simp only [LogSwitch.cycle_trace]
  induction j with
  | zero => norm_num [LogSwitch.trace,LogSwitch.transfer,ev,pair]
  | succ j ih =>
    obtain ⟨he,ho⟩ := ih
    have hr := LogSwitch.trace_step y (2*j+1)
    rw [show 2*j+1+1=2*j+2 by omega,LogSwitch.trace_step y (2*j),ho,he] at hr
    rw [Nat.mul_succ,show 2*j+2+1=2*j+1+2 by omega,hr,LogSwitch.trace_step,ho,he]
    simp only [pair,ev,eval₂_add,eval₂_mul,eval₂_X,pow_succ]
    constructor <;> ring
def factors (g : List ℕ) := (g.map fun j => (pair (j/2)).1).prod
def even (g : List ℕ) := ∀ j ∈ g, j % 2 = 0 ∧ 2 ≤ j
theorem factors_shape (g : List ℕ) (hg : even g) :
    g.sum % 2 = 0 ∧ (factors g).natDegree = g.sum / 2 ∧
    (factors g).eval 0 = 2 ^ g.length ∧
    ∀ y : ℝ, LogSwitch.coverProduct y g = y^(g.sum/2) * ev (factors g) y := by
  induction g with
  | nil => simp [factors, LogSwitch.coverProduct, ev]
  | cons j g ih =>
    obtain ⟨hj,_⟩ := hg j List.mem_cons_self
    obtain ⟨he,d,h,f⟩ := ih (fun k hk => hg k (List.mem_cons_of_mem j hk))
    obtain ⟨dk,_,hk,_⟩ := pair_shape (j/2)
    have nz := nonzero (factors g) (by rw [h]; positivity)
    have nk := nonzero (pair (j/2)).1 (by rw [hk]; decide)
    rw [List.sum_cons,show (j+g.sum)/2=j/2+g.sum/2 by omega]
    change _ ∧ ((pair (j/2)).1 * factors g).natDegree = _ ∧
      ((pair (j/2)).1 * factors g).eval 0 = _ ∧ _
    rw [natDegree_mul nk nz,dk,d,eval_mul,hk,h,List.length_cons,pow_succ,mul_comm 2]
    refine ⟨by omega,rfl,rfl,?_⟩
    intro y
    have q := (cycle_formula (j/2) y).1
    rw [show 2*(j/2)=j by omega] at q
    change LogSwitch.cycle y j * LogSwitch.coverProduct y g =
      y^(j/2+g.sum/2) * ev ((pair (j/2)).1 * factors g) y
    rw [q,f,pow_add]
    simp only [ev,eval₂_mul]
    ring
def field (l : ℕ) (g : List ℕ) (z : ℝ) :=
  let y := exp (exp z)-1
  log (y^l * LogSwitch.coverProduct y g)
theorem data (l : ℕ) (g : List ℕ) (hg : even g) (hn : 0 < 2*l + g.sum) :
    ∃ P : SaddleReal.Data, P.m=l+g.sum/2 ∧ P.r=g.sum/2 ∧
      (∀ y, SaddleReal.Q P y = y^l * LogSwitch.coverProduct y g) ∧
      SaddleReal.psi P = field l g := by
  obtain ⟨he,d,h,f⟩ := factors_shape g hg
  let P : SaddleReal.Data :=
    ⟨l+g.sum/2, (factors g).natDegree, fun i => ((factors g).coeff i:ℝ),
      by omega, by rw [coeff_zero_eq_eval_zero,h]; positivity, fun _ _ => by positivity⟩
  have q (y : ℝ) : SaddleReal.Q P y = y^l * LogSwitch.coverProduct y g := by
    rw [f]
    simp only [SaddleReal.Q,SaddleReal.mom,P,ev,eval₂_eq_sum_range,
      pow_zero,one_mul,pow_add,mul_assoc]
    rfl
  exact ⟨P,rfl,d,q,funext fun z => congrArg log (q (exp (exp z)-1))⟩
theorem real_axis (l : ℕ) (g : List ℕ) (hg : even g) {n : ℕ}
    (hn : 0 < n) (hn' : 2*l+g.sum=n) :
    (∀ α : ℝ, 1/2 < α → ∃! z, deriv (field l g) z = n*α) ∧
    (∀ z, 0 < deriv (deriv (field l g)) z) ∧ StrictMono (deriv (field l g)) ∧
    ∀ z, (n:ℝ)/2 * SaddleReal.packet (exp z) ≤ deriv (field l g) z ∧
      deriv (field l g) z ≤ ((n:ℝ)-l) * SaddleReal.packet (exp z) := by
  obtain ⟨P,m,r,_,q⟩ := data l g hg (by omega)
  have he := (factors_shape g hg).1
  have a : (P.m:ℝ) = (n:ℝ)/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast (show P.m*2=n by omega)
  have b : (P.m:ℝ)+P.r = (n:ℝ)-l := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show P.m+P.r+l=n by omega)
  rw [← q]
  refine ⟨fun α ha => SaddleReal.saddle_unique P ?_,SaddleReal.psi_second_pos P,?_,?_⟩
  · rw [a,div_eq_mul_one_div]
    exact mul_lt_mul_of_pos_left ha (by positivity)
  · intro x y hxy
    rw [(SaddleReal.psi_deriv P x).deriv,(SaddleReal.psi_deriv P y).deriv]
    exact SaddleReal.mean_strict P (exp_pos x) (exp_pos y) (exp_lt_exp.mpr hxy)
  · intro z
    rw [(SaddleReal.psi_deriv P z).deriv,← a,← b]
    exact SaddleReal.mean_bounds P (exp_pos z)
theorem root_cap (y : ℝ) (hy : 0 < y) :
    LogSwitch.U y ≤ √y * exp (√y) := by
  have h := Real.sq_sqrt hy.le
  have k : √(y^2+4*y) ≤ y+2*√y := by
    have s := Real.sq_sqrt (show 0 ≤ y^2+4*y by positivity)
    nlinarith [Real.sqrt_nonneg y, show 0 ≤ y*√y by positivity]
  unfold LogSwitch.U
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (√y)) (Real.sqrt_nonneg y)]
theorem single_cap (t : ℝ) (ht : 0 < t) (j : ℕ) :
    2*t^j ≤ LogSwitch.cycle (exp t-1) (2*j) ∧
    LogSwitch.cycle (exp t-1) (2*j) ≤ 2*t^j * exp ((j:ℝ)*(t+2*√(exp t-1))) := by
  let y := exp t-1
  have hy : 0 < y := SaddleReal.pos_y ht
  have hty : t ≤ y := by unfold y; linarith [Real.add_one_le_exp t]
  have hyv : y ≤ t * exp t := by
    have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at e
    unfold y
    linarith
  obtain ⟨hu,hv,_,_⟩ := LogSwitch.root_bounds hy
  obtain ⟨sum,prod,_⟩ := LogSwitch.root_relations hy
  rw [LogSwitch.cycle_trace,LogSwitch.trace_roots hy]
  let u := LogSwitch.U y
  let v := -LogSwitch.V y
  have vp : 0 < v := neg_pos.mpr hv
  have vu : v ≤ u := by unfold v u; linarith
  have eq : u*v=y := by unfold u v; rw [mul_neg,prod,neg_neg]
  have ht' : 2*t^j ≤ 2*y^j := by gcongr
  have vv : LogSwitch.V y^(2*j)=v^(2*j) := by unfold v; rw [pow_mul,pow_mul,neg_sq]
  rw [vv]
  constructor
  · apply ht'.trans
    change 2*y^j ≤ u^(2*j)+v^(2*j)
    rw [← eq,mul_pow,mul_comm 2 j,pow_mul,pow_mul]
    nlinarith [sq_nonneg (u^j-v^j)]
  · have he : u^2 ≤ t * exp (t+2*√y) := by
      have hh := pow_le_pow_left₀ hu.le (root_cap y hy) 2
      rw [mul_pow,Real.sq_sqrt hy.le,← Real.exp_natCast_mul] at hh
      norm_num at hh
      exact hh.trans (by rw [Real.exp_add t, ← mul_assoc]; gcongr)
    have hp := pow_le_pow_left₀ (sq_nonneg u) he j
    rw [← pow_mul,mul_pow,← Real.exp_natCast_mul] at hp
    have hq := pow_le_pow_left₀ vp.le vu (2*j)
    change u^(2*j)+v^(2*j) ≤ 2*t^j * exp ((j:ℝ)*(t+2*√y))
    linarith
def remTerm (t : ℝ) := t+2*√(exp t-1)
theorem mono_low (l : ℕ) (t : ℝ) (ht : 0 < t) :
    t^l ≤ (exp t-1)^l ∧ (exp t-1)^l ≤ t^l*exp ((l:ℝ)*remTerm t) := by
  have h : t ≤ exp t-1 := by linarith [Real.add_one_le_exp t]
  have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at e
  have k : exp t-1 ≤ t * exp (remTerm t) := by
    apply le_trans (b := t*exp t) (by linarith)
    apply mul_le_mul_of_nonneg_left _ ht.le
    exact exp_le_exp.mpr (by unfold remTerm; linarith [Real.sqrt_nonneg (exp t-1)])
  rw [Real.exp_natCast_mul,← mul_pow]
  exact ⟨pow_le_pow_left₀ ht.le h l,pow_le_pow_left₀ (ht.le.trans h) k l⟩
theorem global_cap (l : ℕ) (g : List ℕ) (hg : even g) (t : ℝ) (ht : 0 < t) :
    let m := l + g.sum/2
    let A := (2:ℝ)^g.length * t^m
    let B := (exp t-1)^l * LogSwitch.coverProduct (exp t-1) g
    A ≤ B ∧ B ≤ A * exp ((m:ℝ)*remTerm t) := by
  dsimp only
  induction g with
  | nil => simpa [LogSwitch.coverProduct] using mono_low l t ht
  | cons j g ih =>
    have he := (hg j List.mem_cons_self).1
    obtain ⟨lo,hi⟩ := ih (fun k hk => hg k (List.mem_cons_of_mem j hk))
    have hc := single_cap t ht (j/2)
    rw [show 2*(j/2)=j by omega] at hc
    rw [List.sum_cons,List.length_cons,show l+(j+g.sum)/2=j/2+(l+g.sum/2) by omega,
      Nat.cast_add,add_mul,Real.exp_add,pow_add,pow_succ]
    have hB := (show (0:ℝ) ≤ 2^g.length * t^(l+g.sum/2) by positivity).trans lo
    have hC := (show (0:ℝ) ≤ 2*t^(j/2) by positivity).trans hc.1
    change _ ≤ (exp t-1)^l * (LogSwitch.cycle (exp t-1) j * LogSwitch.coverProduct (exp t-1) g) ∧
      (exp t-1)^l * (LogSwitch.cycle (exp t-1) j * LogSwitch.coverProduct (exp t-1) g) ≤ _
    constructor
    · convert mul_le_mul hc.1 lo (by positivity) hC using 1 <;> ring
    · unfold remTerm at *
      convert mul_le_mul hc.2 hi hB (by positivity) using 1 <;> ring
theorem field_cap (l : ℕ) (g : List ℕ) (hg : even g) (z : ℝ) :
    let m := ((l+g.sum/2:ℕ):ℝ)
    let s := g.length * log 2 + m*z
    s ≤ field l g z ∧ field l g z ≤ s + m * remTerm (exp z) := by
  dsimp only
  obtain ⟨lo,hi⟩ := global_cap l g hg (exp z) (exp_pos _)
  have pos : (0:ℝ) < 2^g.length * exp z^(l+g.sum/2) := by positivity
  have h := Real.log_le_log pos lo
  have k := Real.log_le_log (pos.trans_le lo) hi
  rw [Real.log_mul pos.ne' (exp_pos _).ne', Real.log_exp] at k
  rw [Real.log_mul (by positivity : (2:ℝ)^g.length ≠ 0) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_exp] at h k
  exact ⟨h,k⟩
theorem upper_mean (l : ℕ) (g : List ℕ) (hg : even g) {n : ℕ}
    (hn : 0 < n) (hn' : 2*l+g.sum=n) (z : ℝ) :
    deriv (field l g) z ≤ (n:ℝ)/2 * (1+remTerm (exp z * exp 1)) := by
  obtain ⟨P,_,_,_,e⟩ := data l g hg (by omega)
  have df : Differentiable ℝ (field l g) := by
    rw [← e]
    exact fun z => (SaddleReal.psi_deriv P z).differentiableAt
  obtain ⟨c,hc,hv⟩ := exists_deriv_eq_slope (field l g)
    (show z < z+1 by linarith) df.continuous.continuousOn df.differentiableOn
  have lt := (real_axis l g hg hn hn').2.2.1 hc.1
  rw [show z+1-z=1 by ring,div_one] at hv
  have he := (factors_shape g hg).1
  have hm : ((l+g.sum/2:ℕ):ℝ) = (n:ℝ)/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast (show (l+g.sum/2)*2=n by omega)
  have lo := (field_cap l g hg z).1
  have hi := (field_cap l g hg (z+1)).2
  rw [hm] at lo hi
  rw [exp_add] at hi
  linarith
theorem uniformly_positive {a : ℝ} (ha : 1/2 < a) :
    ∃ u : ℝ, 0 < u ∧ ∀ (l : ℕ) (g : List ℕ), even g → ∀ n : ℕ, 0 < n → 2*l+g.sum=n →
    ∀ z : ℝ, n*a ≤ deriv (field l g) z → u ≤ exp z := by
  have cont : Continuous (fun t : ℝ => 1 + remTerm (t * exp 1)) := by unfold remTerm; fun_prop
  have lim := cont.continuousAt (x := 0)
  have h0 : 1 + remTerm (0 * exp 1) < 2*a := by
    simp only [zero_mul,remTerm,exp_zero,sub_self,Real.sqrt_zero,mul_zero,add_zero]
    linarith
  obtain ⟨u,hu,hl⟩ := (Filter.Eventually.and
    (show ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t from self_mem_nhdsWithin)
    ((lim.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h0))).exists
  refine ⟨u,hu,?_⟩
  intro l g hg n hn hn' z hz
  by_contra! hlt
  have hu' := log_lt_log (exp_pos z) hlt
  rw [log_exp] at hu'
  have ht := (real_axis l g hg hn hn').2.2.1 hu'
  have hm := upper_mean l g hg hn hn' (log u)
  rw [exp_log hu] at hm
  change 1 + remTerm (u*exp 1) < 2*a at hl
  linarith [mul_lt_mul_of_pos_left hl (by positivity : (0:ℝ)<n)]
theorem packet_linear {t : ℝ} (ht : 0 < t) : SaddleReal.packet t ≤ 1+t := by
  rw [SaddleReal.packet,div_le_iff₀ (SaddleReal.pos_y ht)]
  linarith [Real.add_one_le_exp t]
theorem compare_t (l : ℕ) (g : List ℕ) (hg : even g) {n : ℕ}
    (hn : 0 < n) (hn' : 2*l+g.sum=n) {z α : ℝ} (hz : deriv (field l g) z = n*α) :
    α ≤ 1+exp z ∧ exp z ≤ 2*α := by
  obtain ⟨lo,hi⟩ := (real_axis l g hg hn hn').2.2.2 z
  have ht := exp_pos z
  have hp := (SaddleReal.packet_bounds ht).1
  have nh : (0:ℝ) < n := by positivity
  have hq : (n:ℝ)-l ≤ n := sub_le_self _ (by positivity)
  have h1 := mul_le_mul hq (packet_linear ht) (ht.le.trans hp) nh.le
  have h2 := mul_le_mul_of_nonneg_left hp nh.le
  constructor
  · apply le_of_mul_le_mul_left _ nh
    linarith
  · apply le_of_mul_le_mul_left _ nh
    linarith
theorem real_uniform {a : ℝ} (ha : 1/2 < a) :
    ∃ c v : ℝ, 0 < c ∧ 0 < v ∧ ∀ (l : ℕ) (g : List ℕ), even g →
      ∀ n : ℕ, 0 < n → 2*l+g.sum=n → ∀ α : ℝ, a ≤ α →
      (∃! z, deriv (field l g) z = n*α) ∧
      ∀ z : ℝ, deriv (field l g) z = n*α →
        c*(1+α) ≤ exp z ∧ exp z ≤ 2*α ∧
        v*n*(1+α) ≤ deriv (deriv (field l g)) z := by
  obtain ⟨u,hu,ub⟩ := uniformly_positive ha
  let c := u/(2+u)
  have hc : 0 < c := by unfold c; positivity
  let b := VarianceLower.factor u
  have hb : 0 < b := VarianceLower.factor_pos hu
  refine ⟨c,c*b/2,hc,by positivity,?_⟩
  intro l g hg n hn hn' α hα
  refine ⟨(real_axis l g hg hn hn').1 α (ha.trans_le hα), ?_⟩
  intro z hz
  have ht := ub l g hg n hn hn' z (by rw [hz]; gcongr)
  obtain ⟨h₁,h₂⟩ := compare_t l g hg hn hn' hz
  have low : c*(1+α) ≤ exp z := by
    unfold c
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h₁ hu.le]
  obtain ⟨P,m,_,_,q⟩ := data l g hg (by omega)
  have he := (factors_shape g hg).1
  have hhalf : (P.m:ℝ) = (n:ℝ)/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast (show P.m*2=n by omega)
  have h := VarianceLower.psi_lower P z hu ht
  rw [q,hhalf] at h
  refine ⟨low,h₂,le_trans ?_ h⟩
  change _ ≤ (n:ℝ)/2 * exp z * b
  linarith [mul_le_mul_of_nonneg_right low (show 0 ≤ (n:ℝ)*b by positivity)]
end
end Coupon.SaddleFamily
namespace Coupon.LocalGaussian
open Set MeasureTheory
noncomputable def quad (b : ℂ) (θ : ℝ) : ℂ := -b * (θ : ℂ)^2 / 2
theorem quad_re (b : ℂ) (θ : ℝ) : (quad b θ).re = -b.re * θ^2 / 2 := by
  rw [quad, ← Complex.ofReal_pow, Complex.div_ofNat_re, Complex.mul_re,
      Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
theorem gaussian_decay {b : ℂ} {c R : ℝ} (hb : c*R ≤ b.re) (θ : ℝ) :
    ‖Complex.exp (quad b θ)‖ ≤ Real.exp (-(c*R) * θ^2 / 2) := by
  rw [Complex.norm_exp, quad_re, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg θ)]
theorem exp_difference (z w : ℂ) :
    ‖Complex.exp z - Complex.exp w‖ ≤ ‖z-w‖ * Real.exp (w.re + ‖z-w‖) := by
  have h : ‖Complex.exp (z-w) - 1‖ ≤ ‖z-w‖ * Real.exp ‖z-w‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (z-w) 1
  have e : Complex.exp z - Complex.exp w = (Complex.exp (z-w) - 1) * Complex.exp w := by
    rw [sub_mul, ← Complex.exp_add, sub_add_cancel, one_mul]
  rw [e, norm_mul, Complex.norm_exp, add_comm w.re, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
theorem exponent_bound {b z : ℂ} {c C R θ : ℝ} (hR : 0 ≤ R) (hb : c*R ≤ b.re)
    (hz : ‖z - quad b θ‖ ≤ C*R*|θ|^3) (hs : C*|θ| ≤ c/4) :
    (quad b θ).re + ‖z - quad b θ‖ ≤ -(c*R) * θ^2 / 4 := by
  have h := mul_le_mul_of_nonneg_right hs (show 0 ≤ R*θ^2 by positivity)
  have h' := mul_le_mul_of_nonneg_right hb (sq_nonneg θ)
  rw [pow_succ, sq_abs] at hz
  rw [quad_re]
  linarith
theorem perturbed_decay {b z : ℂ} {c C R θ : ℝ} (hR : 0 ≤ R) (hb : c*R ≤ b.re)
    (hz : ‖z - quad b θ‖ ≤ C*R*|θ|^3) (hs : C*|θ| ≤ c/4) :
    ‖Complex.exp z‖ ≤ Real.exp (-(c*R) * θ^2 / 4) := by
  rw [Complex.norm_exp, Real.exp_le_exp]
  have h := Complex.re_le_norm (z - quad b θ)
  rw [Complex.sub_re] at h
  linarith [exponent_bound hR hb hz hs]
theorem local_error {b z : ℂ} {c C R θ : ℝ} (hR : 0 ≤ R) (hb : c*R ≤ b.re)
    (hz : ‖z - quad b θ‖ ≤ C*R*|θ|^3) (hs : C*|θ| ≤ c/4) :
    ‖Complex.exp z - Complex.exp (quad b θ)‖ ≤
      C*R*|θ|^3 * Real.exp (-(c*R) * θ^2 / 4) := by
  apply (exp_difference z (quad b θ)).trans
  exact mul_le_mul hz (Real.exp_le_exp.mpr (exponent_bound hR hb hz hs))
    (Real.exp_pos _).le ((norm_nonneg _).trans hz)
theorem primitive (a x : ℝ) :
    HasDerivAt (fun u : ℝ => -(1+a*u^2) * Real.exp (-(a*u^2)))
      (2*a^2 * (x^3 * Real.exp (-(a*x^2)))) x := by
  have h : HasDerivAt (fun u : ℝ => u^2) (2*x) x := by
    simpa only [sq, one_mul, mul_one, two_mul, Pi.mul_apply] using! (hasDerivAt_id' x).mul (hasDerivAt_id' x)
  have hh := h.const_mul a
  convert ((hh.const_add 1).neg.mul hh.neg.exp) using 1
  simp only [Pi.neg_apply]
  ring
theorem half_integral (a δ : ℝ) :
    2*a^2 * (∫ x : ℝ in 0..δ, x^3 * Real.exp (-(a*x^2))) =
      1 - (1+a*δ^2) * Real.exp (-(a*δ^2)) := by
  rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => primitive a x)
        (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring
theorem moment {a δ : ℝ} (ha : 0 < a) (hd : 0 ≤ δ) :
    (∫ x : ℝ in -δ..δ, |x|^3 * Real.exp (-(a*x^2))) ≤ 1/a^2 := by
  let f := fun x : ℝ => |x|^3 * Real.exp (-(a*x^2))
  have hf : Continuous f := by unfold f; fun_prop
  have side : (∫ x in -δ..0, f x) = ∫ x in 0..δ, f x := by
    have he := intervalIntegral.integral_comp_neg (a := 0) (b := δ) f
    simpa only [f, neg_zero, abs_neg, neg_sq] using he.symm
  have hplus : (∫ x in 0..δ, f x) = ∫ x in 0..δ, x^3 * Real.exp (-(a*x^2)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hd]
    intro x hx
    simp only [f, abs_of_nonneg hx.1]
  change (∫ x in -δ..δ, f x) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-δ) 0) (hf.intervalIntegrable 0 δ), side, hplus,
    le_div_iff₀ (by positivity : 0 < a^2)]
  have hpos : 0 ≤ (1+a*δ^2) * Real.exp (-(a*δ^2)) := by positivity
  linarith [half_integral a δ]
theorem integrated_envelope {c C R δ : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hR : 0 < R) (hd : 0 ≤ δ) :
    (∫ x : ℝ in -δ..δ, C*R*|x|^3 * Real.exp (-(c*R)*x^2/4)) ≤
      16*C/(c^2*R) := by
  have he (x : ℝ) : -(c*R)*x^2/4 = -((c*R/4)*x^2) := by ring
  simp only [he, mul_assoc (C*R)]
  rw [intervalIntegral.integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (moment (a := c*R/4) (by positivity) hd)
    (show 0 ≤ C*R by positivity)).trans
  apply le_of_eq
  field_simp
  ring
theorem integral_error {b : ℂ} {c C R δ : ℝ} {z : ℝ → ℂ}
    (hc : 0 < c) (hC : 0 ≤ C) (hR : 0 < R) (hd : 0 ≤ δ)
    (hb : c*R ≤ b.re) (hs : C*δ ≤ c/4)
    (hz : ∀ x ∈ Icc (-δ) δ, ‖z x - quad b x‖ ≤ C*R*|x|^3)
    (hcont : ContinuousOn z (Icc (-δ) δ)) :
    ‖∫ x : ℝ in -δ..δ, Complex.exp (z x) - Complex.exp (quad b x)‖ ≤
      16*C/(c^2*R) := by
  have hle : -δ ≤ δ := by linarith
  have hq : Continuous (quad b) := by unfold quad; fun_prop
  have hi : ContinuousOn (fun x => ‖Complex.exp (z x) - Complex.exp (quad b x)‖)
      (uIcc (-δ) δ) := by
    rw [uIcc_of_le hle]
    exact ((Complex.continuous_exp.comp_continuousOn hcont).sub
      (Complex.continuous_exp.comp hq).continuousOn).norm
  refine (intervalIntegral.norm_integral_le_integral_norm hle).trans
    (le_trans ?_ (integrated_envelope hc hC hR hd))
  apply intervalIntegral.integral_mono_on hle hi.intervalIntegrable
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro x hx
  have hu := abs_le.mpr hx
  exact local_error hR.le hb (hz x hx) ((mul_le_mul_of_nonneg_left hu hC).trans hs)
end Coupon.LocalGaussian
