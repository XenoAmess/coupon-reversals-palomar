module
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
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
namespace Coupon.Scores
open Finset Real Filter LogSwitch
variable {σ : Type} [Fintype σ] [Nonempty σ]
theorem round_coeff (p : Polynomial ℝ) (r : ℕ) (hr : p.natDegree ≤ r) (x : ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (D : ℝ) :
    |(∑ i ∈ range (r+1), (⌊D * p.coeff i⌋ : ℝ) * x^i) - D * p.eval x| ≤ (r:ℝ)+1 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hr), mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have upper : ∀ i : ℕ,
      |(⌊D * p.coeff i⌋ : ℝ) * x^i - D * (p.coeff i * x^i)| ≤ 1 := by
    intro i
    rw [← mul_assoc, ← sub_mul, abs_mul, abs_of_nonneg (pow_nonneg hx.1 i)]
    have h := Int.floor_le (D * p.coeff i)
    have l := Int.lt_floor_add_one (D * p.coeff i)
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    exact (mul_le_mul (show -((⌊D * p.coeff i⌋ : ℝ) - D * p.coeff i) ≤ 1 by linarith)
      (pow_le_one₀ hx.1 hx.2) (pow_nonneg hx.1 i) zero_le_one).trans (by simp)
  simpa using (sum_le_sum (s := range (r+1)) (fun i _ => upper i))
omit [Nonempty σ] in
theorem integer_scores (f : σ → ℝ → ℝ)
    (hf : ∀ s, ContinuousOn (f s) (Set.Icc 0 1)) :
    ∃ (a : σ → ℕ → ℤ) (r : ℕ), ∀ s l : σ, ∀ x ∈ Set.Icc (0:ℝ) 1,
      f l x + 1 ≤ f s x → 1 ≤ poly a s (r+1) x - poly a l (r+1) x := by
  choose p hp using fun s => exists_polynomial_near_of_continuousOn 0 1 (f s)
    (hf s) (1/4) (by norm_num)
  let r := univ.sup (fun s => (p s).natDegree)
  let D : ℝ := 8*((r:ℝ)+1)
  let a (s : σ) (i : ℕ) : ℤ := ⌊D * (p s).coeff i⌋
  refine ⟨a,r,?_⟩
  intro s l x hx hgap
  have est (k : σ) : |poly a k (r+1) x - D * (p k).eval x| ≤ (r:ℝ)+1 :=
    round_coeff (p k) r (le_sup (f := fun j => (p j).natDegree) (mem_univ k)) x hx D
  have h : 1/2 ≤ (p s).eval x - (p l).eval x := by
    linarith [(abs_lt.mp (hp s x hx)).1,(abs_lt.mp (hp l x hx)).2]
  have e := mul_le_mul_of_nonneg_left h (show 0 ≤ D by unfold D; positivity)
  have ls := (abs_le.mp (est s)).1
  have ll := (abs_le.mp (est l)).2
  unfold D at e ls ll
  linarith [Nat.cast_nonneg (α := ℝ) r]
theorem continuous_ranking (f : σ → ℝ → ℝ)
    (hf : ∀ s, ContinuousOn (f s) (Set.Icc 0 1))
    (h : ℕ) (hh : 2 ≤ h) (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) (hv : v < 1) :
    ∃ (G : σ → List ℕ) (m L : ℕ) (δ : ℝ), 0 < δ ∧
    (∀ s, Legal h (G s) ∧ (∀ j ∈ G s, 4 ≤ j) ∧ (G s).sum = m ∧ (G s).length = L) ∧
    ∀ t : ℝ, 0 < t → ∀ s l : σ,
      X (exp t-1) ∈ Set.Icc u v → f l (X (exp t-1)) + 1 ≤ f s (X (exp t-1)) →
      δ ≤ log (coverProduct (exp t-1) (G s) / coverProduct (exp t-1) (G l)) := by
  obtain ⟨a,r,hr⟩ := integer_scores f hf
  have hv0 := hu.le.trans huv
  have small : ∀ᶠ (K : ℕ) in atTop, ∀ s l, 4*v^K*distance a s l (r+1) ≤ 1-v := by
    apply eventually_all.mpr
    intro s
    apply eventually_all.mpr
    intro l
    have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hv0 hv).const_mul
      (4:ℝ)).mul_const (distance a s l (r+1))
    exact (ht.eventually (gt_mem_nhds (by simpa using sub_pos.mpr hv : 4*0*distance a s l (r+1) < 1-v))).mono
      fun _ hlt => le_of_lt hlt
  obtain ⟨K,hK,hs⟩ := ((eventually_ge_atTop h).and small).exists
  obtain ⟨G,hg,he⟩ := lemma5 a K h r hK
  refine ⟨G,∑ i ∈ range (r+1), (8*(K+i)+4) * width a i,3 * ∑ i ∈ range (r+1), width a i,(1-v)*u^K,mul_pos (sub_pos.mpr hv) (pow_pos hu _),?_,?_⟩
  · intro s
    obtain ⟨hl,hm,hc⟩ := hg s
    exact ⟨hl,fun j hj => by have := (hl j hj).1; omega,hm,hc⟩
  intro t ht s l hx hgap
  have hy := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  rw [cover_eq_F hy, cover_eq_F hy]
  let x := X (exp t-1)
  have hu' : u ≤ x := hx.1
  have hv' : x ≤ v := hx.2
  have hx0 := hu.trans_le hu'
  have hx1 := hv'.trans_lt hv
  have hp := hr s l x ⟨hx0.le,hx1.le⟩ hgap
  have hd : 0 ≤ distance a s l (r+1) := by unfold distance; positivity
  have herr : 4*x^(2*K)*distance a s l (r+1) ≤ (1-v)*x^K := by
    rw [two_mul, pow_add]
    calc
      _ = 4*x^K*distance a s l (r+1)*x^K := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hx0.le hv' K) (by norm_num : (0:ℝ) ≤ 4)) hd)
          (hs s l)) (by positivity)
  have hmain : 2*(1-v)*x^K ≤ 2*(1-x)*x^K*(poly a s (r+1) x-poly a l (r+1) x) := by
    apply le_trans (b := 2*(1-x)*x^K)
    · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · exact le_mul_of_one_le_right (by have := sub_pos.mpr hx1; positivity) hp
  have low := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hu' K) (sub_nonneg.mpr hv.le)
  have hh' := (abs_le.mp (he (exp t-1) hy s l)).1
  dsimp [x] at hmain low herr
  linarith
variable {ι : Type} [Fintype ι]
theorem interpolate (a b : ι → ℝ)
    (sep : ∀ i j, i ≠ j → Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j)))
    (z : ι → ℝ) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ i, ∀ x ∈ Set.Icc (a i) (b i), f x = z i := by
  classical
  let d (i : ι) (x : ℝ) := max (0:ℝ) (max (a i-x) (x-b i))
  have nn (i : ι) (x : ℝ) : 0 ≤ d i x := le_max_left _ _
  have zro (i : ι) (x : ℝ) : d i x = 0 ↔ x ∈ Set.Icc (a i) (b i) := by
    rw [show d i x = 0 ↔ d i x ≤ 0 from ⟨fun e => e.le, fun h => le_antisymm h (nn i x)⟩]
    simp [d, max_le_iff, Set.mem_Icc, and_comm]
  have ct (i : ι) : Continuous (d i) := by unfold d; fun_prop
  have den (i j : ι) (h : i ≠ j) (x : ℝ) : d i x + d j x ≠ 0 := by
    intro e
    exact Set.disjoint_left.mp (sep i j h) ((zro i x).mp (by linarith [nn i x,nn j x]))
      ((zro j x).mp (by linarith [nn i x,nn j x]))
  let w (i : ι) (x : ℝ) := ∏ j ∈ univ.erase i, d j x / (d i x+d j x)
  refine ⟨fun x => ∑ i, z i * w i x, ?_, ?_⟩
  · apply continuous_finsetSum
    intro i _
    apply continuous_const.mul
    apply continuous_finsetProd
    intro j hj
    exact (ct j).div ((ct i).add (ct j)) (den i j (ne_of_mem_erase hj).symm)
  intro i x hx
  have hi := (zro i x).mpr hx
  change ∑ j, z j * w j x = z i
  rw [sum_eq_single i]
  · have h : w i x = 1 := by
      apply prod_eq_one
      intro j hj
      have e := den i j (ne_of_mem_erase hj).symm x
      rw [hi,zero_add] at e ⊢
      exact div_self e
    rw [h,mul_one]
  · intro j _ hj
    apply mul_eq_zero_of_right
    unfold w
    exact prod_eq_zero (mem_erase.mpr ⟨hj.symm,mem_univ i⟩) (by rw [hi,zero_div])
  · simp
theorem interval_scores (a b : ι → ℝ)
    (sep : ∀ i j, i ≠ j → Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j)))
    (z : ι → σ → ℤ) (h : ℕ) (hh : 2 ≤ h) (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) (hv : v < 1)
    (box : ∀ i, Set.Icc (a i) (b i) ⊆ Set.Icc u v) :
    ∃ (G : σ → List ℕ) (m L : ℕ) (δ : ℝ), 0 < δ ∧
    (∀ s, Legal h (G s) ∧ (∀ j ∈ G s, 4 ≤ j) ∧ (G s).sum = m ∧ (G s).length = L) ∧
    ∀ i, ∀ t : ℝ, 0 < t → X (exp t-1) ∈ Set.Icc (a i) (b i) →
    ∀ s l, z i l < z i s →
      δ ≤ log (coverProduct (exp t-1) (G s) / coverProduct (exp t-1) (G l)) := by
  choose f hc hz using fun s => interpolate a b sep (fun i => (z i s:ℝ))
  obtain ⟨G,m,L,δ,hδ,hg,win⟩ := continuous_ranking f (fun s => (hc s).continuousOn) h hh u v hu huv hv
  refine ⟨G,m,L,δ,hδ,hg,?_⟩
  intro i t ht hx s l hlt
  apply win t ht s l (box i hx)
  rw [hz s i _ hx,hz l i _ hx]
  exact_mod_cast (show z i l + 1 ≤ z i s by omega)
end Coupon.Scores
namespace Coupon.ExactInterpolation
open Real Complex
noncomputable section
def coeff (P : ℂ → ℂ) (d : ℕ) : ℂ :=
  iteratedDeriv d P 0 / (d.factorial : ℂ)
def IB (B P : ℂ → ℂ) (n : ℕ) (α t : ℝ) : ℂ :=
  1 / (2 * (π : ℂ)) * ∫ θ : ℝ in -π..π,
    P ((t : ℂ) * Complex.exp ((θ : ℂ) * I)) / B t *
      Complex.exp (-(((n : ℝ) * α : ℝ) : ℂ) * ((θ : ℂ) * I))
def kernel (P : ℂ → ℂ) (d : ℕ) (t θ : ℝ) : ℂ :=
  deriv (circleMap 0 t) θ * (1 / (circleMap 0 t θ)^(d+1) * P (circleMap 0 t θ))
theorem kernel_periodic (P : ℂ → ℂ) (d : ℕ) (t : ℝ) :
    Function.Periodic (kernel P d t) (2 * π) := by
  intro θ
  simp only [kernel, deriv_circleMap, periodic_circleMap 0 t θ]
theorem kernel_integral (P : ℂ → ℂ) (hP : Differentiable ℂ P) (d : ℕ) {t : ℝ}
    (ht : 0 < t) :
    (∫ θ : ℝ in -π..π, kernel P d t θ) =
      (2 * (π : ℂ) * I / d.factorial) * iteratedDeriv d P 0 := by
  have he := (kernel_periodic P d t).intervalIntegral_add_eq (-π) 0
  rw [show -π + 2*π = π by ring, zero_add] at he
  rw [he]
  have hc := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul
    (c := 0) ht d hP.differentiableOn
  simpa only [circleIntegral, sub_zero, smul_eq_mul, kernel] using hc
theorem kernel_phase (B P : ℂ → ℂ) (d : ℕ) {t : ℝ} (ht : 0 < t)
    (hb : B t ≠ 0) (θ : ℝ) :
    P ((t : ℂ) * Complex.exp ((θ : ℂ) * I)) / B t *
        Complex.exp (-(d : ℂ) * ((θ : ℂ) * I)) =
      ((t : ℂ)^d / (I * B t)) * kernel P d t θ := by
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  have hp := Complex.exp_ne_zero ((θ : ℂ) * I)
  have hi := Complex.I_ne_zero
  rw [neg_mul, Complex.exp_neg, Complex.exp_natCast_mul, kernel, deriv_circleMap,
      circleMap_zero, pow_succ, mul_pow]
  field_simp
theorem extract (B P : ℂ → ℂ) (hP : Differentiable ℂ P) (n d : ℕ)
    {α t : ℝ} (hd : (n : ℝ) * α = d) (ht : 0 < t) (hb : B t ≠ 0) :
    IB B P n α t = (t : ℂ)^d * coeff P d / B t := by
  unfold IB
  simp only [hd, Complex.ofReal_natCast, kernel_phase B P d ht hb]
  rw [intervalIntegral.integral_const_mul, kernel_integral P hP d ht, coeff]
  have hpi := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hi := Complex.I_ne_zero
  have hf : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  field_simp
theorem ratio (B P : ℂ → ℂ) (hB : Differentiable ℂ B) (hP : Differentiable ℂ P)
    (n d : ℕ) {α t : ℝ} (hd : (n : ℝ) * α = d) (ht : 0 < t)
    (hb : B t ≠ 0) (hc : coeff B d ≠ 0) :
    IB B P n α t / IB B B n α t = coeff P d / coeff B d := by
  rw [extract B P hP n d hd ht hb, extract B B hB n d hd ht hb]
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp
def psi (B : ℂ → ℂ) (z : ℝ) : ℝ := Real.log (B (Real.exp z)).re
def LB (B : ℂ → ℂ) (n : ℕ) (α z : ℝ) : ℝ :=
  psi B z - (n : ℝ) * α * z + Real.log (IB B B n α (Real.exp z)).re
theorem self_integral (B : ℂ → ℂ) (hB : Differentiable ℂ B) (n d : ℕ)
    {α t b c : ℝ} (hd : (n : ℝ) * α = d) (ht : 0 < t)
    (hb : 0 < b) (hc : 0 < c) (eb : B t = b) (ec : coeff B d = c) :
    IB B B n α t = ((t^d * c / b : ℝ) : ℂ) ∧ 0 < (IB B B n α t).re := by
  have hb' : B t ≠ 0 := by rw [eb]; exact Complex.ofReal_ne_zero.mpr hb.ne'
  rw [extract B B hB n d hd ht hb', eb, ec, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  exact ⟨rfl, div_pos (mul_pos (pow_pos ht d) hc) hb⟩
theorem log_identity (B : ℂ → ℂ) (hB : Differentiable ℂ B) (n d : ℕ)
    {α z b c : ℝ} (hd : (n : ℝ) * α = d) (hb : 0 < b) (hc : 0 < c)
    (eb : B (Real.exp z) = b) (ec : coeff B d = c) :
    LB B n α z = Real.log c := by
  have ht := Real.exp_pos z
  have hp := pow_pos ht d
  rw [LB, psi, (self_integral B hB n d hd ht hb hc eb ec).1, eb, hd,
      Complex.ofReal_re, Complex.ofReal_re, Real.log_div (mul_pos hp hc).ne' hb.ne',
      Real.log_mul hp.ne' hc.ne', Real.log_pow, Real.log_exp]
  ring
theorem interpolation (B P : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hP : Differentiable ℂ P) (n d : ℕ) (hn : 0 < n)
    {z b c : ℝ} (hb : 0 < b) (hc : 0 < c) (eb : B (Real.exp z) = b)
    (ec : coeff B d = c) :
    let α : ℝ := (d : ℝ) / n
    let t := Real.exp z
    LB B n α z = Real.log c ∧ IB B P n α t / IB B B n α t = coeff P d / coeff B d := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd : (n : ℝ) * ((d : ℝ) / n) = d := mul_div_cancel₀ _ hn'
  have hb' : B (Real.exp z) ≠ 0 := by rw [eb]; exact Complex.ofReal_ne_zero.mpr hb.ne'
  have hc' : coeff B d ≠ 0 := by rw [ec]; exact Complex.ofReal_ne_zero.mpr hc.ne'
  exact ⟨log_identity B hB n d hd hb hc eb ec,
    ratio B P hB hP n d hd (Real.exp_pos z) hb' hc'⟩
theorem coeff_of_self_integral (B : ℂ → ℂ) (hB : Differentiable ℂ B) (n d : ℕ)
    {α t b a : ℝ} (hd : (n : ℝ) * α = d) (ht : 0 < t)
    (hb : 0 < b) (ha : 0 < a) (eb : B t = b) (ea : IB B B n α t = a) :
    coeff B d = ((a*b/t^d : ℝ) : ℂ) ∧ 0 < a*b/t^d := by
  have hb' : B t ≠ 0 := by rw [eb]; exact Complex.ofReal_ne_zero.mpr hb.ne'
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  refine ⟨?_, div_pos (mul_pos ha hb) (pow_pos ht d)⟩
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul, ← ea,
      extract B B hB n d hd ht hb', ← eb]
  field_simp
theorem interpolation_from_integral (B P : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hP : Differentiable ℂ P) (n d : ℕ) (hn : 0 < n)
    {z b a : ℝ} (hb : 0 < b) (ha : 0 < a) (eb : B (Real.exp z) = b)
    (ea : IB B B n ((d : ℝ)/n) (Real.exp z) = a) :
    let α : ℝ := (d : ℝ) / n
    let t := Real.exp z
    0 < (coeff B d).re ∧ (coeff B d).im = 0 ∧
      LB B n α z = Real.log (coeff B d).re ∧
      IB B P n α t / IB B B n α t = coeff P d / coeff B d := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd : (n : ℝ) * ((d : ℝ) / n) = d := mul_div_cancel₀ _ hn'
  obtain ⟨ec, hc⟩ := coeff_of_self_integral B hB n d hd (Real.exp_pos z) hb ha eb ea
  obtain ⟨hl, hr⟩ := interpolation B P hB hP n d hn hb hc eb ec
  refine ⟨?_, ?_, ?_, hr⟩
  · rw [ec, Complex.ofReal_re]; exact hc
  · rw [ec, Complex.ofReal_im]
  · rw [ec, Complex.ofReal_re]; exact hl
end
end Coupon.ExactInterpolation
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
namespace Coupon.LimitPolynomial
open Polynomial Filter Topology Real
noncomputable section
def P (r : ℕ) (b : ℕ → ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range (r+1), C (b i) * X^i
def locations {r : ℕ} (z : Fin r → ℝ) : Multiset ℝ := Finset.univ.val.map z
theorem locations_card {r : ℕ} (z : Fin r → ℝ) : (locations z).card = r := by
  simp [locations]
theorem coeff_P (r : ℕ) (b : ℕ → ℝ) (i : ℕ) :
    (P r b).coeff i = if i ≤ r then b i else 0 := by
  simp only [P, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
theorem degree_le (r : ℕ) (b : ℕ → ℝ) : (P r b).natDegree ≤ r := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_P, ite_eq_right (by omega)]
theorem eval_P (r : ℕ) (b : ℕ → ℝ) :
    (fun x => (P r b).eval x) = RolleZeros.poly r b := by
  funext x
  simp [P, RolleZeros.poly, Polynomial.eval_finsetSum]
theorem iter_deriv (p : ℝ[X]) (j : ℕ) :
    ((deriv^[j]) (fun x => p.eval x)) =
      fun x => ((derivative^[j]) p).eval x := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have e : deriv (fun x => p.eval x) = fun x => p.derivative.eval x := by
      funext x
      exact p.deriv
    rw [e, ih]
variable {r : ℕ} {b : ℕ → ℝ} {z : Fin r → ℝ}
def Vanishes (b : ℕ → ℝ) (z : Fin r → ℝ) : Prop :=
  ∀ w : ℝ, ∀ j < (locations z).count w, ((deriv^[j]) (RolleZeros.poly r b)) w = 0
theorem P_ne (nonzero : ∃ i ≤ r, b i ≠ 0) : P r b ≠ 0 := by
  obtain ⟨i,hi,h⟩ := nonzero
  intro e
  have v := coeff_P r b i
  rw [e, coeff_zero, ite_eq_left hi] at v
  exact h v.symm
theorem roots_le (nonzero : ∃ i ≤ r, b i ≠ 0) (zeros : Vanishes b z) :
    locations z ≤ (P r b).roots := by
  apply Multiset.le_iff_count.mpr
  intro w
  rw [Polynomial.count_roots]
  by_contra! h
  have bad := Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative
    (P_ne nonzero) (t := w) (n := (P r b).rootMultiplicity w) (by
      intro j hj
      have e := zeros w j (lt_of_le_of_lt hj h)
      rw [← eval_P, iter_deriv] at e
      exact e)
  exact lt_irrefl _ bad
theorem full_degree (nonzero : ∃ i ≤ r, b i ≠ 0) (zeros : Vanishes b z) :
    (P r b).natDegree = r ∧ (P r b).roots = locations z := by
  have h := roots_le nonzero zeros
  have e := Multiset.card_le_card h
  rw [locations_card] at e
  have u := (P r b).card_roots'
  have v := degree_le r b
  refine ⟨by omega, (Multiset.eq_of_le_of_card_le h ?_).symm⟩
  rw [locations_card]
  exact u.trans v
theorem factorization (nonzero : ∃ i ≤ r, b i ≠ 0) (zeros : Vanishes b z) :
    b r ≠ 0 ∧ ∀ w : ℝ, RolleZeros.poly r b w = b r * ∏ i, (w - z i) := by
  obtain ⟨d,h⟩ := full_degree nonzero zeros
  have lead : (P r b).leadingCoeff = b r := by
    rw [Polynomial.leadingCoeff, d, coeff_P, ite_eq_left (Nat.le_refl _)]
  refine ⟨lead ▸ (Polynomial.leadingCoeff_ne_zero.mpr (P_ne nonzero)), ?_⟩
  have fac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P r b)
    (by rw [h, locations_card, d])
  rw [h,lead,locations,Multiset.map_map] at fac
  intro w
  rw [← eval_P]
  change (P r b).eval w = _
  rw [← fac, Polynomial.eval_mul, Polynomial.eval_C,
    ← Finset.prod_eq_multiset_prod, Polynomial.eval_prod]
  simp
theorem root_product (nonzero : ∃ i ≤ r, b i ≠ 0) (zeros : Vanishes b z) :
    b r ≠ 0 ∧ |b r| * (∏ i, |z i|) = |b 0| := by
  obtain ⟨lead,fac⟩ := factorization nonzero zeros
  have c : RolleZeros.poly r b 0 = b 0 := by
    unfold RolleZeros.poly
    rw [Finset.sum_range_succ']
    simp
  have e := congrArg abs (fac 0)
  rw [c,abs_mul,Finset.abs_prod] at e
  exact ⟨lead, by simpa using e.symm⟩
theorem no_zero_limit (nonzero : ∃ i ≤ r, b i ≠ 0) (zeros : Vanishes b z)
    (bound : (4+2*(r:ℝ))*|b r| ≤ |b 0|) :
    b 0 ≠ 0 ∧ ∀ i, z i ≠ 0 := by
  obtain ⟨lead,e⟩ := root_product nonzero zeros
  have h : 0 < |b 0| := lt_of_lt_of_le
    (mul_pos (by positivity) (abs_pos.mpr lead)) bound
  refine ⟨abs_pos.mp h, ?_⟩
  intro i hi
  have zero : (∏ j, |z j|) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi,abs_zero])
  rw [zero,mul_zero] at e
  exact h.ne e
theorem roots_eq (x : Fin r → ℝ) (nonzero : ∃ i ≤ r, b i ≠ 0)
    (zeros : Vanishes b (fun i => exp (-x i))) :
    b r ≠ 0 ∧ |b r| * (∏ i, exp (-x i)) = |b 0| := by
  simpa only [abs_of_pos (exp_pos _)] using root_product nonzero zeros
open RolleZeros
def Clusters (I : Domains) (f : RolleZeros.Field) (z : Fin r → ℝ) :=
  ∀ w : ℝ, 0 < (locations z).count w → Cluster I f ((locations z).count w) w
theorem cluster_vanishes {I : Domains} {ε : Frame} {a : ℕ → ℕ → ℝ}
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ y ∈ I n, 0 < y)
    (small : ∀ i ≤ r, Small I r (ε i))
    (ha : ∀ i ≤ r, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (clusters : Clusters I (fun n => mix r (fun i n y => 1 + ε i n y) (a n) n) z) :
    Vanishes b z := by
  intro w j hj
  exact (perturbed_monomials hc hp small).2 _ w a b ha
    (clusters w (by omega)) j hj
theorem cluster_region {I : Domains} {ε : Frame} {a : ℕ → ℕ → ℝ} (x : Fin r → ℝ)
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ y ∈ I n, 0 < y)
    (small : ∀ i ≤ r, Small I r (ε i))
    (ha : ∀ i ≤ r, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (clusters : Clusters I (fun n => mix r (fun i n y => 1 + ε i n y) (a n) n)
      (fun i => exp (-x i)))
    (nonzero : ∃ i ≤ r, b i ≠ 0) (bound : (4+2*(r:ℝ))*|b r| ≤ |b 0|) :
    ∑ i, x i ≤ -log (4+2*(r:ℝ)) := by
  obtain ⟨lead,prod⟩ := roots_eq x nonzero (cluster_vanishes hc hp small ha clusters)
  exact RootOrder.normalized_region x (b 0) (b r) lead bound prod
theorem roots_strict {J : Set ℝ} {f : ℝ → ℝ} {u : ℕ → ℝ} (h : Roots J f r u) :
    StrictMono (fun i : Fin r => u i.val) := by
  cases r with
  | zero => intro i; exact Fin.elim0 i
  | succ k =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact h.2 i.val (Nat.succ_lt_succ i.isLt)
theorem extract_clusters {I : Domains} {f : RolleZeros.Field} {u : ℕ → ℕ → ℝ}
    (roots : ∀ᶠ n in atTop, Roots (I n) (f n) r (u n))
    (lim : ∀ i : Fin r, Tendsto (fun n => u n i.val) atTop (𝓝 (z i))) :
    Clusters I f z := by
  intro w _
  let S := Finset.univ.filter (fun i : Fin r => w = z i)
  let p := (locations z).count w
  have card : S.card = p := by
    exact (Multiset.count_map z Finset.univ.val w).symm
  let e : Fin p ↪o Fin r := S.orderEmbOfFin card
  let v := fun n i => if hi : i < p then u n (e ⟨i,hi⟩).val else (0:ℝ)
  have ev (n i : ℕ) (hi : i < p) : v n i = u n (e ⟨i,hi⟩).val := dite_eq_left hi
  refine ⟨v, roots.mono ?_, ?_⟩
  · intro n hn
    constructor
    · intro i hi
      rw [ev n i hi]
      exact hn.1 _ (e ⟨i,hi⟩).isLt
    · intro i hi
      have hs : i < p := by omega
      rw [ev n i hs, ev n (i+1) hi]
      exact roots_strict hn (e.strictMono (show (⟨i,hs⟩ : Fin p) < ⟨i+1,hi⟩ from Nat.lt_succ_self _))
  · intro i hi
    have mem : e ⟨i,hi⟩ ∈ S := Finset.orderEmbOfFin_mem S card _
    have eq : w = z (e ⟨i,hi⟩) := (Finset.mem_filter.mp mem).2
    have t := lim (e ⟨i,hi⟩)
    rw [← eq] at t
    simpa only [ev _ i hi] using t
theorem ordered_region {I : Domains} {ε : Frame} {a u : ℕ → ℕ → ℝ} (x : Fin r → ℝ)
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ y ∈ I n, 0 < y)
    (small : ∀ i ≤ r, Small I r (ε i))
    (ha : ∀ i ≤ r, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (roots : ∀ᶠ n in atTop, Roots (I n)
      (mix r (fun i n y => 1 + ε i n y) (a n) n) r (u n))
    (lim : ∀ i : Fin r, Tendsto (fun n => u n i.val) atTop (𝓝 (exp (-x i))))
    (nonzero : ∃ i ≤ r, b i ≠ 0) (bound : (4+2*(r:ℝ))*|b r| ≤ |b 0|) :
    ∑ i, x i ≤ -log (4+2*(r:ℝ)) :=
  cluster_region x hc hp small ha (extract_clusters roots lim) nonzero bound
theorem normalized_nonzero {a : ℕ → ℕ → ℝ} {M : ℕ → ℝ}
    (pos : ∀ n, 0 < M n)
    (attain : ∀ n, ∃ i ≤ r, |a n i| = M n)
    (lim : ∀ i ≤ r, Tendsto (fun n => a n i / M n) atTop (𝓝 (b i))) :
    ∃ i ≤ r, b i ≠ 0 := by
  by_contra! h
  have small : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (r+1), |a n i / M n| < 1 := by
    rw [eventually_all_finset]
    intro i hi
    have hr : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have t := (lim i hr).abs
    exact t.eventually (gt_mem_nhds (by rw [h i hr, abs_zero]; exact zero_lt_one))
  obtain ⟨n,hn⟩ := small.exists
  obtain ⟨i,hi,e⟩ := attain n
  have bad := hn i (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi))
  rw [abs_div, e, abs_of_pos (pos n), div_self (pos n).ne'] at bad
  exact lt_irrefl _ bad
theorem eventual_bounds {a : ℕ → ℕ → ℝ} {M k : ℕ → ℝ}
    (lead : b r ≠ 0)
    (pos : ∀ n, 1 ≤ M n)
    (short : ∀ n, 4 ≤ k n)
    (upper : ∀ n, (k n + 2*r)*|a n r| ≤ 1)
    (lim : Tendsto (fun n => a n r / M n) atTop (𝓝 (b r))) :
    ∀ᶠ n in atTop, M n ≤ 2 / |b r| ∧ k n ≤ 2 / |b r| := by
  have h := abs_pos.mpr lead
  have e := lim.abs.eventually (lt_mem_nhds (show |b r|/2 < |b r| by linarith))
  filter_upwards [e] with n hn
  have p := pos n
  have pm : 0 < M n := by linarith
  rw [abs_div, abs_of_pos pm, lt_div_iff₀ pm] at hn
  have s := short n
  have q : k n * |a n r| ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith : k n ≤ k n + 2*r) (abs_nonneg _)) (upper n)
  have t : |a n r| ≤ 1 :=
    le_trans (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ k n by linarith)) q
  have w : |b r|/2 ≤ |a n r| :=
    le_trans (le_mul_of_one_le_right (by positivity) p) hn.le
  constructor
  · rw [le_div_iff₀ h]
    linarith
  · rw [le_div_iff₀ h]
    linarith [mul_le_mul_of_nonneg_left w (show 0 ≤ k n by linarith)]
theorem normalized_limits {I : Domains} {ε : Frame} {a u : ℕ → ℕ → ℝ} {M k : ℕ → ℝ}
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ y ∈ I n, 0 < y)
    (small : ∀ i ≤ r, Small I r (ε i))
    (pos : ∀ n, 1 ≤ M n)
    (attain : ∀ n, ∃ i ≤ r, |a n i| = M n)
    (lower : ∀ n, 1 ≤ |a n 0|) (short : ∀ n, 4 ≤ k n)
    (upper : ∀ n, (k n + 2*r)*|a n r| ≤ 1)
    (ha : ∀ i ≤ r, Tendsto (fun n => a n i / M n) atTop (𝓝 (b i)))
    (roots : ∀ᶠ n in atTop, Roots (I n)
      (mix r (fun i n y => 1 + ε i n y) (fun i => a n i / M n) n) r (u n))
    (lim : ∀ i : Fin r, Tendsto (fun n => u n i.val) atTop (𝓝 (z i))) :
    b r ≠ 0 ∧ b 0 ≠ 0 ∧ (∀ i, z i ≠ 0) ∧ |b r| * (∏ i, |z i|) = |b 0| ∧
      (4+2*(r:ℝ))*|b r| ≤ |b 0| ∧
      ∀ᶠ n in atTop, M n ≤ 2 / |b r| ∧ k n ≤ 2 / |b r| := by
  have p (n : ℕ) : 0 < M n := lt_of_lt_of_le zero_lt_one (pos n)
  have nz := normalized_nonzero p attain ha
  have top := ha r le_rfl
  have bound := RootOrder.after_normalization (r := r) (fun n => a n 0)
    (fun n => a n r) k M lower upper short p (ha 0 (Nat.zero_le _)) top
  have vanish := cluster_vanishes (a := fun n i => a n i / M n)
    hc hp small ha (extract_clusters roots lim)
  obtain ⟨lead,prod⟩ := root_product nz vanish
  obtain ⟨base,none⟩ := no_zero_limit nz vanish bound
  exact ⟨lead,base,none,prod,bound,eventual_bounds lead pos short upper top⟩
theorem scale_roots {J : Set ℝ} {H : Frame} {a u : ℕ → ℝ} {n : ℕ}
    (s : ℝ) (h : Roots J (mix r H a n) r u) :
    Roots J (mix r H (fun i => a i / s) n) r u := by
  refine ⟨fun i hi => ⟨(h.1 i hi).1, ?_⟩, h.2⟩
  have e := congrArg (fun t : ℝ => s⁻¹ * t) (h.1 i hi).2
  simp only [mix, Finset.mul_sum, mul_zero] at e
  unfold mix
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro j _
  ring
theorem normalized_region {I : Domains} {ε : Frame} {a u : ℕ → ℕ → ℝ} {M k : ℕ → ℝ}
    (x : Fin r → ℝ)
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ y ∈ I n, 0 < y)
    (small : ∀ i ≤ r, Small I r (ε i))
    (pos : ∀ n, 1 ≤ M n)
    (attain : ∀ n, ∃ i ≤ r, |a n i| = M n)
    (lower : ∀ n, 1 ≤ |a n 0|) (short : ∀ n, 4 ≤ k n)
    (upper : ∀ n, (k n + 2*r)*|a n r| ≤ 1)
    (ha : ∀ i ≤ r, Tendsto (fun n => a n i / M n) atTop (𝓝 (b i)))
    (roots : ∀ᶠ n in atTop, Roots (I n)
      (mix r (fun i n y => 1 + ε i n y) (a n) n) r (u n))
    (lim : ∀ i : Fin r, Tendsto (fun n => u n i.val) atTop (𝓝 (exp (-x i)))) :
    ∑ i, x i ≤ -log (4+2*(r:ℝ)) := by
  obtain ⟨lead,_,_,prod,bound,_⟩ :=
    normalized_limits (z := fun i => exp (-x i)) hc hp small pos attain lower short upper ha
      (roots.mono fun n hn => scale_roots (M n) hn) lim
  simp only [abs_of_pos (exp_pos _)] at prod
  exact RootOrder.normalized_region x (b 0) (b r) lead bound prod
end
end Coupon.LimitPolynomial
