module
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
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
namespace Coupon.MixtureMoments
open Finset Real SaddleReal Filter Set MeasureTheory
open scoped Topology NNReal
noncomputable section
def poisson (t : ℝ) (d : ℕ) : ℝ := exp (-t) * (t^d / d.factorial)
def positivePoisson (t : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 0 else (t^d / d.factorial) / (exp t - 1)
variable {t : ℝ}
theorem poisson_nonneg (ht : 0 < t) (d : ℕ) : 0 ≤ poisson t d := by
  unfold poisson
  positivity
theorem poisson_sum (t : ℝ) : HasSum (poisson t) 1 := by
  have e : HasSum (fun d : ℕ => t^d / d.factorial) (exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  have h := e.mul_left (exp (-t))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h
theorem positive_condition (ht : 0 < t) (d : ℕ) :
    0 < 1 - poisson t 0 ∧ positivePoisson t d =
      if d = 0 then 0 else poisson t d / (1 - poisson t 0) := by
  have hy := pos_y ht
  have e : 1 - poisson t 0 = exp (-t) * (exp t - 1) := by
    simp only [poisson, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [e]
  refine ⟨mul_pos (exp_pos _) hy, ?_⟩
  by_cases hd : d = 0
  · simp [hd, positivePoisson]
  · rw [positivePoisson, ite_eq_right hd, ite_eq_right hd, poisson,
      mul_div_mul_left _ _ (Real.exp_ne_zero _)]
theorem positive_nonneg (ht : 0 < t) (d : ℕ) : 0 ≤ positivePoisson t d := by
  have h := pos_y ht
  unfold positivePoisson
  split <;> positivity
theorem positive_pgf (t s : ℝ) :
    HasSum (fun d => positivePoisson t d * s^d) ((exp (t*s) - 1) / (exp t - 1)) := by
  have e : HasSum (fun d : ℕ => (t*s)^d / d.factorial) (exp (t*s)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  refine ((e.sub (hasSum_ite_eq (0:ℕ) (1:ℝ))).div_const (exp t - 1)).congr_fun ?_
  intro d
  by_cases hd : d = 0
  · simp [hd,positivePoisson]
  · simp only [positivePoisson, ite_eq_right hd, sub_zero, mul_pow]
    ring
theorem positive_sum (ht : 0 < t) : HasSum (positivePoisson t) 1 := by
  simpa [div_self (pos_y ht).ne'] using positive_pgf t 1
def convolution (t : ℝ) : ℕ → ℕ → ℝ
  | 0, d => if d = 0 then 1 else 0
  | k+1, d => ∑ j ∈ range (d+1), convolution t k j * positivePoisson t (d-j)
theorem convolution_nonneg (ht : 0 < t) (k d : ℕ) : 0 ≤ convolution t k d := by
  induction k generalizing d with
  | zero => rw [convolution]; split <;> positivity
  | succ k ih =>
    rw [convolution]
    exact sum_nonneg fun j _ => mul_nonneg (ih _) (positive_nonneg ht _)
theorem convolution_pgf (t s : ℝ) (k : ℕ) :
    HasSum (fun d => convolution t k d * s^d) (((exp (t*s)-1)/(exp t-1))^k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine (hasSum_ite_eq (0:ℕ) (1:ℝ)).congr_fun ?_
    intro d
    by_cases h : d = 0 <;> simp [convolution,h]
  | succ k ih =>
    have e := positive_pgf t s
    have p := hasSum_sum_range_mul_of_summable_norm ih.summable.norm e.summable.norm
    rw [ih.tsum_eq, e.tsum_eq, ← pow_succ] at p
    refine p.congr_fun ?_
    intro d
    rw [convolution, sum_mul]
    apply sum_congr rfl
    intro j hj
    have c : s^j * s^(d-j) = s^d := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
    conv_lhs => rw [← c]
    ring
theorem convolution_sum (ht : 0 < t) (k : ℕ) : HasSum (convolution t k) 1 := by
  simpa [div_self (pos_y ht).ne'] using convolution_pgf t 1 k
variable (P : Data)
def B (t : ℝ) := Q P (exp t - 1)
theorem B_pos (ht : 0 < t) : 0 < B P t :=
  mul_pos (pow_pos (pos_y ht) _) (pos_base P (pos_y ht).le)
theorem Q_expansion (y : ℝ) :
    Q P y = ∑ i ∈ range (P.r+1), P.a i * y^(P.m+i) := by
  rw [Q, mom, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [pow_add, pow_zero, one_mul]
  ring
def weight (t : ℝ) (i : ℕ) := P.a i * (exp t - 1)^(P.m+i) / B P t
theorem weight_nonneg (ht : 0 < t) (i : ℕ) (hi : i ∈ range (P.r+1)) :
    0 ≤ weight P t i :=
  div_nonneg (mul_nonneg (P.an i (Nat.le_of_lt_succ (mem_range.mp hi)))
    (pow_nonneg (pos_y ht).le _)) (B_pos P ht).le
theorem weight_sum (ht : 0 < t) : ∑ i ∈ range (P.r+1), weight P t i = 1 := by
  unfold weight
  rw [← sum_div, ← Q_expansion]
  exact div_self (B_pos P ht).ne'
theorem exponent_mean (ht : 0 < t) :
    ∑ i ∈ range (P.r+1), ((P.m+i:ℕ):ℝ) * weight P t i =
      degreeMean P (exp t - 1) := by
  have hy := pos_y ht
  have positive := pos_base P hy.le
  have e (i : ℕ) : ((P.m+i:ℕ):ℝ) * weight P t i = (P.m:ℝ)*weight P t i +
      (i:ℝ)^1 * P.a i * (exp t - 1)^i / mom P 0 (exp t - 1) := by
    rw [Nat.cast_add, pow_one, weight, B, Q, pow_add]
    field_simp
  simp_rw [e]
  rw [sum_add_distrib, ← mul_sum, weight_sum P ht, mul_one, ← sum_div]
  rfl
def mass (t : ℝ) (d : ℕ) :=
  ∑ i ∈ range (P.r+1), weight P t i * convolution t (P.m+i) d
theorem mass_nonneg (ht : 0 < t) (d : ℕ) : 0 ≤ mass P t d :=
  sum_nonneg fun i hi => mul_nonneg (weight_nonneg P ht i hi) (convolution_nonneg ht _ _)
theorem mixture_pgf (ht : 0 < t) (s : ℝ) :
    HasSum (fun d => mass P t d * s^d) (B P (t*s) / B P t) := by
  let f (i d : ℕ) := weight P t i * (convolution t (P.m+i) d * s^d)
  have e : ∀ i ∈ range (P.r+1), HasSum (f i) (P.a i * (exp (t*s)-1)^(P.m+i) / B P t) := by
    intro i _
    have y := pos_y ht
    have h := (convolution_pgf t s (P.m+i)).mul_left (weight P t i)
    have id : weight P t i * ((exp (t*s)-1) / (exp t-1))^(P.m+i) =
        P.a i * (exp (t*s)-1)^(P.m+i) / B P t := by
      rw [weight, div_pow]
      have e₀ := B_pos P ht
      field_simp
    rw [id] at h
    exact h
  rw [show B P (t*s) = _ from Q_expansion P (exp (t*s)-1), sum_div]
  refine (hasSum_sum (f := f) e).congr_fun ?_
  intro d
  simp only [mass, sum_mul, mul_assoc, f]
theorem mass_sum (ht : 0 < t) : HasSum (mass P t) 1 := by
  simpa [div_self (B_pos P ht).ne'] using mixture_pgf P ht 1
def coefficient (d : ℕ) : ℝ :=
  ∑ i ∈ range (P.r+1), P.a i * (((P.m+i).factorial : ℝ) *
    (WordSeries.stirling d (P.m+i) : ℝ) / d.factorial)
theorem B_series (x : ℝ) :
    HasSum (fun d => coefficient P d * x^d) (B P x) := by
  let f (i d : ℕ) := P.a i * (((P.m+i).factorial : ℝ) *
    (WordSeries.stirling d (P.m+i) : ℝ) * x^d / d.factorial)
  have e : ∀ i ∈ range (P.r+1), HasSum (f i) (P.a i * (exp x - 1)^(P.m+i)) :=
    fun i _ => (WordSeries.onto_hasSum (P.m+i) x).mul_left _
  rw [B, Q_expansion]
  refine (hasSum_sum (f := f) e).congr_fun ?_
  intro d
  rw [coefficient, sum_mul]
  apply sum_congr rfl
  intro i _
  unfold f
  ring
theorem scalar_series {a : ℕ → ℝ} {f : ℝ → ℝ}
    (hs : ∀ x, HasSum (fun d => a d * x^d) (f x)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) 0 := by
  refine ⟨1, ?_, one_pos, ?_⟩
  · have h := (hs 1).summable.norm
    have e := (FormalMultilinearSeries.ofScalars ℝ a).le_radius_of_summable (r := 1)
      (by simpa [FormalMultilinearSeries.ofScalars_norm] using h)
    simpa using e
  · intro x _
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using hs x
theorem coefficient_taylor (d : ℕ) :
    coefficient P d = iteratedDeriv d (B P) 0 / d.factorial := by
  have h := scalar_series (B_series P)
  have an : AnalyticAt ℝ (B P) 0 := ⟨_,h⟩
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
    (h.eq_formalMultilinearSeries an.hasFPowerSeriesAt)) d
theorem mass_coefficient (ht : 0 < t) (d : ℕ) :
    mass P t d = t^d * coefficient P d / B P t := by
  have h (s : ℝ) : HasSum (fun k : ℕ => t^k * coefficient P k / B P t * s^k)
      (B P (t*s) / B P t) := by
    refine ((B_series P (t*s)).div_const (B P t)).congr_fun ?_
    intro k
    rw [mul_pow]
    ring
  have e := (scalar_series (mixture_pgf P ht)).eq_formalMultilinearSeries (scalar_series h)
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ e) d
theorem sum_integral {v : ℕ → ℝ} (hv : Integrable v Measure.count) :
    (∫ d, v d ∂Measure.count) = ∑' d, v d := by
  simp [integral_countable hv, measureReal_def]
theorem tilt_deriv {p : ℕ → ℝ} {g : ℝ → ℝ}
    (hs : ∀ x : ℝ, HasSum (fun d : ℕ => p d * exp ((d:ℝ)*x)) (g x)) (z : ℝ) :
    HasSum (fun d : ℕ => p d * d * exp ((d:ℝ)*z)) (deriv g z) := by
  let F (x : ℝ) (d : ℕ) := p d * exp ((d:ℝ) * x)
  let D (x : ℝ) (d : ℕ) := p d * d * exp ((d:ℝ) * x)
  have hF (x : ℝ) : Integrable (F x) Measure.count :=
    integrable_count_iff.mpr (hs x).summable.norm
  have eq : (fun x => ∫ d, F x d ∂Measure.count) = g := by
    funext x
    rw [sum_integral (hF x)]
    exact (hs x).tsum_eq
  have hd (d : ℕ) (x : ℝ) : HasDerivAt (fun u => F u d) (D x d) x := by
    have h := (((hasDerivAt_id' x).const_mul (d:ℝ)).exp).const_mul (p d)
    rw [mul_one, mul_comm (exp _) (d:ℝ), ← mul_assoc] at h
    exact h
  have dom (d : ℕ) (x : ℝ) (hx : x < z+1) : ‖D x d‖ ≤ ‖F (z+2) d‖ := by
    simp only [D,F,norm_mul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg d : 0 ≤ (d:ℝ)),
      abs_of_pos (exp_pos _),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      _ ≤ exp d * exp ((d:ℝ)*x) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (d:ℝ)]) (exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_left hx.le (Nat.cast_nonneg d : 0 ≤ (d:ℝ))]
  obtain ⟨hi,hg⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := Measure.count) (F := F) (F' := D) (bound := fun d => ‖F (z+2) d‖)
    (Iio_mem_nhds (show z < z+1 by linarith))
    (Eventually.of_forall fun x => (hF x).aestronglyMeasurable) (hF z)
    (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun d x hx => dom d x hx)
    (hF (z+2)).norm
    (Eventually.of_forall fun d x _ => hd d x)
  rw [eq, sum_integral hi] at hg
  rw [hg.deriv]
  exact (integrable_count_iff.mp hi).of_norm.hasSum
def G (t x : ℝ) := exp (psi P (log t+x) - psi P (log t))
theorem G_zero (t : ℝ) : G P t 0 = 1 := by simp [G]
theorem G_sum (ht : 0 < t) (x : ℝ) :
    HasSum (fun d : ℕ => mass P t d * exp ((d:ℝ)*x)) (G P t x) := by
  have eq : G P t x = B P (t*exp x) / B P t := by
    rw [G, exp_sub, psi, psi, exp_add, exp_log ht]
    exact congrArg₂ (· / ·) (Real.exp_log (B_pos P (mul_pos ht (exp_pos x))))
      (Real.exp_log (B_pos P ht))
  rw [eq]
  simpa only [Real.exp_natCast_mul] using mixture_pgf P ht (exp x)
theorem G_deriv (t x : ℝ) :
    HasDerivAt (G P t) (G P t x * deriv (psi P) (log t+x)) x := by
  have e := ((psi_deriv P (log t+x)).differentiableAt.hasDerivAt.comp x
    ((hasDerivAt_id' x).const_add (log t))).sub_const (psi P (log t))
  have h := e.exp
  rw [mul_one] at h
  exact h
theorem psi_twice (x : ℝ) : DifferentiableAt ℝ (deriv (psi P)) x := by
  have eq : deriv (psi P) = mean P ∘ exp := funext fun y => (psi_deriv P y).deriv
  obtain ⟨_,h,_⟩ := mean_deriv P (exp_pos x)
  rw [eq]
  exact (h.comp x (hasDerivAt_exp x)).differentiableAt
theorem G_first (t : ℝ) : deriv (G P t) 0 = deriv (psi P) (log t) := by
  rw [(G_deriv P t 0).deriv, G_zero, add_zero, one_mul]
theorem G_second (t : ℝ) : deriv (deriv (G P t)) 0 =
    deriv (psi P) (log t)^2 + deriv (deriv (psi P)) (log t) := by
  have eq : deriv (G P t) = fun x => G P t x * deriv (psi P) (log t+x) :=
    funext fun x => (G_deriv P t x).deriv
  rw [eq]
  have e := (psi_twice P (log t+0)).hasDerivAt.comp 0
    ((hasDerivAt_id' (0:ℝ)).const_add (log t))
  have h := (G_deriv P t 0).fun_mul e
  simpa only [Function.comp_def, G_zero, one_mul, add_zero, mul_one, sq] using h.deriv
theorem tilt_moments {p : ℕ → ℝ} {g : ℝ → ℝ}
    (hs : ∀ x : ℝ, HasSum (fun d : ℕ => p d * exp ((d:ℝ)*x)) (g x)) (h₀ : g 0 = 1) :
    HasSum (fun d : ℕ => p d * d) (deriv g 0) ∧
    HasSum (fun d : ℕ => p d * (d:ℝ)^2) (deriv (deriv g) 0) ∧
    HasSum (fun d : ℕ => p d * ((d:ℝ) - deriv g 0)^2)
      (deriv (deriv g) 0 - (deriv g 0)^2) := by
  have h : HasSum p 1 := by simpa only [h₀, mul_zero, exp_zero, mul_one] using hs 0
  have h₁ : HasSum (fun d : ℕ => p d * d) (deriv g 0) := by
    simpa only [mul_zero, exp_zero, mul_one] using tilt_deriv hs 0
  have h₂ : HasSum (fun d : ℕ => p d * (d:ℝ)^2) (deriv (deriv g) 0) := by
    simpa only [mul_zero, exp_zero, mul_one, mul_assoc, sq] using
      tilt_deriv (p := fun d => p d * d) (tilt_deriv hs) 0
  refine ⟨h₁,h₂,?_⟩
  have v := (h₂.sub (h₁.mul_right (2*deriv g 0))).add (h.mul_right ((deriv g 0)^2))
  rw [show deriv (deriv g) 0 - deriv g 0 * (2*deriv g 0) + 1 * (deriv g 0)^2 =
    deriv (deriv g) 0 - (deriv g 0)^2 by ring] at v
  refine v.congr_fun ?_
  intro d
  ring
theorem mean_variance (ht : 0 < t) :
    HasSum (fun d : ℕ => mass P t d * d) (deriv (psi P) (log t)) ∧
    HasSum (fun d : ℕ => mass P t d * (d:ℝ)^2)
      (deriv (psi P) (log t)^2 + deriv (deriv (psi P)) (log t)) ∧
    HasSum (fun d : ℕ => mass P t d * ((d:ℝ) - deriv (psi P) (log t))^2)
      (deriv (deriv (psi P)) (log t)) := by
  have h := tilt_moments (G_sum P ht) (G_zero P t)
  rwa [G_first, G_second, add_sub_cancel_left] at h
theorem taylor_distribution (z : ℝ) :
    let p (d : ℕ) := exp z ^ d * (iteratedDeriv d (B P) 0 / d.factorial) / B P (exp z)
    (∀ d, 0 ≤ p d) ∧ HasSum p 1 ∧
    HasSum (fun d : ℕ => p d * d) (deriv (psi P) z) ∧
    HasSum (fun d : ℕ => p d * ((d:ℝ) - deriv (psi P) z)^2) (deriv (deriv (psi P)) z) := by
  intro p
  have e : p = mass P (exp z) := by
    funext d
    rw [mass_coefficient P (exp_pos z), coefficient_taylor]
  rw [e]
  have h := mean_variance P (exp_pos z)
  rw [log_exp] at h
  exact ⟨mass_nonneg P (exp_pos z),mass_sum P (exp_pos z),h.1,h.2.2⟩
def familyB (l : ℕ) (g : List ℕ) (x : ℝ) :=
  (exp x - 1)^l * LogSwitch.coverProduct (exp x - 1) g
theorem family_moments (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    (hn : 0 < 2*l + g.sum) (z : ℝ) :
    let p (d : ℕ) := exp z ^ d *
      (iteratedDeriv d (familyB l g) 0 / d.factorial) / familyB l g (exp z)
    (∀ d, 0 ≤ p d) ∧ HasSum p 1 ∧
    HasSum (fun d : ℕ => p d * d) (deriv (SaddleFamily.field l g) z) ∧
    HasSum (fun d : ℕ => p d * ((d:ℝ) - deriv (SaddleFamily.field l g) z)^2)
      (deriv (deriv (SaddleFamily.field l g)) z) := by
  obtain ⟨R,_,_,hB,hψ⟩ := SaddleFamily.data l g hg hn
  have e : familyB l g = B R := funext fun x => (hB _).symm
  rw [e, ← hψ]
  exact taylor_distribution R z
def joint (t : ℝ) {k : ℕ} (v : Fin k → ℕ) :=
  ∏ i, positivePoisson t (v i)
def total {k : ℕ} (v : Fin k → ℕ) : ℕ := ∑ i, v i
theorem joint_nonneg (ht : 0 < t) {k : ℕ} (v : Fin k → ℕ) : 0 ≤ joint t v :=
  prod_nonneg fun _ _ => positive_nonneg ht _
theorem joint_zero (t : ℝ) {k : ℕ} (v : Fin k → ℕ) (i : Fin k) (hi : v i = 0) :
    joint t v = 0 :=
  prod_eq_zero (mem_univ i) (by simp [positivePoisson,hi])
theorem pair_sum {ι κ : Type} {p : ι → ℝ} {q : κ → ℝ} {a b : ℝ}
    (hp : HasSum p a) (hq : HasSum q b) :
    HasSum (fun x : ι × κ => p x.1 * q x.2) (a*b) :=
  hp.mul hq (summable_mul_of_summable_norm hp.summable.norm hq.summable.norm)
theorem tuple_sum {p : ℕ → ℝ} {a : ℝ} (hp : HasSum p a) (k : ℕ) :
    HasSum (fun v : Fin k → ℕ => ∏ i, p (v i)) (a^k) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have e : HasSum (fun x : ℕ × (Fin k → ℕ) => p x.1 * ∏ i, p (x.2 i)) (a*a^k) :=
      pair_sum (p := p) (q := fun v : Fin k → ℕ => ∏ i, p (v i)) hp ih
    rw [pow_succ']
    apply (Fin.consEquiv (fun _ : Fin (k+1) => ℕ)).hasSum_iff.mp
    refine e.congr_fun ?_
    intro v
    simp only [Function.comp_apply, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
theorem joint_sum (ht : 0 < t) (k : ℕ) :
    HasSum (fun v : Fin k → ℕ => joint t v) 1 := by
  simpa only [joint, one_pow] using tuple_sum (positive_sum ht) k
theorem joint_pgf (t s : ℝ) (k : ℕ) :
    HasSum (fun v : Fin k → ℕ => joint t v * s^(total v))
      (((exp (t*s)-1)/(exp t-1))^k) := by
  refine (tuple_sum (positive_pgf t s) k).congr_fun ?_
  intro v
  rw [joint, total, prod_mul_distrib, prod_pow_eq_pow_sum]
def totalMass (t : ℝ) (k d : ℕ) :=
  ∑' v : ((@total k) ⁻¹' {d}), joint t v.val
theorem totalMass_pgf (t s : ℝ) (k : ℕ) :
    HasSum (fun d => totalMass t k d * s^d) (((exp (t*s)-1)/(exp t-1))^k) := by
  refine ((joint_pgf t s k).tsum_fiberwise total).congr_fun ?_
  intro d
  rw [totalMass, ← tsum_mul_right]
  apply tsum_congr
  intro v
  rw [show total v.val = d from v.property]
theorem convolution_joint (t : ℝ) (k d : ℕ) :
    convolution t k d = ∑' v : ((@total k) ⁻¹' {d}), ∏ i, positivePoisson t (v.val i) := by
  have h := (scalar_series (fun s => convolution_pgf t s k)).eq_formalMultilinearSeries
    (scalar_series (fun s => totalMass_pgf t s k))
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ h) d
theorem mixture_joint (ht : 0 < t) (d : ℕ) :
    t^d * (iteratedDeriv d (B P) 0 / d.factorial) / B P t =
      ∑ i ∈ range (P.r+1), weight P t i *
        ∑' v : ((@total (P.m+i)) ⁻¹' {d}), ∏ j, positivePoisson t (v.val j) := by
  rw [← coefficient_taylor, ← mass_coefficient P ht, mass]
  exact sum_congr rfl fun i _ => congrArg (weight P t i * ·) (convolution_joint t _ d)
def packetVariance (t : ℝ) := packet t * (1+t) - (packet t)^2
def degreeVariance (P : Data) (y : ℝ) :=
  mom P 2 y / mom P 0 y - (mom P 1 y / mom P 0 y)^2
theorem packetVariance_deriv (ht : 0 < t) :
    HasDerivAt packet (packetVariance t / t) t := by
  have hy := pos_y ht
  have e : packetVariance t / t =
      (((1 * exp t + t * exp t) * (exp t - 1) - t * exp t * exp t) /
        (exp t - 1)^2) := by
    unfold packetVariance packet
    field_simp
  rw [e]
  exact ((hasDerivAt_id' t).fun_mul (hasDerivAt_exp t)).fun_div
    ((hasDerivAt_exp t).sub_const 1) hy.ne'
theorem degreeVariance_deriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt (degreeMean P) (degreeVariance P y / y) y := by
  have base := pos_base P hy.le
  have d := ((mom_deriv P 1 hy).fun_div (mom_deriv P 0 hy) base.ne').const_add (P.m:ℝ)
  convert d using 1
  · rfl
  unfold degreeVariance
  field_simp
theorem sum_index (ht : 0 < t) (k : ℕ) :
    ∑ i ∈ range (P.r+1), (i:ℝ)^k * weight P t i =
      mom P k (exp t - 1) / mom P 0 (exp t - 1) := by
  have hy := pos_y ht
  have base := pos_base P hy.le
  rw [mom, sum_div]
  apply sum_congr rfl
  intro i _
  rw [weight, B, Q, pow_add]
  field_simp
theorem degree_variance_sum (ht : 0 < t) :
    ∑ i ∈ range (P.r+1),
      weight P t i * (((P.m+i:ℕ):ℝ)-degreeMean P (exp t-1))^2 =
      degreeVariance P (exp t-1) := by
  let u := mom P 1 (exp t-1) / mom P 0 (exp t-1)
  have e (i : ℕ) :
      weight P t i * (((P.m+i:ℕ):ℝ)-degreeMean P (exp t-1))^2 =
        (i:ℝ)^2 * weight P t i - 2*u*((i:ℝ)^1 * weight P t i) + u^2 * weight P t i := by
    rw [Nat.cast_add, degreeMean]
    unfold u
    ring
  simp_rw [e]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    sum_index P ht 2, sum_index P ht 1, weight_sum P ht]
  unfold degreeVariance u
  ring
theorem total_variance (ht : 0 < t) :
    deriv (deriv (psi P)) (log t) = packetVariance t * degreeMean P (exp t - 1) +
      (packet t)^2 * degreeVariance P (exp t - 1) := by
  have e : deriv (psi P) = mean P ∘ exp := funext fun z => (psi_deriv P z).deriv
  have d := (packetVariance_deriv ht).fun_mul
    ((degreeVariance_deriv P (pos_y ht)).comp t ((hasDerivAt_exp t).sub_const 1))
  have h : HasDerivAt exp t (log t) := by simpa [Real.exp_log ht] using hasDerivAt_exp (log t)
  have k := d.comp_of_eq (log t) h (exp_log ht).symm
  rw [e]
  refine k.deriv.trans ?_
  simp only [Function.comp_apply]
  have hy := pos_y ht
  unfold packet
  field_simp
theorem conditional_moments (ht : 0 < t) {k : ℕ} (hk : 0 < k) :
    HasSum (fun d : ℕ => convolution t k d * d) (k * packet t) ∧
    HasSum (fun d : ℕ => convolution t k d * ((d:ℝ) - k * packet t)^2)
      (k * packetVariance t) := by
  let R : Data := ⟨k, 0, fun _ => 1, hk, one_pos, fun _ _ => zero_le_one⟩
  have w : weight R t 0 = 1 := by
    have e := weight_sum R ht
    rw [show R.r = 0 from rfl, sum_range_one] at e
    exact e
  have f : mass R t = convolution t k := by
    funext d
    rw [mass, show R.r = 0 from rfl, sum_range_one, w, one_mul]
    rfl
  have h := mean_variance R ht
  rw [f, total_variance R ht, (psi_deriv R _).deriv, exp_log ht] at h
  simpa [mean, degreeMean, degreeVariance, mom, R, mul_comm] using And.intro h.1 h.2.2
theorem positive_moments (ht : 0 < t) :
    HasSum (fun d : ℕ => positivePoisson t d * d) (packet t) ∧
    HasSum (fun d : ℕ => positivePoisson t d * ((d:ℝ) - packet t)^2)
      (packetVariance t) := by
  have h (s : ℝ) : HasSum (fun d => convolution t 1 d * s^d)
      ((exp (t*s)-1)/(exp t-1)) := by
    simpa only [pow_one] using convolution_pgf t s 1
  have e := (scalar_series h).eq_formalMultilinearSeries (scalar_series (positive_pgf t))
  have f : convolution t 1 = positivePoisson t :=
    FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ e
  simpa [f] using conditional_moments ht (k := 1) one_pos
theorem packetVariance_pos (ht : 0 < t) : 0 < packetVariance t := by
  obtain ⟨d, hd, hp⟩ := packet_deriv ht
  rw [hd.unique (packetVariance_deriv ht)] at hp
  simpa only [div_mul_cancel₀ _ ht.ne'] using mul_pos hp ht
theorem variance_lower (ht : 0 < t) :
    (P.m : ℝ) * packetVariance t ≤ deriv (deriv (psi P)) (log t) := by
  have hv : 0 ≤ degreeVariance P (exp t - 1) := by
    rw [← degree_variance_sum P ht]
    exact sum_nonneg fun i hi => mul_nonneg (weight_nonneg P ht i hi) (sq_nonneg _)
  rw [total_variance P ht, mul_comm (packetVariance t)]
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_right (degree_bounds P (pos_y ht).le).1 (packetVariance_pos ht).le)
    (mul_nonneg (sq_nonneg _) hv)
theorem family_bounds (l : ℕ) (g : List ℕ) (hg : SaddleFamily.even g)
    {n : ℕ} (hn : 0 < n) (hn' : 2*l + g.sum = n) (ht : 0 < t) :
    (n:ℝ)/2 * (t / (1-exp (-t))) ≤ deriv (SaddleFamily.field l g) (log t) ∧
    deriv (SaddleFamily.field l g) (log t) ≤ ((n:ℝ)-l) * (t / (1-exp (-t))) ∧
    (n:ℝ)/2 * packetVariance t ≤ deriv (deriv (SaddleFamily.field l g)) (log t) := by
  have hp : packet t = t / (1-exp (-t)) := by
    have h : 1 - exp (-t) = (exp t - 1) / exp t := by
      rw [exp_neg, sub_div, div_self (exp_pos t).ne', one_div]
    rw [packet, h, div_div_eq_mul_div]
  have h := (SaddleFamily.real_axis l g hg hn hn').2.2.2 (log t)
  rw [exp_log ht, hp] at h
  refine ⟨h.1,h.2,?_⟩
  obtain ⟨R,m,_,_,hψ⟩ := SaddleFamily.data l g hg (by omega)
  have he := (SaddleFamily.factors_shape g hg).1
  have e : (R.m:ℝ) = (n:ℝ)/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast (show R.m*2=n by omega)
  rw [← e, ← hψ]
  exact variance_lower R ht
end
end Coupon.MixtureMoments
namespace Coupon.SeriesCoefficient
open ExactInterpolation
noncomputable section
variable {P Q : ℂ → ℂ} {W p q : ℕ → ℝ} {f : ℝ → ℝ} {n : ℕ}
theorem restrict_iterated (hP : Differentiable ℂ P) (hf : ∀ x : ℝ, P x = (f x:ℂ))
    (d : ℕ) (x : ℝ) :
    iteratedDeriv d P (x:ℂ) = ((iteratedDeriv d f x:ℝ):ℂ) := by
  induction d generalizing P f with
  | zero => simpa only [iteratedDeriv_zero] using hf x
  | succ d ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    apply ih hP.deriv
    intro y
    have hr : HasDerivAt f (deriv P y).re y := by
      simpa only [hf, Complex.ofReal_re] using (hP y).hasDerivAt.real_of_complex (z := y)
    have hc : HasDerivAt (fun t : ℝ => (f t:ℂ)) (deriv P y) y := by
      simpa only [hf] using (hP y).hasDerivAt.comp_ofReal (z := y)
    rw [hr.deriv]
    exact hc.unique hr.ofReal_comp
theorem taylor {a : ℕ → ℝ} (hs : ∀ x : ℝ, HasSum (fun d => a d * x^d) (f x)) (d : ℕ) :
    iteratedDeriv d f 0 / d.factorial = a d := by
  have h : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) 0 := by
    refine ⟨1, ?_, one_pos, ?_⟩
    · have h₁ := (hs 1).summable.norm
      have e := (FormalMultilinearSeries.ofScalars ℝ a).le_radius_of_summable (r := 1)
        (by simpa [FormalMultilinearSeries.ofScalars_norm] using h₁)
      simpa using e
    · intro x _
      simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using hs x
  have an : AnalyticAt ℝ f 0 := ⟨_, h⟩
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
    (an.hasFPowerSeriesAt.eq_formalMultilinearSeries h)) d
theorem coeff_of_extension (hP : Differentiable ℂ P)
    (hs : ∀ t : ℝ, HasSum (fun d : ℕ => W d * t^d / d.factorial) (f t))
    (hf : ∀ t : ℝ, P t = (f t:ℂ)) (d : ℕ) :
    coeff P d = ((W d / d.factorial : ℝ) : ℂ) := by
  have ht : iteratedDeriv d f 0 / d.factorial = W d / d.factorial := by
    apply taylor (a := fun j => W j / j.factorial)
    intro t
    refine (hs t).congr_fun ?_
    intro j
    ring
  have h := restrict_iterated hP hf d 0
  rw [Complex.ofReal_zero] at h
  rw [coeff, h, ← ht, Complex.ofReal_div, Complex.ofReal_natCast]
theorem coeff_of_series (hP : Differentiable ℂ P)
    (hs : ∀ t : ℝ, HasSum (fun d : ℕ => W d * t^d / d.factorial) (P t).re)
    (hi : ∀ t : ℝ, (P t).im = 0) (d : ℕ) :
    coeff P d = ((W d / d.factorial : ℝ) : ℂ) :=
  coeff_of_extension hP hs (fun t => Complex.ext rfl (hi t)) d
structure Represents (P : ℂ → ℂ) (n : ℕ) (p : ℕ → ℝ) : Prop where
  entire : Differentiable ℂ P
  series : ∀ t : ℝ, HasSum (fun d : ℕ => (n:ℝ)^d * p d * t^d / d.factorial) (P t).re
  real : ∀ t : ℝ, (P t).im = 0
theorem of_real (hP : Differentiable ℂ P)
    (hs : ∀ t : ℝ, HasSum (fun d : ℕ => (n:ℝ)^d * p d * t^d / d.factorial) (f t))
    (hf : ∀ t : ℝ, P t = (f t:ℂ)) :
    Represents P n p := by
  refine ⟨hP, fun t => ?_, fun t => ?_⟩
  · rw [hf, Complex.ofReal_re]
    exact hs t
  · rw [hf, Complex.ofReal_im]
theorem prob_coeff (hp : Represents P n p) (d : ℕ) :
    coeff P d = (((n:ℝ)^d * p d / d.factorial : ℝ) : ℂ) :=
  coeff_of_series (W := fun j => (n:ℝ)^j * p j) hp.entire hp.series hp.real d
def scale (n d : ℕ) : ℝ := (n:ℝ)^d / d.factorial
theorem scale_pos (hn : 0 < n) (d : ℕ) : 0 < scale n d :=
  div_pos (pow_pos (by exact_mod_cast hn) d) (by exact_mod_cast Nat.factorial_pos d)
theorem coeff_re (hp : Represents P n p) (d : ℕ) :
    (coeff P d).re = scale n d * p d := by
  rw [prob_coeff hp, Complex.ofReal_re, scale]
  ring
theorem coeff_real (hp : Represents P n p) (d : ℕ) :
    coeff P d = ((coeff P d).re:ℂ) := by
  rw [prob_coeff hp, Complex.ofReal_re]
theorem recover (hn : 0 < n) (hp : Represents P n p) (d : ℕ) :
    (coeff P d).re / scale n d = p d := by
  rw [coeff_re hp, mul_div_cancel_left₀ _ (scale_pos hn d).ne']
theorem positive_iff (hn : 0 < n) (hp : Represents P n p) (d : ℕ) :
    0 < (coeff P d).re ↔ 0 < p d := by
  rw [coeff_re hp, mul_pos_iff_of_pos_left (scale_pos hn d)]
theorem rank_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) :
    (coeff P d).re < (coeff Q d).re ↔ p d < q d := by
  rw [coeff_re hp, coeff_re hq, mul_lt_mul_iff_right₀ (scale_pos hn d)]
theorem tie_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) :
    coeff P d = coeff Q d ↔ p d = q d := by
  rw [coeff_real hp, coeff_real hq, Complex.ofReal_inj, coeff_re hp, coeff_re hq,
    mul_right_inj' (scale_pos hn d).ne']
theorem ratio_real (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) :
    (coeff P d).re / (coeff Q d).re = p d / q d := by
  rw [coeff_re hp, coeff_re hq, mul_div_mul_left _ _ (scale_pos hn d).ne']
theorem ratio (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q) (d : ℕ) :
    coeff P d / coeff Q d = ((p d / q d:ℝ):ℂ) := by
  rw [coeff_real hp, coeff_real hq, ← Complex.ofReal_div, ratio_real hn hp hq]
theorem exp_ratio (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (ha : 0 < p d) (hb : 0 < q d) :
    Real.exp (Real.log (coeff P d).re - Real.log (coeff Q d).re) = p d / q d := by
  rw [Real.exp_sub, Real.exp_log ((positive_iff hn hp d).mpr ha),
    Real.exp_log ((positive_iff hn hq d).mpr hb), ratio_real hn hp hq]
theorem axis (hp : Represents P n p) (t : ℝ) : P t = ((P t).re:ℂ) :=
  Complex.ext rfl (hp.real t)
theorem integral_value (hn : 0 < n) (hp : Represents P n p) (d : ℕ)
    {B : ℂ → ℂ} {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (eb : B t = b) :
    IB B P n ((d:ℝ)/n) t = (((t^d * scale n d / b) * p d : ℝ):ℂ) := by
  have hd : (n:ℝ) * ((d:ℝ) / n) = d :=
    mul_div_cancel₀ _ (by exact_mod_cast hn.ne')
  have hB : B t ≠ 0 := by rw [eb]; exact Complex.ofReal_ne_zero.mpr hb.ne'
  rw [extract B P hp.entire n d hd ht hB, coeff_real hp, coeff_re hp, eb,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  congr 1
  ring
theorem integral_rank_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) {B : ℂ → ℂ} {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (eb : B t = b) :
    (IB B P n ((d:ℝ)/n) t).re < (IB B Q n ((d:ℝ)/n) t).re ↔ p d < q d := by
  have h := div_pos (mul_pos (pow_pos ht d) (scale_pos hn d)) hb
  rw [integral_value hn hp d ht hb eb, integral_value hn hq d ht hb eb,
    Complex.ofReal_re, Complex.ofReal_re, mul_lt_mul_iff_right₀ h]
theorem integral_ratio (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) {B : ℂ → ℂ} {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (eb : B t = b) :
    IB B P n ((d:ℝ)/n) t / IB B Q n ((d:ℝ)/n) t = ((p d / q d : ℝ):ℂ) := by
  have h := div_pos (mul_pos (pow_pos ht d) (scale_pos hn d)) hb
  rw [integral_value hn hp d ht hb eb, integral_value hn hq d ht hb eb,
    ← Complex.ofReal_div, mul_div_mul_left _ _ h.ne']
theorem self_positive_iff (hn : 0 < n) (hp : Represents P n p) (d : ℕ)
    {t : ℝ} (ht : 0 < t) (hb : 0 < (P t).re) :
    0 < (IB P P n ((d:ℝ)/n) t).re ↔ 0 < p d := by
  have h := div_pos (mul_pos (pow_pos ht d) (scale_pos hn d)) hb
  rw [integral_value hn hp d ht hb (axis hp t), Complex.ofReal_re, mul_pos_iff_of_pos_left h]
theorem log_probability (hn : 0 < n) (hp : Represents P n p) (d : ℕ) (z : ℝ)
    (hP : 0 < (P (Real.exp z)).re) (ha : 0 < p d) :
    LB P n ((d:ℝ)/n) z = Real.log (scale n d) + Real.log (p d) := by
  have hd : (n:ℝ) * ((d:ℝ) / n) = d :=
    mul_div_cancel₀ _ (by exact_mod_cast hn.ne')
  rw [log_identity P hp.entire n d hd hP ((positive_iff hn hp d).mpr ha)
    (axis hp (Real.exp z)) (coeff_real hp d), coeff_re hp,
    Real.log_mul (scale_pos hn d).ne' ha.ne']
theorem log_gap (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re)
    (ha : 0 < p d) (hb : 0 < q d) :
    LB P n ((d:ℝ)/n) x - LB Q n ((d:ℝ)/n) y = Real.log (p d) - Real.log (q d) := by
  rw [log_probability hn hp d x hP ha, log_probability hn hq d y hQ hb]
  ring
theorem log_rank_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re)
    (ha : 0 < p d) (hb : 0 < q d) :
    LB P n ((d:ℝ)/n) x < LB Q n ((d:ℝ)/n) y ↔ p d < q d := by
  rw [log_probability hn hp d x hP ha, log_probability hn hq d y hQ hb,
    add_lt_add_iff_left, Real.log_lt_log_iff ha hb]
theorem log_exp_ratio (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re)
    (ha : 0 < p d) (hb : 0 < q d) :
    Real.exp (LB P n ((d:ℝ)/n) x - LB Q n ((d:ℝ)/n) y) = p d / q d := by
  rw [log_gap hn hp hq d x y hP hQ ha hb, Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
theorem exp_threshold_iff (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re)
    (ha : 0 < p d) (hb : 0 < q d) (r : ℝ) :
    r < LB P n ((d:ℝ)/n) x - LB Q n ((d:ℝ)/n) y ↔ Real.exp r * q d < p d := by
  rw [← Real.exp_lt_exp, log_exp_ratio hn hp hq d x y hP hQ ha hb, lt_div_iff₀ hb]
theorem comparison_from_integrals (hn : 0 < n) (hp : Represents P n p) (hq : Represents Q n q)
    (d : ℕ) (x y : ℝ) (hP : 0 < (P (Real.exp x)).re) (hQ : 0 < (Q (Real.exp y)).re)
    (hI : 0 < (IB P P n ((d:ℝ)/n) (Real.exp x)).re)
    (hJ : 0 < (IB Q Q n ((d:ℝ)/n) (Real.exp y)).re) :
    let α := (d:ℝ)/n
    0 < p d ∧ 0 < q d ∧
    (LB P n α x < LB Q n α y ↔ p d < q d) ∧
    Real.exp (LB P n α x - LB Q n α y) = p d / q d ∧
    ∀ r : ℝ, r < LB P n α x - LB Q n α y ↔ Real.exp r * q d < p d := by
  have ha := (self_positive_iff hn hp d (Real.exp_pos x) hP).mp hI
  have hb := (self_positive_iff hn hq d (Real.exp_pos y) hQ).mp hJ
  exact ⟨ha, hb, log_rank_iff hn hp hq d x y hP hQ ha hb,
    log_exp_ratio hn hp hq d x y hP hQ ha hb, exp_threshold_iff hn hp hq d x y hP hQ ha hb⟩
end
end Coupon.SeriesCoefficient
