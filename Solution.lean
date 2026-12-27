module
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.BigOperators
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
namespace Coupon.PoissonTransfer
open Real Filter MixtureMoments
noncomputable section
variable {μ r a : ℝ} {p : ℕ → ℝ} {d : ℕ}
theorem shift (μ : ℝ) (n : ℕ) :
    ((n:ℝ)+1) * poisson μ (n+1) = μ*poisson μ n := by
  rw [poisson,poisson,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  field_simp
theorem first (μ : ℝ) :
    HasSum (fun k : ℕ => (k:ℝ)*poisson μ k) μ := by
  have h : HasSum (fun k : ℕ => ((k+1:ℕ):ℝ)*poisson μ (k+1)) μ := by
    have e := (poisson_sum μ).mul_left μ
    rw [mul_one] at e
    apply e.congr
    intro s
    apply Finset.sum_congr rfl
    intro k _
    dsimp only
    rw [Nat.cast_add,Nat.cast_one,shift]
  simpa using (hasSum_nat_add_iff (f := fun k : ℕ => (k:ℝ)*poisson μ k) 1).mp h
theorem pair (μ : ℝ) :
    HasSum (fun k : ℕ => ((k:ℝ)-1)*k*poisson μ k) (μ^2) := by
  have h : HasSum (fun k : ℕ => (((k+1:ℕ):ℝ)-1)*((k+1:ℕ):ℝ)*poisson μ (k+1)) (μ^2) := by
    have e := (first μ).mul_left μ
    rw [← pow_two] at e
    apply e.congr
    intro s
    apply Finset.sum_congr rfl
    intro k _
    dsimp only
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,mul_assoc,shift]
    ring
  simpa using (hasSum_nat_add_iff (f := fun k : ℕ => ((k:ℝ)-1)*k*poisson μ k) 1).mp h
theorem variance (μ : ℝ) :
    HasSum (fun k : ℕ => ((k:ℝ)-μ)^2*poisson μ k) μ := by
  have e := ((pair μ).add ((first μ).mul_left (1-2*μ))).add ((poisson_sum μ).mul_left (μ^2))
  rw [show μ^2+(1-2*μ)*μ+μ^2*1 = μ by ring] at e
  apply e.congr
  intro s
  apply Finset.sum_congr rfl
  intro k _
  ring
theorem lower (hμ : 0 < μ) (hp : Monotone p) (pb : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
    (hs : HasSum (fun k => p k * poisson μ k) a) (hr : 0 < r) (hd : μ+r ≤ d) :
    a - μ / r^2 ≤ p d := by
  have e := (poisson_sum μ).mul_left (p d)
  rw [mul_one] at e
  rw [sub_le_iff_le_add]
  apply hasSum_le _ hs (e.add ((variance μ).div_const (r^2)))
  intro k
  rw [mul_div_right_comm,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (poisson_nonneg hμ k)
  by_cases h : k ≤ d
  · exact (hp h).trans (le_add_of_nonneg_right (by positivity))
  have hk : (d:ℝ) ≤ k := by exact_mod_cast (show d ≤ k by omega)
  have t : 1 ≤ ((k:ℝ)-μ)^2 / r^2 := by
    rw [one_le_div (by positivity)]
    exact pow_le_pow_left₀ hr.le (by linarith) _
  linarith [(pb k).2,(pb d).1]
theorem upper (hμ : 0 < μ) (hp : Monotone p) (pb : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
    (hs : HasSum (fun k => p k * poisson μ k) a) (hr : 0 < r) (hd : d+r ≤ μ) :
    p d ≤ a + μ / r^2 := by
  have e := (poisson_sum μ).mul_left (p d)
  rw [mul_one] at e
  apply hasSum_le _ e (hs.add ((variance μ).div_const (r^2)))
  intro k
  rw [mul_div_right_comm,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (poisson_nonneg hμ k)
  by_cases h : d ≤ k
  · exact (hp h).trans (le_add_of_nonneg_right (by positivity))
  have hk : (k:ℝ) ≤ d := by exact_mod_cast (show k ≤ d by omega)
  have t : 1 ≤ ((k:ℝ)-μ)^2 / r^2 := by
    rw [one_le_div (by positivity),sub_sq_comm]
    exact pow_le_pow_left₀ hr.le (by linarith) _
  linarith [(pb d).2,(pb k).1]
end
end Coupon.PoissonTransfer
namespace Coupon.PoissonCut
open Real Filter Finset MixtureMoments
open PoissonTransfer (shift first variance)
noncomputable section
theorem segment (s : Finset ℕ) (p : ℕ → ℝ) :
    HasSum (fun k => if k ∈ s then p k else 0) (∑ k ∈ s, p k) := by
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
    (s := s) (f := fun k => if k ∈ s then p k else 0) (fun k hk => by simp [hk])
  simpa only [Finset.sum_ite_mem,Finset.inter_self] using h
theorem mode {d : ℕ} (hd : 0 < d) (k : ℕ) :
    poisson d k ≤ poisson d d := by
  have p : (0:ℝ) < d := by exact_mod_cast hd
  have up (l : ℕ) (hl : l ≤ d) : ∀ j ≤ l, poisson d j ≤ poisson d l := by
    induction l with
    | zero => intro j hj; rw [show j = 0 by omega]
    | succ l ih =>
      intro j hj
      by_cases e : j = l+1
      · rw [e]
      apply (ih (by omega) j (by omega)).trans
      have x : (l:ℝ)+1 ≤ d := by exact_mod_cast hl
      apply (mul_le_mul_iff_right₀ (show (0:ℝ)<l+1 by positivity)).mp
      rw [shift]
      exact mul_le_mul_of_nonneg_right x (poisson_nonneg p _)
  rcases le_total k d with h|h
  · exact up d le_rfl _ h
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih =>
    apply le_trans _ ih
    apply (mul_le_mul_iff_right₀ (show (0:ℝ) < k+1 by positivity)).mp
    rw [shift]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ_of_le h) (poisson_nonneg p _)
def window (d : ℕ) :=
  (range (3*d+1)).filter (fun k : ℕ => |(k:ℝ)-d| ≤ 2*√(d:ℝ))
theorem window_mem {d k : ℕ} (hd : 0 < d) :
    k ∈ window d ↔ |(k:ℝ)-d| ≤ 2*√(d:ℝ) := by
  rw [window,mem_filter,mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have u : √(d:ℝ) ≤ d := by
    have m : (1:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ d by positivity)]
  have q : (k:ℝ) ≤ 3*d := by linarith [(abs_le.mp h).2]
  exact Nat.lt_succ_of_le (by exact_mod_cast q)
theorem concentration {d : ℕ} (hd : 0 < d) :
    (3:ℝ)/4 ≤ ∑ k ∈ window d, poisson d k := by
  have p : (0:ℝ) < d := by exact_mod_cast hd
  have a : 1 ≤ (∑ k ∈ window d, poisson d k) + d/(4*(d:ℝ)) := by
    apply hasSum_le _ (poisson_sum (d:ℝ)) ((segment _ _).add ((variance d).div_const (4*d)))
    intro k
    have pk := poisson_nonneg p k
    by_cases h : k ∈ window d
    · rw [ite_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
    rw [ite_eq_right h,zero_add,le_div_iff₀ (by positivity),mul_comm (poisson d k)]
    apply mul_le_mul_of_nonneg_right _ pk
    have hm := lt_of_not_ge (mt (window_mem hd).mpr h)
    have y := pow_le_pow_left₀ (by positivity) hm.le 2
    rw [sq_abs,mul_pow,Real.sq_sqrt p.le] at y
    linarith
  rw [show (d:ℝ)/(4*d)=1/4 by field_simp] at a
  linarith
theorem truncation {t : ℝ} {L : ℕ} (ht : 0 < t) (hL : 0 < L) :
    1 ≤ (∑ k ∈ Icc 1 L, poisson t k) + exp (-t) + t/L := by
  apply hasSum_le _ (poisson_sum t)
    (((segment (Icc 1 L) (poisson t)).add (hasSum_ite_eq 0 (exp (-t)))).add
      ((first t).div_const (L:ℝ)))
  intro k
  have pk := poisson_nonneg ht k
  by_cases e : k = 0
  · subst k
    simp [poisson]
  rw [ite_eq_right e,add_zero]
  by_cases h : k ∈ Icc 1 L
  · rw [ite_eq_left h];exact le_add_of_nonneg_right (by positivity)
  rw [ite_eq_right h,zero_add,le_div_iff₀ (by positivity),mul_comm (poisson t k)]
  rw [mem_Icc] at h
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show L ≤ k by omega)) pk
theorem half_exp {t : ℝ} {L : ℕ} (ht : 0 < t) (hL : 0 < L)
    (h₀ : 10 ≤ exp t) (h₁ : 5*t ≤ 2*L) :
    exp t / 2 ≤ ∑ k ∈ Icc 1 L, t^k/k.factorial := by
  have a := truncation ht hL
  have p := exp_pos t
  have b : exp (-t) ≤ 1/10 := by
    rw [exp_neg,inv_eq_one_div,div_le_div_iff₀ p (by norm_num)]
    linarith
  have c : t/L ≤ 2/5 := by rw [div_le_iff₀ (by positivity)];linarith
  have e : 1/2 ≤ ∑ k ∈ Icc 1 L, poisson t k := by linarith
  simp only [poisson] at e
  rw [← Finset.mul_sum,exp_neg,← div_eq_inv_mul] at e
  linarith [(le_div_iff₀ p).mp e]
end
end Coupon.PoissonCut
namespace Coupon.TailWindow
open Real Filter Finset
open scoped Topology
noncomputable section
def start (n : ℕ) (B : ℝ) := ⌈n*(log n+B)/2⌉₊
def cut (n : ℕ) := ⌈5*log n⌉₊
def rate (n N : ℕ) (B : ℝ) := ((start n B - 2*cut n - N : ℕ):ℝ)/N
theorem numeric (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < cut n ∧ 0 < n ∧
    ∀ N : ℕ, n ≤ 2*N → N ≤ n →
      0 < rate n N B ∧ 10 ≤ exp (rate n N B) ∧
      5*rate n N B ≤ 2*cut n ∧ (log n+B)/2-3/2 ≤ rate n N B := by
  have v : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have L : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 16,L.eventually (eventually_gt_atTop (24+|B|)),
    v.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/40))] with n hn l t
  change 24+|B| < log n at l
  change log n/(n:ℝ) < 1/40 at t
  have np : (16:ℝ) < n := by exact_mod_cast hn
  have p : (0:ℝ) < n := by linarith
  have low : 24 < log n + B := by linarith [neg_le_abs B]
  have high : log n + B < 2*log n := by linarith [le_abs_self B]
  have cl : 5*log n ≤ (cut n:ℝ) := Nat.le_ceil _
  have ch : (cut n:ℝ) < 5*log n+1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ 5*log n)
  have sl : (n:ℝ)*(log n+B)/2 ≤ start n B := Nat.le_ceil _
  have sh : (start n B:ℝ) < n*(log n+B)/2+1 :=
    Nat.ceil_lt_add_one (by
      have h : 0 < log n+B := by linarith
      positivity)
  have hcut : 0 < (cut n:ℝ) := by linarith
  refine ⟨by exact_mod_cast hcut,by omega,?_⟩
  intro N h h'
  have pp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have x : (n:ℝ) ≤ 2*N := by exact_mod_cast h
  have y : (N:ℝ) ≤ n := by exact_mod_cast h'
  have rem : 2*(cut n:ℝ) ≤ (n:ℝ)/2 := by linarith [(div_lt_iff₀ p).mp t]
  have scale : 2*cut n + N ≤ start n B := by
    have q : 2*(cut n:ℝ) + N ≤ start n B := by
      nlinarith [mul_lt_mul_of_pos_left low p]
    exact_mod_cast q
  have eq : rate n N B = ((start n B:ℝ)-2*cut n-N)/N := by
    unfold rate
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
  have lb : (log n+B)/2-3/2 ≤ rate n N B := by
    rw [eq,le_div_iff₀ pp]
    linarith [mul_le_mul_of_nonneg_left y (show 0 ≤ (log n+B)/2-1/2 by linarith)]
  have ub : rate n N B ≤ log n+B := by
    rw [eq,div_le_iff₀ pp]
    have pn : 1 ≤ (N:ℝ) := by linarith
    linarith [mul_le_mul_of_nonneg_right x (show 0 ≤ log n+B by linarith)]
  exact ⟨by linarith,by linarith [Real.add_one_le_exp (rate n N B)],by linarith,lb⟩
theorem tail (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ 2*N → N ≤ n →
      let v := rate n N B
      let S := ∑ k ∈ Icc 1 (cut n), v^k/k.factorial
      exp v/2 ≤ S ∧ n ≤ 4*exp (3-B)*S^2 := by
  filter_upwards [numeric B] with n hn
  intro N l u
  obtain ⟨p,h,h',q⟩ := hn.2.2 N l u
  let v := rate n N B
  let S := ∑ k ∈ Icc 1 (cut n), v^k/k.factorial
  have a : exp v/2 ≤ S := PoissonCut.half_exp p hn.1 h h'
  refine ⟨a,?_⟩
  have x : (n:ℝ) ≤ exp (3-B)*(exp v)^2 := by
    rw [sq,← exp_add,← exp_add,← Real.log_le_iff_le_exp (by exact_mod_cast hn.2.1)]
    unfold v
    linarith
  have b := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ exp v/2 by positivity) a 2) (exp_pos (3-B)).le
  change (n:ℝ) ≤ 4*exp (3-B)*S^2
  linarith
end
end Coupon.TailWindow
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
namespace Coupon.CycleCount
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)
theorem mem_words (n : Nat) (w : List Bool) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]
theorem words_nodup (n : Nat) : (words n).Nodup := by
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
def valid (l r : Bool) : List Bool → Bool
  | [] => !(l && r)
  | b :: w => !(l && b) && valid b r w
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
def count (l r : Bool) (n k : Nat) : Nat :=
  (words n).countP fun w => valid l r w && (w.count true == k)
def coeff (n k : Nat) : Nat :=
  (words n).countP fun w => cyclic w && (w.count true == k)
def matchings (n k : Nat) : List (List Bool) :=
  (words n).filter fun w => cyclic w && (w.count true == k)
theorem mem_matchings (n k : Nat) (w : List Bool) :
    w ∈ matchings n k ↔ w.length = n ∧ w.count true = k ∧
      ∀ i, i < n → ¬ (w[i]? = some true ∧ w[(i+1) % n]? = some true) := by
  simp only [matchings, List.mem_filter, mem_words, Bool.and_eq_true, beq_iff_eq, cyclic_iff]
  constructor
  · rintro ⟨rfl, h, e⟩
    exact ⟨rfl, e, h⟩
  · rintro ⟨rfl, e, h⟩
    exact ⟨rfl, h, e⟩
theorem matchings_nodup (n k : Nat) : (matchings n k).Nodup :=
  (words_nodup n).filter _
theorem coeff_card (n k : Nat) : coeff n k = (matchings n k).length :=
  List.countP_eq_length_filter
theorem count_forced (r : Bool) (n k : Nat) :
    count true r (n+1) k = count false r n k := by
  simp [count, words, List.countP_map, Function.comp_def, valid]
theorem count_step (r : Bool) (n k : Nat) :
    count false r (n+1) (k+1) = count false r n (k+1) + count true r n k := by
  simp [count, words, List.countP_map, Function.comp_def, valid]
theorem count_zero_step (r : Bool) (n : Nat) :
    count false r (n+1) 0 = count false r n 0 := by
  simp [count, words, List.countP_map, Function.comp_def, valid]
theorem coeff_step (n k : Nat) :
    coeff (n+1) (k+1) = count false false n (k+1) + count true true n k := by
  simp [coeff, count, words, List.countP_map, Function.comp_def, cyclic]
theorem coeff_zero_step (n : Nat) : coeff (n+1) 0 = count false false n 0 := by
  simp [coeff, count, words, List.countP_map, Function.comp_def, cyclic]
theorem count_right_forced (l : Bool) (n k : Nat) :
    count l true (n+1) k = count l false n k := by
  induction n generalizing l k with
  | zero => cases l <;> cases k <;> simp [count, words, valid]
  | succ n ih =>
    cases l with
    | true => rw [count_forced, count_forced, ih]
    | false =>
      cases k with
      | zero => rw [count_zero_step true, count_zero_step false, ih]
      | succ k => rw [count_step true, count_step false, ih, ih]
def path (n k : Nat) := count false false n k
theorem path_zero (n : Nat) : path n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (count_zero_step false n).trans ih
theorem path_rec (n k : Nat) :
    path (n+2) (k+1) = path (n+1) (k+1) + path n k := by
  unfold path
  rw [count_step, count_forced]
theorem coeff_zero (n : Nat) : coeff n 0 = 1 := by
  cases n with
  | zero => rfl
  | succ n => exact (coeff_zero_step n).trans (path_zero n)
theorem coeff_paths (n k : Nat) :
    coeff (n+3) (k+1) = path (n+2) (k+1) + path n k := by
  rw [coeff_step, count_forced, count_right_forced]
  rfl
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n (k+1) + binom n k
theorem binom_step (n k : Nat) : binom (n+1) (k+1) = binom n (k+1) + binom n k := by
  rfl
theorem binom_large (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> first | omega | rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [binom, ih _ (by omega), ih _ (by omega)]
theorem binom_mul (n k : Nat) :
    (k+1) * binom (n+1) (k+1) = (n+1) * binom n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih =>
    cases k with
    | zero =>
      have hi := ih 0
      rw [binom_step (n+1) 0]
      simp only [show ∀ i, binom i 0 = 1 by intro i; rw [binom], Nat.mul_one] at hi ⊢
      omega
    | succ k =>
      have h₁ := ih (k+1)
      have h₂ := ih k
      rw [binom_step (n+1) (k+1)]
      rw [Nat.mul_add, h₁, Nat.succ_mul (k+1), h₂, Nat.succ_mul (n+1)]
      rw [← Nat.add_assoc, ← Nat.mul_add, ← binom_step]
theorem path_closed (n k : Nat) : path n k = binom (n+1-k) k := by
  match n, k with
  | _, 0 => exact path_zero _
  | 0, k+1 =>
    rw [show 0 + 1 - (k + 1) = 0 by omega]
    simp [path, count, words, binom]
  | 1, 1 => rfl
  | 1, k+2 =>
    rw [show 1 + 1 - (k + 2) = 0 by omega]
    simp [path, count, words, binom]
  | n+2, k+1 =>
    rw [path_rec, path_closed (n+1), path_closed n]
    by_cases h : k ≤ n+1
    · rw [show n+2+1-(k+1) = n+1-k+1 by omega,
          show n+1+1-(k+1) = n+1-k by omega, binom_step (n+1-k)]
    · rw [binom_large _ (k+1) (by omega), binom_large _ k (by omega),
          binom_large _ (k+1) (by omega)]
theorem coeff_binom (n k : Nat) :
    coeff (n+3) (k+1) = binom (n+3-(k+1)) (k+1) + binom (n+1-k) k := by
  rw [coeff_paths, path_closed, path_closed]
theorem coeff_mul (n k : Nat) (hn : 3 ≤ n) (hk : k < n) :
    (n-k) * coeff n k = n * binom (n-k) k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
  cases k with
  | zero => rw [coeff_zero, Nat.sub_zero, binom]
  | succ k =>
    have h := binom_mul (m+1-k) k
    rw [coeff_binom, show m+3-(k+1) = m+1-k+1 by omega, Nat.mul_add, ← h,
        ← Nat.add_mul, show m+1-k+1+(k+1) = m+3 by omega]
theorem coeff_closed (n k : Nat) (hn : 3 ≤ n) (hk : k < n) :
    coeff n k = n * binom (n-k) k / (n-k) := by
  rw [← coeff_mul n k hn hk, Nat.mul_div_cancel_left _ (by omega)]
theorem coeff_large (n k : Nat) (hn : 3 ≤ n) (hk : n < 2*k) : coeff n k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
  cases k with
  | zero => omega
  | succ k =>
    rw [coeff_binom, binom_large _ (k+1) (by omega), binom_large _ k (by omega)]
theorem path_empty (k : Nat) : path 0 (k+1) = 0 := by
  simp [path, count, words]
theorem coeff_one (k : Nat) : coeff 1 (k+1) = 0 := by
  simp [coeff, words, cyclic, valid]
theorem coeff_two (k : Nat) : coeff 2 (k+1) = 2 * path 0 k := by
  rw [coeff_step, count_forced, count_step]
  change path 0 (k+1) + _ + _ = _
  rw [path_empty, Nat.zero_add, Nat.two_mul]
  simp [path, count, words, valid]
theorem coeff_rec (n k : Nat) :
    coeff (n+3) (k+1) = coeff (n+2) (k+1) + coeff (n+1) k := by
  rw [coeff_paths, path_rec]
  match n, k with
  | 0, k =>
    rw [coeff_two]
    cases k with
    | zero => rfl
    | succ k =>
      rw [coeff_one, path_empty]
      have h : path 1 (k+2) = 0 := by simp [path, count, words, valid]
      rw [h]
  | n+1, 0 => rw [coeff_paths, coeff_zero, path_zero, path_zero]
  | 1, k+1 =>
    rw [coeff_paths, coeff_two, path_empty]
    have h : path 1 (k+1) = path 0 k := by
      unfold path
      rw [count_step]
      change path 0 (k+1) + _ = _
      rw [path_empty, Nat.zero_add]
      simp [count, words, valid]
    rw [h]
    simp only [Nat.reduceAdd]
    omega
  | n+2, k+1 =>
    rw [coeff_paths, coeff_paths, path_rec n k]
    rw [show n+2+1 = n+1+2 by omega]
    omega
def entry (p : List Nat) (i : Nat) := p[i]?.getD 0
theorem plus_entry (p q : List Nat) (i : Nat) :
    entry (Example.plus p q) i = entry p i + entry q i := by
  induction p generalizing q i with
  | nil => simp [Example.plus, entry]
  | cons x p ih =>
    cases q with
    | nil => simp [Example.plus, entry]
    | cons y q => cases i with
      | zero => rfl
      | succ i => exact ih q i
theorem ring_zero (n : Nat) : entry (Example.ring (n+1)) 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Example.ring, plus_entry, ih]
    rfl
theorem ring_entry (n k : Nat) : entry (Example.ring (n+1)) k = coeff (n+1) k := by
  match n, k with
  | n, 0 => rw [ring_zero, coeff_zero]
  | 0, k+1 => rw [coeff_one]; rfl
  | 1, 1 => rfl
  | 1, k+2 => rw [coeff_two, path_empty]; rfl
  | n+2, k+1 =>
    rw [Example.ring, plus_entry, coeff_rec, ring_entry (n+1)]
    exact congrArg (_ + ·) (ring_entry n k)
theorem ring_card (n k : Nat) (hn : 0 < n) :
    (Example.ring n)[k]?.getD 0 = (matchings n k).length := by
  cases n with
  | zero => omega
  | succ n => exact (ring_entry n k).trans (coeff_card _ _)
end Coupon.CycleCount
namespace Coupon.Words
def words (A : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | d+1 => A.flatMap (fun x => (words A d).map (x :: ·))
def seen (w : List Nat) : Nat → Prop := fun x => x ∈ w
theorem mem_words (A w : List Nat) (d : Nat) :
    w ∈ words A d ↔ w.length = d ∧ w ⊆ A := by
  induction d generalizing w with
  | zero => cases w <;> simp [words]
  | succ d ih =>
    cases w with
    | nil => simp [words, List.mem_flatMap]
    | cons x w =>
      simp [words, List.mem_flatMap, ih, List.cons_subset]
      grind
theorem length_words (A : List Nat) (d : Nat) :
    (words A d).length = A.length ^ d := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    rw [words, List.length_flatMap]
    simp only [List.length_map, ih]
    rw [show (fun _ : Nat => A.length ^ d) = Function.const Nat (A.length ^ d) by rfl,
      List.map_const, List.sum_replicate_nat, Nat.pow_succ, Nat.mul_comm]
theorem nodup_prefix (x : Nat) {W : List (List Nat)} (h : W.Nodup) :
    (W.map (x :: ·)).Nodup := by
  simpa [List.Nodup, List.pairwise_map, Ne] using h
theorem nodup_blocks {A : List Nat} {W : List (List Nat)} (ha : A.Nodup) (hw : W.Nodup) :
    (A.flatMap (fun x => W.map (x :: ·))).Nodup := by
  induction A with
  | nil => simp
  | cons x A ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp ha
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_prefix x hw, ih hn, ?_⟩
    intro u hu v hv h
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨y, hy, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv
    exact hx ((List.cons.inj h).1.symm ▸ hy)
theorem nodup_words {A : List Nat} (ha : A.Nodup) (d : Nat) : (words A d).Nodup := by
  induction d with
  | zero => simp [words]
  | succ d ih => exact nodup_blocks ha ih
def total {α : Type} (L : List α) (f : α → Int) : Int := (L.map f).sum
theorem total_congr {α : Type} (L : List α) {f g : α → Int}
    (h : ∀ x ∈ L, f x = g x) : total L f = total L g :=
  congrArg List.sum (List.map_congr_left h)
theorem total_zero {α : Type} (L : List α) : total L (fun _ => 0) = 0 := by
  induction L <;> simp_all [total]
theorem total_add {α : Type} (L : List α) (f g : α → Int) :
    total L (fun x => f x + g x) = total L f + total L g := by
  induction L with
  | nil => simp [total]
  | cons x L ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [ih]
    omega
theorem total_mul {α : Type} (L : List α) (c : Int) (f : α → Int) :
    total L (fun x => c * f x) = c * total L f := by
  induction L with
  | nil => simp [total]
  | cons x L ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [ih, Int.mul_add]
theorem total_swap {α β : Type} (L : List α) (R : List β) (f : α → β → Int) :
    total L (fun x => total R (f x)) = total R (fun y => total L (fun x => f x y)) := by
  induction L with
  | nil => simp [total_zero, show ∀ g : α → Int, total [] g = 0 by intro g; rfl]
  | cons x L ih =>
    have eq : ∀ g : α → Int, total (x :: L) g = g x + total L g :=
      fun g => by simp [total]
    simp only [eq]
    rw [total_add, ih]
theorem total_blocks (A : List Nat) (W : List (List Nat)) (f : List Nat → Int) :
    total (A.flatMap (fun x => W.map (x :: ·))) f =
      total A (fun x => total W (fun w => f (x :: w))) := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    simp only [total, List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, List.map_cons, List.sum_cons] at *
    rw [ih]
noncomputable def flag (P : Prop) : Int := by
  classical
  exact if P then 1 else 0
theorem flag_true {P : Prop} (h : P) : flag P = 1 := by simp [flag, h]
theorem flag_false {P : Prop} (h : ¬P) : flag P = 0 := by simp [flag, h]
noncomputable def count {α : Type} (L : List α) (p : α → Prop) : Nat := by
  classical
  exact (L.filter (fun x => decide (p x))).length
theorem count_eq {α : Type} (L : List α) (p : α → Prop) :
    (count L p : Int) = total L (fun x => flag (p x)) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases h : p x <;>
      simp [count, flag, total, h] at *
    all_goals omega
theorem total_letters {A S : List Nat} (ha : A.Nodup) (hs : S.Nodup) (sub : S ⊆ A)
    (c : Int) : total A (fun x => if x ∈ S then c else 0) = (S.length : Int) * c := by
  let T := A.filter (fun x => decide (x ∈ S))
  have ht : T.Nodup := ha.sublist List.filter_sublist
  have hperm : T.Perm S := (List.perm_ext_iff_of_nodup ht hs).mpr (by
    intro x
    simp [T]
    exact fun hx => sub hx)
  have hlen : count A (fun x => x ∈ S) = S.length := by
    classical
    have eq : count A (fun x => x ∈ S) = T.length := by
      unfold count T
      congr 1
      apply List.filter_congr
      intro x _
      simp
    exact eq.trans hperm.length_eq
  rw [← hlen, count_eq, Int.mul_comm, ← total_mul]
  apply total_congr
  intro x _
  by_cases h : x ∈ S <;> simp [flag, h]
theorem flag_prefix {S : List Nat} (hs : S.Nodup) (w : List Nat) (x : Nat) :
    flag (seen (x :: w) = seen S) =
      if x ∈ S then flag (seen w = seen S) + flag (seen w = seen (S.erase x))
      else 0 := by
  have test (a b : List Nat) : seen a = seen b ↔ ∀ y, y ∈ a ↔ y ∈ b := by
    constructor
    · intro e y
      exact Iff.of_eq (congrFun e y)
    · intro e
      exact funext fun y => propext (e y)
  have key : seen (x :: w) = seen S ↔
      x ∈ S ∧ (seen w = seen S ∨ seen w = seen (S.erase x)) := by
    simp only [test, List.mem_cons, hs.mem_erase_iff]
    by_cases hx : x ∈ w <;> grind
  have disj : seen w = seen S → seen w = seen (S.erase x) → x ∉ S := by
    intro a b h
    exact hs.not_mem_erase (((test _ _).mp (a.symm.trans b) x).mp h)
  by_cases h : x ∈ S
  · by_cases a : seen w = seen S
    · simp [key, h, a, flag_false (show seen S ≠ seen (S.erase x) from
        fun b => disj a (a.trans b) h), flag_true]
    · simp [key, h, a, flag_false]
  · simp [key, h, flag_false]
theorem total_prefix {S : List Nat} (hs : S.Nodup) (W : List (List Nat)) (x : Nat) :
    total W (fun w => flag (seen (x :: w) = seen S)) =
      if x ∈ S then total W (fun w => flag (seen w = seen S)) +
        total W (fun w => flag (seen w = seen (S.erase x))) else 0 := by
  by_cases h : x ∈ S
  · rw [ite_eq_left h, ← total_add]
    exact total_congr W fun w _ => by rw [flag_prefix hs, ite_eq_left h]
  · rw [ite_eq_right h, ← total_zero W]
    exact total_congr W fun w _ => by rw [flag_prefix hs, ite_eq_right h]
theorem total_onto {A S : List Nat} (ha : A.Nodup) (hs : S.Nodup) (sub : S ⊆ A)
    (d : Nat) : total (words A d) (fun w => flag (seen w = seen S)) = onto d S.length := by
  induction d generalizing S with
  | zero =>
    cases S with
    | nil => simp [words, total, flag, onto]
    | cons x S =>
      have h : seen [] ≠ seen (x :: S) := by
        intro e
        have t := congrFun e x
        simp [seen] at t
      simp [words, total, flag_false h, onto]
  | succ d ih =>
    rw [words, total_blocks, onto, advance, ← total_letters ha hs sub]
    apply total_congr
    intro x _
    rw [total_prefix hs]
    by_cases h : x ∈ S
    · rw [ite_eq_left h, ite_eq_left h, ih hs sub, ih (hs.erase x) (List.erase_subset.trans sub),
        List.length_erase_of_mem h]
    · rw [ite_eq_right h, ite_eq_right h]
theorem exact_support {A S : List Nat} (ha : A.Nodup) (hs : S.Nodup) (sub : S ⊆ A)
    (d : Nat) :
    (count (words A d) (fun w => seen w = seen S) : Int) = onto d S.length := by
  rw [count_eq, total_onto ha hs sub]
def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: A => subsets A ++ (subsets A).map (x :: ·)
theorem mem_subsets (A S : List Nat) : S ∈ subsets A ↔ S.Sublist A := by
  induction A generalizing S with
  | nil => simp [subsets]
  | cons x A ih =>
    simp only [subsets, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
    grind
theorem nodup_subsets {A : List Nat} (ha : A.Nodup) : (subsets A).Nodup := by
  induction A with
  | nil => simp [subsets]
  | cons x A ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp ha
    rw [subsets, List.nodup_append]
    refine ⟨ih hn, nodup_prefix x (ih hn), ?_⟩
    intro u hu v hv h
    obtain ⟨S, _, rfl⟩ := List.mem_map.mp hv
    subst u
    exact hx (((mem_subsets A _).mp hu).subset List.mem_cons_self)
def picked (A w : List Nat) := A.filter (fun x => decide (x ∈ w))
theorem picked_mem (A w : List Nat) : picked A w ∈ subsets A :=
  (mem_subsets A _).mpr List.filter_sublist
theorem seen_picked {A w : List Nat} (sub : w ⊆ A) : seen (picked A w) = seen w := by
  funext x
  apply propext
  simp [seen, picked]
  exact fun h => sub h
theorem picked_sublist {A S : List Nat} (ha : A.Nodup) (hs : S.Sublist A) :
    picked A S = S := by
  induction A generalizing S with
  | nil =>
    obtain rfl := List.sublist_nil.mp hs
    rfl
  | cons x A ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp ha
    rcases List.sublist_cons_iff.mp hs with h | ⟨T, rfl, h⟩
    · have e : x ∉ S := fun hm => hx (h.subset hm)
      simpa [picked, e] using ih hn h
    · have e : picked A (x :: T) = picked A T := by
        apply List.filter_congr
        intro y hy
        have ne : y ≠ x := by intro eq; exact hx (eq ▸ hy)
        simp [ne]
      change ((x :: A).filter (fun y => decide (y ∈ x :: T))) = _
      rw [List.filter_cons, ite_eq_left (by simp)]
      exact congrArg (x :: ·) (e.trans (ih hn h))
theorem support_unique {A S w : List Nat} (ha : A.Nodup) (hs : S ∈ subsets A)
    (hw : w ⊆ A) : seen w = seen S ↔ picked A w = S := by
  constructor
  · intro e
    have he : picked A w = picked A S := by
      apply List.filter_congr
      intro x _
      have h : x ∈ w ↔ x ∈ S := Iff.of_eq (congrFun e x)
      simp [h]
    exact he.trans (picked_sublist ha ((mem_subsets A S).mp hs))
  · intro h
    rw [← h, seen_picked hw]
theorem total_at {α : Type} {L : List α} (hn : L.Nodup) (a : α) (ha : a ∈ L) (f : α → Int) :
    total L (fun x => flag (a = x) * f x) = f a := by
  induction L with
  | nil => contradiction
  | cons x L ih =>
    obtain ⟨hx, hL⟩ := List.nodup_cons.mp hn
    have eq : ∀ g : α → Int, total (x :: L) g = g x + total L g :=
      fun g => by simp [total]
    rw [eq]
    rcases List.mem_cons.mp ha with rfl | hm
    · have z : total L (fun y => flag (a = y) * f y) = 0 := by
        rw [← total_zero L]
        apply total_congr
        intro y hy
        have ne : a ≠ y := fun e => hx (e ▸ hy)
        simp [flag_false ne]
      rw [z, flag_true rfl, Int.one_mul, Int.add_zero]
    · have ne : a ≠ x := fun e => hx (e ▸ hm)
      rw [ih hL hm, flag_false ne, Int.zero_mul, Int.zero_add]
theorem by_support {A : List Nat} (ha : A.Nodup) (d : Nat) (f : (Nat → Prop) → Int) :
    total (words A d) (fun w => f (seen w)) =
      total (subsets A) (fun S => onto d S.length * f (seen S)) := by
  let term := fun w S => flag (seen w = seen S) * f (seen S)
  calc
    _ = total (words A d) (fun w => total (subsets A) (term w)) := by
      apply total_congr
      intro w hw
      have sub := ((mem_words A w d).mp hw).2
      have e := total_at (nodup_subsets ha) (picked A w) (picked_mem A w)
        (fun S => f (seen S))
      rw [seen_picked sub] at e
      rw [← e]
      apply total_congr
      intro S hs
      simp only [term, support_unique ha hs sub]
    _ = total (subsets A) (fun S => total (words A d) (fun w => term w S)) :=
      total_swap _ _ term
    _ = _ := by
      apply total_congr
      intro S hs
      have sub := (mem_subsets A S).mp hs
      rw [← total_onto ha (ha.sublist sub) sub.subset, Int.mul_comm, ← total_mul]
      apply total_congr
      intro w _
      exact Int.mul_comm _ _
noncomputable def successes (A : List Nat) (ok : (Nat → Prop) → Prop) (d : Nat) : Nat :=
  count (words A d) (fun w => ok (seen w))
noncomputable def feasible (A : List Nat) (ok : (Nat → Prop) → Prop) (k : Nat) : Nat :=
  count (subsets A) (fun S => S.length = k ∧ ok (seen S))
theorem dot_total {α : Type} (a : Nat → Int) (L : List α) (f : α → Nat → Int) (n : Nat) :
    dot a (fun k => total L (fun x => f x k)) n = total L (fun x => dot a (f x) n) := by
  induction n with
  | zero => simp [dot, total_zero]
  | succ n ih =>
    simp only [dot, total_add, total_mul, ih]
theorem dot_single (a : Nat → Int) (k n : Nat) (c : Int) :
    dot a (fun i => if i = k then c else 0) n = if k < n then a k * c else 0 := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot, ih]
    by_cases h : n = k
    · subst n
      simp
    · rw [ite_eq_right h, Int.mul_zero, Int.add_zero]
      simp only [show k < n+1 ↔ k < n by omega]
theorem dot_indicator (d k : Nat) (p : Prop) :
    dot (onto d) (fun i => flag (k = i ∧ p)) (d+1) = onto d k * flag p := by
  have e : (fun i => flag (k = i ∧ p)) = (fun i => if i = k then flag p else 0) := by
    funext i
    by_cases h : i = k
    · simp [h]
    · simp [h, Ne.symm h, flag_false]
  rw [e, dot_single]
  by_cases h : k < d+1
  · exact ite_eq_left h
  · simp [h, Coupon.support d k (by omega)]
theorem success_dot {A : List Nat} (ha : A.Nodup) (ok : (Nat → Prop) → Prop) (d : Nat) :
    (successes A ok d : Int) = dot (onto d) (fun k => (feasible A ok k : Int)) (d+1) := by
  unfold successes feasible
  rw [count_eq, by_support ha d (fun s => flag (ok s))]
  simp only [count_eq]
  rw [dot_total (onto d) (subsets A)
    (fun S k => flag (S.length = k ∧ ok (seen S))) (d+1)]
  simp only [dot_indicator]
theorem dot_sub (a b c : Nat → Int) (n : Nat) :
    dot a (fun i => b i - c i) n = dot a b n - dot a c n := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot, dot, dot, ih, Int.mul_sub]
    omega
theorem variation_words {A B : List Nat} (ha : A.Nodup) (hb : B.Nodup)
    (okA okB : (Nat → Prop) → Prop) (r : Nat) (s : Bool)
    (h : Alt (fun d => (successes A okA d : Int) - successes B okB d) r s 0) :
    Alt (fun k => (feasible A okA k : Int) - feasible B okB k) r s 0 := by
  apply variation_fibres
  simpa only [dot_sub, success_dot ha, success_dot hb] using h
def complement (A S : List Nat) := A.filter (fun x => decide (x ∉ S))
theorem mem_complement (A S : List Nat) (x : Nat) :
    x ∈ complement A S ↔ x ∈ A ∧ x ∉ S := by
  simp [complement]
theorem complement_mem (A S : List Nat) : complement A S ∈ subsets A :=
  (mem_subsets A _).mpr List.filter_sublist
theorem complement_twice {A S : List Nat} (ha : A.Nodup) (hs : S ∈ subsets A) :
    complement A (complement A S) = S := by
  have h : complement A (complement A S) = picked A S := by
    apply List.filter_congr
    intro x hx
    simp [mem_complement, hx]
  exact h.trans (picked_sublist ha ((mem_subsets A S).mp hs))
theorem length_complement {A S : List Nat} (ha : A.Nodup) (hs : S ∈ subsets A) :
    (complement A S).length + S.length = A.length := by
  have h (L : List Nat) : (complement L S).length + (picked L S).length = L.length := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      by_cases hx : x ∈ S <;>
        simp [complement, picked, hx] at * <;> omega
  simpa only [picked_sublist ha ((mem_subsets A S).mp hs)] using h A
theorem total_complements {A : List Nat} (ha : A.Nodup) (f : List Nat → Int) :
    total (subsets A) f = total (subsets A) (fun S => f (complement A S)) := by
  have hn := nodup_subsets ha
  let t := fun S M => flag (complement A M = S) * f S
  calc
    _ = total (subsets A) (fun S => total (subsets A) (t S)) := by
      apply total_congr
      intro S hs
      have eq := total_at hn (complement A S) (complement_mem A S) (fun _ => f S)
      rw [← eq]
      apply total_congr
      intro M hm
      have h : complement A M = S ↔ complement A S = M := by
        constructor <;> intro e
        · rw [← e, complement_twice ha hm]
        · rw [← e, complement_twice ha hs]
      simp only [t, h]
    _ = total (subsets A) (fun M => total (subsets A) (fun S => t S M)) :=
      total_swap _ _ t
    _ = _ := by
      apply total_congr
      intro M _
      exact total_at hn _ (complement_mem A M) f
def covered {V : Type} (a b : V → Nat) (P : Nat → Prop) : Prop :=
  ∀ v, P (a v) ∨ P (b v)
def matching {V : Type} (a b : V → Nat) (M : List Nat) : Prop :=
  ∀ v, ¬(a v ∈ M ∧ b v ∈ M)
noncomputable def matchings {V : Type} (A : List Nat) (a b : V → Nat) (j : Nat) : Nat :=
  count (subsets A) (fun M => M.length = j ∧ matching a b M)
theorem covered_complement {V : Type} {A : List Nat} {a b : V → Nat}
    (ha : ∀ v, a v ∈ A) (hb : ∀ v, b v ∈ A) (M : List Nat) :
    covered a b (seen (complement A M)) ↔ matching a b M := by
  simp only [covered, seen, mem_complement, ha, hb, true_and, matching]
  constructor
  · intro h v hn
    exact (h v).elim (fun x => x hn.1) (fun x => x hn.2)
  · intro h v
    by_cases hx : a v ∈ M
    · exact Or.inr fun hy => h v ⟨hx, hy⟩
    · exact Or.inl hx
theorem feasible_matchings {V : Type} {A : List Nat} {a b : V → Nat}
    (hn : A.Nodup) (ha : ∀ v, a v ∈ A) (hb : ∀ v, b v ∈ A) (k : Nat) :
    feasible A (covered a b) k =
      if k ≤ A.length then matchings A a b (A.length-k) else 0 := by
  apply Int.ofNat_inj.mp
  unfold feasible matchings
  rw [count_eq, total_complements hn]
  by_cases h : k ≤ A.length
  · rw [ite_eq_left h, count_eq]
    apply total_congr
    intro M hm
    have hl := length_complement hn hm
    have he : (complement A M).length = k ↔ M.length = A.length-k := by omega
    simp only [he, covered_complement ha hb]
  · rw [ite_eq_right h, Int.natCast_zero, ← total_zero (subsets A)]
    apply total_congr
    intro M hm
    have hl := length_complement hn hm
    exact flag_false (by intro ht; omega)
theorem dot_flag (a : Nat → Int) (n k : Nat) (hk : k ≤ n) (p : Prop) :
    dot a (fun i => flag (k = i ∧ p)) (n+1) = a k * flag p := by
  have e : (fun i => flag (k = i ∧ p)) = (fun i => if i = k then flag p else 0) := by
    funext i
    by_cases h : i = k
    · simp [h]
    · simp [h, Ne.symm h, flag_false]
  rw [e, dot_single, ite_eq_left (show k < n+1 by omega)]
theorem matching_formula {V : Type} {A : List Nat} {a b : V → Nat}
    (hn : A.Nodup) (ha : ∀ v, a v ∈ A) (hb : ∀ v, b v ∈ A) (d : Nat) :
    (successes A (covered a b) d : Int) =
      dot (fun j => onto d (A.length-j)) (fun j => (matchings A a b j : Int)) (A.length+1) := by
  unfold successes matchings
  rw [count_eq, by_support hn d (fun P => flag (covered a b P)), total_complements hn]
  simp only [count_eq]
  rw [dot_total (fun j => onto d (A.length-j)) (subsets A)
    (fun M j => flag (M.length = j ∧ matching a b M)) (A.length+1)]
  apply total_congr
  intro M hm
  have hl := length_complement hn hm
  have he : (complement A M).length = A.length - M.length := by omega
  rw [covered_complement ha hb, he, dot_flag _ _ _ (by omega)]
end Coupon.Words
namespace Coupon.Words
def mask (A S : List Nat) : List Bool := A.map fun x => decide (x ∈ S)
theorem mask_length (A S : List Nat) : (mask A S).length = A.length := by
  simp [mask]
theorem mask_index (A S : List Nat) (i : Nat) :
    (mask A S)[i]? = some true ↔ ∃ x, A[i]? = some x ∧ x ∈ S := by
  simp [mask, List.getElem?_map]
theorem mask_size (A S : List Nat) (ha : A.Nodup) (hs : S.Sublist A) :
    (A.map fun x => decide (x ∈ S)).count true = S.length := by
  have h (L : List Nat) :
      (L.map fun x => decide (x ∈ S)).count true = (picked L S).length := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      by_cases hx : x ∈ S <;> simp [picked, hx] at * <;> omega
  rw [h A, picked_sublist ha hs]
theorem mask_insert {A : List Nat} {x : Nat} (h : x ∉ A) (S : List Nat) :
    mask (x :: A) (x :: S) = true :: mask A S := by
  have e : mask A (x :: S) = mask A S := by
    apply List.map_congr_left
    intro y hy
    have ne : y ≠ x := by intro eq; exact h (eq ▸ hy)
    simp [ne]
  change (decide (x ∈ x :: S) :: mask A (x :: S)) = _
  simp [e]
theorem mask_skip {A : List Nat} {x : Nat} (h : x ∉ A) {S : List Nat}
    (hs : S ∈ subsets A) : mask (x :: A) S = false :: mask A S := by
  have hn : x ∉ S := fun hx => h (((mem_subsets A S).mp hs).subset hx)
  simp [mask, hn]
theorem masks_enum (A : List Nat) (ha : A.Nodup) :
    (subsets A).map (mask A) = CycleCount.words A.length := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp ha
    rw [subsets, List.map_append, List.length_cons, CycleCount.words, ← ih hn]
    congr 1
    · rw [List.map_map]
      exact List.map_congr_left fun _ hs => mask_skip hx hs
    · rw [List.map_map, List.map_map]
      exact List.map_congr_left fun S _ => mask_insert hx S
theorem count_map {α β : Type} (L : List α) (f : α → β) (p : β → Prop) :
    count L (fun x => p (f x)) = count (L.map f) p := by
  apply Int.ofNat_inj.mp
  rw [count_eq, count_eq]
  simp [total, Function.comp_def]
theorem mask_count (A : List Nat) (ha : A.Nodup) (p : List Bool → Prop) :
    count (subsets A) (fun S => p (A.map fun x => decide (x ∈ S))) =
      count (CycleCount.words A.length) p := by
  rw [← masks_enum A ha, ← count_map]
  rfl
end Coupon.Words
namespace Coupon.Unions
open CycleCount
def ok : List Nat → List Bool → Prop
  | [], w => w = []
  | n :: g, w => n ≤ w.length ∧ cyclic (w.take n) = true ∧ ok g (w.drop n)
theorem ok_length (g : List Nat) (w : List Bool) (h : ok g w) : w.length = g.sum := by
  induction g generalizing w with
  | nil => simp [ok] at h; simp [h]
  | cons n g ih =>
    obtain ⟨hle, _, htail⟩ := h
    have he := ih _ htail
    rw [List.length_drop] at he
    rw [List.sum_cons]
    omega
def block (P Q : List (List Bool)) :=
  P.flatMap (fun u => Q.map (u ++ ·))
theorem block_length (P Q : List (List Bool)) :
    (block P Q).length = P.length * Q.length := by
  unfold block
  rw [List.length_flatMap]
  simp only [List.length_map]
  rw [show (fun _ : List Bool => Q.length) = Function.const _ Q.length by rfl,
      List.map_const, List.sum_replicate_nat]
theorem block_nodup (P Q : List (List Bool)) (hp : P.Nodup) (hq : Q.Nodup)
    (n : Nat) (hn : ∀ u ∈ P, u.length = n) : (block P Q).Nodup := by
  induction P with
  | nil => simp [block]
  | cons u P ih =>
    obtain ⟨hu, hp⟩ := List.nodup_cons.mp hp
    have hu' := hn u List.mem_cons_self
    have hP : ∀ v ∈ P, v.length = n := fun v hv => hn v (List.mem_cons_of_mem _ hv)
    change ((Q.map (u ++ ·)) ++ block P Q).Nodup
    rw [List.nodup_append]
    refine ⟨?_, ih hp hP, ?_⟩
    · rw [List.Nodup, List.pairwise_map]
      exact hq.imp fun h e => h (List.append_cancel_left e)
    · intro a ha b hb he
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, hv, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
      have e := congrArg (List.take n) he
      rw [← hu', List.take_left, hu', ← hP _ hv, List.take_left] at e
      exact hu (e.symm ▸ hv)
theorem mem_block (n k : Nat) (Q : List (List Bool)) (w : List Bool) :
    w ∈ block (matchings n k) Q ↔
      n ≤ w.length ∧ cyclic (w.take n) = true ∧
      (w.take n).count true = k ∧ w.drop n ∈ Q := by
  have hm (u : List Bool) :
      u ∈ matchings n k ↔ u.length = n ∧ cyclic u = true ∧ u.count true = k := by
    simp [matchings, mem_words]
  constructor
  · intro hw
    obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    obtain ⟨rfl, hc, he⟩ := (hm u).mp hu
    simp [hc, he, hv]
  · rintro ⟨hle, hc, he, hq⟩
    apply List.mem_flatMap.mpr
    refine ⟨w.take n, (hm _).mpr ⟨List.length_take_of_le hle, hc, he⟩, ?_⟩
    exact List.mem_map.mpr ⟨w.drop n, hq, List.take_append_drop _ _⟩
def split (n : Nat) (R : Nat → List (List Bool)) (j : Nat) : Nat → List (List Bool)
  | 0 => block (matchings n 0) (R j)
  | k+1 => block (matchings n (k+1)) (R j) ++ split n R (j+1) k
theorem mem_split (n : Nat) (g : List Nat) (R : Nat → List (List Bool))
    (hr : ∀ j w, w ∈ R j ↔ ok g w ∧ w.count true = j)
    (j k : Nat) (w : List Bool) :
    w ∈ split n R j k ↔
      ok (n::g) w ∧ w.count true = j+k ∧ j ≤ (w.drop n).count true := by
  have hw : (w.take n).count true + (w.drop n).count true = w.count true := by
    rw [← List.count_append, List.take_append_drop]
  induction k generalizing j with
  | zero =>
    rw [split, mem_block, hr, ok]
    grind only
  | succ k ih =>
    rw [split, List.mem_append, mem_block, hr]
    simp only [ih (j+1), ok]
    grind only
theorem split_nodup (n : Nat) (g : List Nat) (R : Nat → List (List Bool))
    (hr : ∀ j w, w ∈ R j ↔ ok g w ∧ w.count true = j) (hd : ∀ j, (R j).Nodup)
    (j k : Nat) : (split n R j k).Nodup := by
  have hb (a b : Nat) := block_nodup _ _ (matchings_nodup n a) (hd b) n
    (fun u hu => ((mem_matchings n a u).mp hu).1)
  induction k generalizing j with
  | zero => exact hb 0 j
  | succ k ih =>
    rw [split, List.nodup_append]
    refine ⟨hb _ _, ih _, ?_⟩
    rintro x hx y hy rfl
    have h₁ := ((hr j _).mp ((mem_block _ _ _ _).mp hx).2.2.2).2
    have h₂ := ((mem_split n g R hr _ _ _).mp hy).2.2
    omega
def masks : List Nat → Nat → List (List Bool)
  | [], 0 => [[]]
  | [], _+1 => []
  | n::g, k => split n (masks g) 0 k
theorem mem_masks (g : List Nat) (k : Nat) (w : List Bool) :
    w ∈ masks g k ↔ ok g w ∧ w.count true = k := by
  induction g generalizing k w with
  | nil => cases k <;> cases w <;> simp [masks, ok]
  | cons n g ih => simp [masks, mem_split n g _ ih]
theorem masks_nodup (g : List Nat) (k : Nat) : (masks g k).Nodup := by
  induction g generalizing k with
  | nil => cases k <;> simp [masks]
  | cons n g ih => exact split_nodup n g _ (mem_masks g) ih _ _
theorem scale_entry (p : List Nat) (x k : Nat) :
    entry (p.map (· * x)) k = entry p k * x := by
  unfold entry
  rw [List.getElem?_map]
  cases p[k]? <;> simp
theorem times_zero (p q : List Nat) :
    entry (Example.times p q) 0 = entry p 0 * entry q 0 := by
  cases q with
  | nil => simp [entry, Example.times]
  | cons x q =>
    rw [Example.times, plus_entry, scale_entry]
    rfl
theorem times_step (p q : List Nat) (k : Nat) :
    entry (Example.times p q) (k+1) =
      entry p (k+1) * entry q 0 + entry (Example.times p q.tail) k := by
  cases q with
  | nil => simp [entry, Example.times]
  | cons x q =>
    rw [Example.times, plus_entry, scale_entry]
    rfl
theorem drop_zero (q : List Nat) (j : Nat) : entry (q.drop j) 0 = entry q j := by
  simp [entry]
theorem tail_drop (q : List Nat) (j : Nat) : (q.drop j).tail = q.drop (j+1) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_tail, List.getElem?_drop, List.getElem?_drop,
      show j+(i+1) = j+1+i by omega]
theorem split_length (n : Nat) (hn : 0 < n)
    (R : Nat → List (List Bool)) (q : List Nat)
    (h : ∀ j, entry q j = (R j).length) (j k : Nat) :
    entry (Example.times (Example.ring n) (q.drop j)) k = (split n R j k).length := by
  have he (i : Nat) : entry (Example.ring n) i = (matchings n i).length := ring_card n i hn
  induction k generalizing j with
  | zero => rw [times_zero, drop_zero, h, he, split, block_length]
  | succ k ih =>
    rw [times_step, tail_drop, drop_zero, he, h, ih, split, List.length_append, block_length]
theorem matching_card (g : List Nat) (hg : ∀ n ∈ g, 0 < n) (k : Nat) :
    entry (Example.matching g) k = (masks g k).length := by
  induction g generalizing k with
  | nil => cases k <;> rfl
  | cons n g ih =>
    have hg' : ∀ m ∈ g, 0 < m := fun m hm => hg m (List.mem_cons_of_mem _ hm)
    exact split_length n (hg n List.mem_cons_self) _ _ (ih hg') 0 k
theorem plus_length (p q : List Nat) :
    (Example.plus p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [Example.plus]
  | cons x p ih =>
    cases q with
    | nil => simp [Example.plus]
    | cons y q =>
      rw [Example.plus, List.length_cons, ih, List.length_cons, List.length_cons]
      omega
theorem times_length (p q : List Nat) (hp : 0 < p.length) (hq : 0 < q.length) :
    (Example.times p q).length + 1 = p.length + q.length := by
  induction q with
  | nil => simp at hq
  | cons y q ih =>
    rw [Example.times, plus_length, List.length_map, List.length_cons, List.length_cons]
    cases q with
    | nil => simp [Example.times]; omega
    | cons z q => have h := ih (by simp); omega
theorem ring_length (n : Nat) : (Example.ring n).length = n/2 + 1 := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    rw [Example.ring, plus_length, List.length_cons, ring_length (n+1), ring_length n]
    omega
theorem matching_length (g : List Nat) (hg : ∀ n ∈ g, n % 2 = 0) :
    (Example.matching g).length = g.sum/2 + 1 := by
  induction g with
  | nil => rfl
  | cons n g ih =>
    have he := hg n List.mem_cons_self
    have h := ih fun m hm => hg m (List.mem_cons_of_mem _ hm)
    have hm := ring_length n
    have ht := times_length (Example.ring n) (Example.matching g) (by omega) (by omega)
    rw [Example.matching, List.sum_cons]
    omega
def admissible (g : List Nat) : Prop := ∀ n ∈ g, n % 2 = 0 ∧ 4 ≤ n
theorem positive (g : List Nat) (hg : admissible g) : ∀ n ∈ g, 0 < n := by
  intro n hn
  have h := (hg n hn).2
  omega
theorem even_sum (g : List Nat) (hg : admissible g) : g.sum % 2 = 0 := by
  induction g with
  | nil => rfl
  | cons n g ih =>
    have he := (hg n List.mem_cons_self).1
    have ht := ih fun m hm => hg m (List.mem_cons_of_mem _ hm)
    rw [List.sum_cons]
    omega
theorem half_length (g : List Nat) (hg : admissible g) :
    (Example.matching g).length = g.sum/2 + 1 :=
  matching_length g (fun n hn => (hg n hn).1)
theorem matching_cutoff (g : List Nat) (hg : admissible g)
    (k : Nat) (hk : g.sum/2 < k) : entry (Example.matching g) k = 0 := by
  have h := half_length g hg
  unfold entry
  rw [List.getElem?_eq_none (by omega)]
  rfl
theorem masks_cutoff (g : List Nat) (hg : admissible g)
    (k : Nat) (hk : g.sum/2 < k) : masks g k = [] := by
  have h := matching_cutoff g hg k hk
  rw [matching_card g (positive _ hg)] at h
  exact List.length_eq_zero_iff.mp h
def supports (g : List Nat) : List Nat :=
  List.replicate (g.sum/2) 0 ++ (Example.matching g).reverse
theorem supports_length (g : List Nat) (hg : admissible g) :
    (supports g).length = g.sum + 1 := by
  have he := even_sum g hg
  rw [supports, List.length_append, List.length_replicate, List.length_reverse, half_length g hg]
  omega
theorem supports_entry (g : List Nat) (hg : admissible g) (j : Nat) :
    entry (supports g) j =
      if j ≤ g.sum then entry (Example.matching g) (g.sum-j) else 0 := by
  have he := even_sum g hg
  have hm := half_length g hg
  by_cases hu : j ≤ g.sum
  · rw [ite_eq_left hu]
    by_cases hl : j < g.sum/2
    · rw [matching_cutoff _ hg _ (by omega), entry, supports,
          List.getElem?_append_left (by simp [hl]), List.getElem?_replicate, ite_eq_left hl]
      rfl
    · rw [entry, supports, List.getElem?_append_right (by simp; omega), List.length_replicate,
          List.getElem?_reverse' (j := g.sum-j) (by omega)]
      rfl
  · have hs := supports_length g hg
    rw [ite_eq_right hu, entry, List.getElem?_eq_none (by omega)]
    rfl
theorem supports_card (g : List Nat) (hg : admissible g) (j : Nat) :
    (supports g)[j]?.getD 0 =
      if j ≤ g.sum then (masks g (g.sum-j)).length else 0 := by
  rw [← matching_card g (positive _ hg)]
  exact supports_entry g hg j
theorem prefix_card (g : List Nat) (hg : admissible g) (d j : Nat) (hj : j < d) :
    ((supports g).take d)[j]?.getD 0 =
      if j ≤ g.sum then (masks g (g.sum-j)).length else 0 := by
  rw [List.getElem?_take, ite_eq_left hj, supports_card g hg]
def following : List Nat → Nat → Nat
  | [], i => i
  | n::g, i => if i < n then (i+1) % n else n + following g (i-n)
theorem following_lt (g : List Nat) (i : Nat) (hi : i < g.sum) : following g i < g.sum := by
  induction g generalizing i with
  | nil => simp at hi
  | cons n g ih =>
    rw [List.sum_cons] at hi ⊢
    rw [following]
    by_cases h : i < n
    · rw [ite_eq_left h]
      have hm := Nat.mod_lt (i+1) (show 0 < n by omega)
      omega
    · rw [ite_eq_right h]
      exact Nat.add_lt_add_left (ih (i-n) (by omega)) _
theorem following_tail (n : Nat) (g : List Nat) (i : Nat) :
    following (n::g) (n+i) = n + following g i := by
  rw [following, ite_eq_right (by omega), Nat.add_sub_cancel_left]
theorem first_cycle (n : Nat) (g : List Nat) (w : List Bool) (hn : n ≤ w.length) :
    cyclic (w.take n) = true ↔
      ∀ i, i < n → ¬ (w[i]? = some true ∧ w[following (n::g) i]? = some true) := by
  rw [cyclic_iff, List.length_take_of_le hn]
  have ht (i : Nat) (hi : i < n) :
      (w.take n)[i]? = w[i]? ∧
      (w.take n)[(i+1)%n]? = w[following (n::g) i]? := by
    rw [List.getElem?_take, ite_eq_left hi, List.getElem?_take,
        ite_eq_left (Nat.mod_lt (i+1) (show 0 < n by omega)), following, ite_eq_left hi]
    exact ⟨rfl, rfl⟩
  constructor
  · intro h i hi
    rw [← (ht i hi).1, ← (ht i hi).2]
    exact h i hi
  · intro h i hi
    rw [(ht i hi).1, (ht i hi).2]
    exact h i hi
theorem ok_iff (g : List Nat) (w : List Bool) (hw : w.length = g.sum) :
    ok g w ↔ ∀ i, i < g.sum → ¬ (w[i]? = some true ∧ w[following g i]? = some true) := by
  induction g generalizing w with
  | nil => simp [ok, List.length_eq_zero_iff.mp (show w.length = 0 from hw)]
  | cons n g ih =>
    rw [List.sum_cons] at hw
    have hn : n ≤ w.length := by omega
    have hd : (w.drop n).length = g.sum := by rw [List.length_drop]; omega
    rw [ok, first_cycle n g w hn, ih _ hd, List.sum_cons]
    simp only [List.getElem?_drop]
    constructor
    · rintro ⟨_, h₁, h₂⟩ i hi
      by_cases h : i < n
      · exact h₁ i h
      · obtain ⟨j, rfl⟩ : ∃ j, i = n+j := ⟨i-n, by omega⟩
        rw [following_tail]
        exact h₂ j (by omega)
    · intro h
      refine ⟨hn, fun i hi => h i (by omega), ?_⟩
      intro i hi
      rw [← following_tail]
      exact h (n+i) (by omega)
def left (g : List Nat) (v : Fin g.sum) : Nat := v.val
def right (g : List Nat) (v : Fin g.sum) : Nat := following g v.val
theorem left_mem (g : List Nat) (v : Fin g.sum) : left g v ∈ List.range g.sum :=
  List.mem_range.mpr v.isLt
theorem right_mem (g : List Nat) (v : Fin g.sum) : right g v ∈ List.range g.sum :=
  List.mem_range.mpr (following_lt g v.val v.isLt)
theorem mask_range (n : Nat) (S : List Nat) (i : Nat) (hi : i < n) :
    (Words.mask (List.range n) S)[i]? = some true ↔ i ∈ S := by
  simp [Words.mask_index, List.getElem?_range hi]
theorem mask_ok (g S : List Nat) :
    ok g (Words.mask (List.range g.sum) S) ↔ Words.matching (left g) (right g) S := by
  rw [ok_iff _ _ (by simp [Words.mask_length])]
  constructor
  · intro h v
    have hv := h v.val v.isLt
    rw [mask_range _ _ _ v.isLt, mask_range _ _ _ (following_lt g _ v.isLt)] at hv
    exact hv
  · intro h i hi
    rw [mask_range _ _ _ hi, mask_range _ _ _ (following_lt g _ hi)]
    exact h ⟨i, hi⟩
theorem masks_count (g : List Nat) (k : Nat) :
    Words.count (words g.sum) (fun w => ok g w ∧ w.count true = k) = (masks g k).length := by
  classical
  unfold Words.count
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup ((words_nodup g.sum).filter _) (masks_nodup g k)).mpr
  intro w
  simp only [List.mem_filter, mem_words, decide_eq_true_eq, mem_masks]
  exact ⟨fun h => h.2, fun h => ⟨ok_length g w h.1, h⟩⟩
theorem subset_masks (g : List Nat) (k : Nat) :
    Words.matchings (List.range g.sum) (left g) (right g) k = (masks g k).length := by
  let A := List.range g.sum
  have ha : A.Nodup := List.nodup_range
  let p := fun w : List Bool => ok g w ∧ w.count true = k
  calc
    _ = Words.count (Words.subsets A) (fun S => p (Words.mask A S)) := by
      unfold Words.matchings Words.count
      apply congrArg List.length
      apply List.filter_congr
      intro S hS
      have hs : S.Sublist A := (Words.mem_subsets A S).mp hS
      have hw : (Words.mask A S).count true = S.length := Words.mask_size A S ha hs
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, p, hw, A, mask_ok, and_comm]
    _ = Words.count (words A.length) p := Words.mask_count A ha p
    _ = _ := by rw [show A.length = g.sum from List.length_range]; exact masks_count g k
theorem matching_entry (g : List Nat) (hg : ∀ n ∈ g, 0 < n) (k : Nat) :
    (Example.matching g)[k]?.getD 0 =
      Words.matchings (List.range g.sum) (left g) (right g) k := by
  rw [subset_masks]
  exact matching_card g hg k
theorem support_feasible (g : List Nat) (hg : admissible g) (j : Nat) :
    (supports g)[j]?.getD 0 =
      Words.feasible (List.range g.sum) (Words.covered (left g) (right g)) j := by
  rw [supports_card g hg, Words.feasible_matchings List.nodup_range (left_mem g) (right_mem g),
      List.length_range, subset_masks]
theorem prefix_feasible (g : List Nat) (hg : admissible g) (d j : Nat) (hj : j < d) :
    ((supports g).take d)[j]?.getD 0 =
      Words.feasible (List.range g.sum) (Words.covered (left g) (right g)) j := by
  rw [List.getElem?_take, ite_eq_left hj, support_feasible g hg]
noncomputable def successes (g : List Nat) (d : Nat) : Nat :=
  Words.successes (List.range g.sum) (Words.covered (left g) (right g)) d
theorem successes_dot (g : List Nat) (hg : admissible g) (d : Nat) :
    (successes g d : Int) =
      dot (onto d) (fun j => ((supports g)[j]?.getD 0 : Int)) (d+1) := by
  simp only [successes, Words.success_dot List.nodup_range, support_feasible g hg]
theorem following_head (n : Nat) (g : List Nat) (i : Nat) (hi : i < n) :
    following (n::g) i = if i+1 = n then 0 else i+1 := by
  rw [following, ite_eq_left hi]
  by_cases h : i+1 = n
  · rw [ite_eq_left h, h, Nat.mod_self]
  · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]
theorem following_preimage (g : List Nat) (j : Nat) (hj : j < g.sum) :
    ∃ i, i < g.sum ∧ following g i = j ∧
      ∀ k, k < g.sum → following g k = j → k = i := by
  induction g generalizing j with
  | nil => simp at hj
  | cons n g ih =>
    rw [List.sum_cons] at hj ⊢
    by_cases h : j < n
    · let i := if j = 0 then n-1 else j-1
      have hi : i < n := by unfold i; split <;> omega
      refine ⟨i, by omega, ?_, ?_⟩
      · rw [following_head _ _ _ hi]
        unfold i
        split <;> split <;> omega
      · intro k hk he
        by_cases hl : k < n
        · rw [following_head _ _ _ hl] at he
          unfold i
          split at he <;> split <;> omega
        · rw [following, ite_eq_right hl] at he
          omega
    · obtain ⟨i, hi, he, hu⟩ := ih (j-n) (by omega)
      refine ⟨n+i, by omega, ?_, ?_⟩
      · rw [following_tail, he]
        omega
      · intro k hk hk'
        by_cases hl : k < n
        · rw [following_head _ _ _ hl] at hk'
          split at hk' <;> omega
        · rw [following, ite_eq_right hl] at hk'
          have hki := hu (k-n) (by omega) (by omega)
          omega
theorem following_distinct (g : List Nat) (hg : admissible g) (i : Nat) (hi : i < g.sum) :
    following g i ≠ i ∧ following g (following g i) ≠ i := by
  induction g generalizing i with
  | nil => simp at hi
  | cons n g ih =>
    have hn := (hg n List.mem_cons_self).2
    have ht : admissible g := fun m hm => hg m (List.mem_cons_of_mem _ hm)
    rw [List.sum_cons] at hi
    by_cases h : i < n
    · have hh : following (n::g) i < n := by
        rw [following_head _ _ _ h]
        split <;> omega
      rw [following_head _ _ _ hh, following_head _ _ _ h]
      split <;> split <;> omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = n+j := ⟨i-n, by omega⟩
      obtain ⟨h₁, h₂⟩ := ih ht j (by omega)
      rw [following_tail, following_tail]
      omega
def incident (g : List Nat) (x : Nat) (v : Fin g.sum) : Prop :=
  left g v = x ∨ right g v = x
theorem two_labels (g : List Nat) (hg : admissible g) (v : Fin g.sum) :
    left g v ≠ right g v := Ne.symm (following_distinct g hg _ v.isLt).1
theorem two_vertices (g : List Nat) (hg : admissible g) (x : Nat) (hx : x < g.sum) :
    ∃ u v : Fin g.sum, u ≠ v ∧ ∀ w, incident g x w ↔ w = u ∨ w = v := by
  obtain ⟨i, hi, he, hu⟩ := following_preimage _ _ hx
  refine ⟨⟨x, hx⟩, ⟨i, hi⟩, ?_, ?_⟩
  · intro h
    exact (following_distinct g hg i hi).1 (he.trans (congrArg Fin.val h))
  · intro w
    constructor
    · rintro (h|h)
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (hu _ w.isLt h))
    · rintro (rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr he
theorem distinct_packets (g : List Nat) (hg : admissible g) (x y : Nat)
    (hx : x < g.sum) (hy : y < g.sum) (h : ∀ v, incident g x v ↔ incident g y v) :
    x = y := by
  apply Classical.byContradiction
  intro hne
  have hxy : following g x = y :=
    ((h ⟨x, hx⟩).mp (Or.inl rfl)).resolve_left hne
  have hyx : following g y = x :=
    ((h ⟨y, hy⟩).mpr (Or.inl rfl)).resolve_left (Ne.symm hne)
  exact (following_distinct g hg x hx).2 (by rw [hxy, hyx])
end Coupon.Unions
namespace Coupon.DrawExample
open Example Unions
theorem geometry_both :
    admissible G ∧ admissible H ∧ G.sum = 164 ∧ H.sum = 164 ∧
    G.length = 11 ∧ H.length = 11 := by
  obtain ⟨hg, hh, lg, lh, he⟩ := geometry
  have h : admissible (G ++ H) := by
    intro n hn
    have hn' := List.all_eq_true.mp he n hn
    simpa using hn'
  exact ⟨fun n hn => h n (List.mem_append_left _ hn),
    fun n hn => h n (List.mem_append_right _ hn), hg, hh, lg, lh⟩
def alphabet := List.range 164
noncomputable def diff (d : Nat) : Int := (successes G d : Int) - successes H d
theorem equal_space (d : Nat) :
    List.range G.sum = alphabet ∧ List.range H.sum = alphabet ∧
    (Words.words alphabet d).Nodup ∧ (Words.words alphabet d).length = 164^d ∧
    0 < 164^d := by
  obtain ⟨_, _, hg, hh, _, _⟩ := geometry_both
  unfold alphabet
  rw [hg, hh, Words.length_words, List.length_range]
  exact ⟨rfl, rfl, Words.nodup_words List.nodup_range _, rfl, Nat.pow_pos (by decide)⟩
theorem base_supports (g : List Nat) (hg : g.sum = 164) :
    base g = supports g := by rw [base, supports, hg]
theorem real_output (d : Nat) : diff d = output coeffDiff d := by
  obtain ⟨ag, ah, hg, hh, _, _⟩ := geometry_both
  rw [diff, successes_dot G ag, successes_dot H ah, fibres, ← Words.dot_sub]
  rw [← base_supports G hg, ← base_supports H hh]
  rfl
theorem real_witnesses :
    diff 83 < 0 ∧ 0 < diff 84 ∧ diff 87 < 0 ∧ 0 < diff 97 := by
  simp only [real_output]
  exact four_witnesses
theorem real_alternation :
    Alt diff 4 false 0 ∧ (∀ s, ¬ Alt diff 5 s 0) := by
  rw [show diff = output coeffDiff from funext real_output]
  exact exact_alternation
theorem real_prefix (d : Nat) (hd : d < 98) :
    (if diff d < 0 then (-1:Int) else if 0 < diff d then 1 else 0) =
      (if d < 83 then 0 else if d = 83 then -1
       else if d < 87 then 1 else if d < 97 then -1 else 1) := by
  rw [real_output]
  exact exact_prefix ⟨d, hd⟩
theorem onto_nonneg (d i : Nat) : 0 ≤ onto d i := by
  induction d generalizing i with
  | zero => simp only [onto]; split <;> omega
  | succ d ih =>
    rw [onto, advance]
    exact Int.mul_nonneg (by omega) (Int.add_nonneg (ih i) (ih _))
theorem onto_pos (d i : Nat) (hi : 0 < i) (hd : i ≤ d) : 0 < onto d i := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    rw [onto, advance]
    apply Int.mul_pos (by omega)
    by_cases h : i ≤ d
    · exact Int.add_pos_of_pos_of_nonneg (ih i hi h) (onto_nonneg _ _)
    · apply Int.add_pos_of_nonneg_of_pos (onto_nonneg _ _)
      cases d with
      | zero =>
        rw [show i-1 = 0 by omega]
        decide
      | succ d => exact ih _ (by omega) (by omega)
theorem dot_scaled (a b : Nat → Int) (m : Int) (n : Nat) :
    dot a (fun i => m * b i) n = m * dot a b n := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot, ih, dot, Int.mul_add, ← Int.mul_assoc, Int.mul_comm (a n) m, Int.mul_assoc]
def lower (b : Nat → Int) (m : Int) (i : Nat) : Int :=
  m * b i - (if i = 83 then 1 else 0)
theorem lower_output (b : Nat → Int) (m : Int) (d : Nat) (hd : 83 ≤ d) :
    output (lower b m) d = m * output b d - onto d 83 := by
  rw [fibres, fibres, lower_as_sub, Words.dot_sub, dot_scaled,
      Words.dot_single, ite_eq_left (by omega), Int.mul_one]
  where
    lower_as_sub : lower b m =
        fun i => m * b i - (if i = 83 then 1 else 0) := rfl
theorem lower_pattern (b : Nat → Int) (hb : ∀ i, pattern i (b i))
    (m : Int) (hm : 0 < m) (i : Nat) : pattern i (lower b m i) := by
  obtain ⟨hn, hp⟩ := hb i
  constructor
  · intro h
    by_cases hi : i = 83
    · exact Or.inl hi
    · rw [lower, ite_eq_right hi, Int.sub_zero] at h
      apply hn
      exact Int.lt_of_not_ge (fun he => (Int.not_le.mpr h)
        (Int.mul_nonneg (Int.le_of_lt hm) he))
  · intro h
    apply hp
    apply Int.lt_of_not_ge
    intro he
    have h' := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hm) he
    rw [lower] at h
    split at h <;> omega
theorem pattern_sign {s : Bool} {i : Nat} {x : Int} (p : pattern i x) (h : Sign s x) :
    (s = false ∧ (i = 83 ∨ (86 ≤ i ∧ i ≤ 92))) ∨
    (s = true ∧ ((84 ≤ i ∧ i ≤ 85) ∨ (93 ≤ i ∧ i ≤ 160))) := by
  cases s
  · exact Or.inl ⟨rfl, p.1 h⟩
  · exact Or.inr ⟨rfl, p.2 h⟩
theorem pattern_bound (b : Nat → Int) (hb : ∀ i, pattern i (b i)) :
    ¬ Alt (output b) 5 false 0 := by
  intro h
  obtain ⟨i, _, hi, j, ij, hj, k, jk, hk, l, kl, hl, m, lm, hm, _⟩ := variation _ _ _ h
  have a := pattern_sign (hb i) hi
  have c := pattern_sign (hb j) hj
  have d := pattern_sign (hb k) hk
  have e := pattern_sign (hb l) hl
  have f := pattern_sign (hb m) hm
  simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
    false_and, true_and, or_false, false_or] at a c d e f
  omega
theorem lower_pos (b : Nat → Int) (m : Int) (d : Nat) (hd : 83 ≤ d)
    (hm : onto d 83 < m) (h : 0 < output b d) : 0 < output (lower b m) d := by
  rw [lower_output b m d hd]
  have ho := onto_nonneg d 83
  have hx := Int.mul_le_mul_of_nonneg_left (show 1 ≤ output b d by omega)
    (show 0 ≤ m by omega)
  rw [Int.mul_one] at hx
  omega
theorem lower_neg (b : Nat → Int) (m : Int) (d : Nat) (hd : 83 ≤ d)
    (hm : 0 < m) (h : output b d ≤ 0) : output (lower b m) d < 0 := by
  rw [lower_output b m d hd]
  have ho := onto_pos d 83 (by decide) hd
  have hx := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hm) h
  omega
theorem tail_positive (b : Nat → Int) (hb : ∀ i, pattern i (b i))
    (hw : output b 83 < 0 ∧ 0 < output b 84 ∧ output b 87 < 0 ∧ 0 < output b 97)
    (d : Nat) (hd : 97 ≤ d) : 0 < output b d := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hw
  by_cases he : d = 97
  · exact he.symm ▸ h₄
  apply Int.lt_of_not_ge
  intro hn
  let m := onto 84 83 + onto 97 83 + 1
  have hm : 0 < m ∧ onto 84 83 < m ∧ onto 97 83 < m := by
    have h₅ := onto_nonneg 84 83
    have h₆ := onto_nonneg 97 83
    unfold m
    omega
  apply pattern_bound _ (lower_pattern b hb m hm.1)
  exact ⟨83, by decide, lower_neg b m 83 (by decide) hm.1 (Int.le_of_lt h₁),
    84, by decide, lower_pos b m 84 (by decide) hm.2.1 h₂,
    87, by decide, lower_neg b m 87 (by decide) hm.1 (Int.le_of_lt h₃),
    97, by decide, lower_pos b m 97 (by decide) hm.2.2 h₄,
    d, by omega, lower_neg b m d (by omega) hm.1 hn, trivial⟩
theorem real_tail (d : Nat) (hd : 97 ≤ d) : 0 < diff d := by
  rw [real_output]
  exact tail_positive coeffDiff all_indices four_witnesses d hd
theorem real_sign (d : Nat) :
    (if diff d < 0 then (-1:Int) else if 0 < diff d then 1 else 0) =
      (if d < 83 then 0 else if d = 83 then -1
       else if d < 87 then 1 else if d < 97 then -1 else 1) := by
  by_cases h : d < 98
  · exact real_prefix d h
  · have hp := real_tail d (by omega)
    rw [ite_eq_right (by omega), ite_eq_left hp, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem read_sign (d : Nat) (x : Int)
    (h : (if x < 0 then (-1:Int) else if 0 < x then 1 else 0) =
      (if d < 83 then 0 else if d = 83 then -1
       else if d < 87 then 1 else if d < 97 then -1 else 1)) :
    (x = 0 ↔ d < 83) ∧
    (x < 0 ↔ d = 83 ∨ (87 ≤ d ∧ d < 97)) ∧
    (0 < x ↔ (84 ≤ d ∧ d < 87) ∨ 97 ≤ d) := by
  split at h <;> omega
theorem counts_order (d : Nat) :
    (successes G d = successes H d ↔ d < 83) ∧
    (successes G d < successes H d ↔ d = 83 ∨ (87 ≤ d ∧ d < 97)) ∧
    (successes H d < successes G d ↔ (84 ≤ d ∧ d < 87) ∨ 97 ≤ d) := by
  have h := read_sign d _ (real_sign d)
  unfold diff at h
  omega
theorem probability_order (d : Nat) :
    let Dg := (Words.words (List.range G.sum) d).length
    let Dh := (Words.words (List.range H.sum) d).length
    Dg = 164^d ∧ Dh = 164^d ∧ 0 < Dg ∧ 0 < Dh ∧
    (successes G d * Dh = successes H d * Dg ↔ d < 83) ∧
    (successes G d * Dh < successes H d * Dg ↔ d = 83 ∨ (87 ≤ d ∧ d < 97)) ∧
    (successes H d * Dg < successes G d * Dh ↔ (84 ≤ d ∧ d < 87) ∨ 97 ≤ d) := by
  obtain ⟨hg, hh, _, hlen, hpos⟩ := equal_space d
  dsimp only
  rw [hg, hh, hlen]
  refine ⟨rfl, rfl, hpos, hpos, ?_⟩
  rw [Nat.mul_right_cancel_iff hpos, Nat.mul_lt_mul_right hpos, Nat.mul_lt_mul_right hpos]
  exact counts_order d
end Coupon.DrawExample
namespace Coupon.GraphVariation
open Unions
noncomputable def m (g : List Nat) (j : Nat) : Nat :=
  Words.matchings (List.range g.sum) (left g) (right g) j
noncomputable def matchDiff (g h : List Nat) (j : Nat) : Int := (m g j : Int) - m h j
noncomputable def drawDiff (g h : List Nat) (d : Nat) : Int :=
  (successes g d : Int) - successes h d
theorem cutoff (g : List Nat) (hg : admissible g) (j : Nat) (hj : g.sum/2 < j) :
    m g j = 0 := by
  unfold m
  rw [← matching_entry g (positive g hg)]
  exact matching_cutoff g hg j hj
theorem dot_truncate (a b : Nat → Int) (lo hi : Nat) (hle : lo ≤ hi)
    (hz : ∀ i, lo ≤ i → b i = 0) : dot a b hi = dot a b lo := by
  induction hi with
  | zero => rw [show lo = 0 by omega]
  | succ hi ih =>
    by_cases h : lo = hi+1
    · rw [h]
    · rw [dot, hz hi (by omega), Int.mul_zero, Int.add_zero, ih (by omega)]
theorem half_formula (g : List Nat) (hg : admissible g) (d : Nat) :
    (successes g d : Int) =
      dot (fun j => onto d (g.sum-j)) (fun j => (m g j : Int)) (g.sum/2+1) := by
  rw [successes, Words.matching_formula List.nodup_range (left_mem g) (right_mem g),
      List.length_range]
  apply dot_truncate _ (fun j => (m g j : Int)) _ _ (by omega)
  intro j hj
  rw [cutoff g hg j (by omega)]
  rfl
def factorial : Nat → Nat
  | 0 => 1
  | i+1 => (i+1) * factorial i
def stirling : Nat → Nat → Nat
  | 0, i => if i = 0 then 1 else 0
  | _+1, 0 => 0
  | d+1, i+1 => (i+1) * stirling d (i+1) + stirling d i
theorem onto_stirling (d i : Nat) : onto d i = ((factorial i * stirling d i : Nat) : Int) := by
  induction d generalizing i with
  | zero => cases i <;> simp [onto, stirling, factorial]
  | succ d ih =>
    rw [onto, advance, ih, ih]
    cases i with
    | zero => simp [stirling]
    | succ i =>
      rw [Nat.add_sub_cancel, stirling, factorial]
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      grind only
theorem dot_as_sum (a b : Nat → Nat) (n : Nat) :
    dot (fun i => (a i : Int)) (fun i => (b i : Int)) n =
      (((List.range n).map (fun i => b i * a i)).sum : Nat) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot, ih, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Int.natCast_add, Int.natCast_mul, Int.mul_comm (a n : Int)]
theorem count_formula (g : List Nat) (hg : admissible g) (d : Nat) :
    successes g d =
      ((List.range (g.sum/2+1)).map
        (fun j => m g j * factorial (g.sum-j) * stirling d (g.sum-j))).sum := by
  apply Int.ofNat_inj.mp
  rw [half_formula g hg]
  simp only [onto_stirling, Nat.mul_assoc]
  exact dot_as_sum (fun j => factorial (g.sum-j) * stirling d (g.sum-j)) (m g) _
def reversedDiff (g h : List Nat) (i : Nat) : Int :=
  ((supports g)[i]?.getD 0 : Int) - (supports h)[i]?.getD 0
theorem output_diff (g h : List Nat) (hg : admissible g) (hh : admissible h) :
    drawDiff g h = output (reversedDiff g h) := by
  funext d
  rw [drawDiff, successes_dot g hg, successes_dot h hh, fibres, ← Words.dot_sub]
  rfl
theorem reversed_entry (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (i : Nat) :
    reversedDiff g h i = if i ≤ g.sum then matchDiff g h (g.sum-i) else 0 := by
  rw [reversedDiff, supports_card g hg, supports_card h hh, ← he, matchDiff, m, m,
      subset_masks, subset_masks]
  split <;> simp
theorem alt_weaken {f : Nat → Int} {r u v : Nat} {s : Bool}
    (huv : u ≤ v) (a : Alt f r s v) : Alt f r s u := by
  cases r with
  | zero => trivial
  | succ r =>
    obtain ⟨i, hi, h, tail⟩ := a
    exact ⟨i, Nat.le_trans huv hi, h, tail⟩
theorem sign_ne {x : Int} {s : Bool} (h : Sign s x) : x ≠ 0 := by
  cases s <;> simp [Sign] at h <;> omega
theorem reverse_acc {a b : Nat → Int} {n : Nat}
    (h : ∀ i, a i = if i ≤ n then b (n-i) else 0)
    (r t lo : Nat) (s : Bool) (x : Alt a r s lo) (y : Alt b t (!s) (n+1-lo)) :
    ∃ z, Alt b (r+t) z 0 := by
  induction r generalizing t lo s with
  | zero => rw [Nat.zero_add]; exact ⟨!s, alt_weaken (Nat.zero_le _) y⟩
  | succ r ih =>
    obtain ⟨i, hi, hs, rest⟩ := x
    have hn : i ≤ n := by
      apply Nat.le_of_not_gt
      intro e
      exact sign_ne hs ((h i).trans (ite_eq_right (by omega)))
    rw [h i, ite_eq_left hn] at hs
    have acc : Alt b (t+1) (!(!s)) (n+1-(i+1)) := by
      rw [Bool.not_not]
      exact ⟨n-i, by omega, hs, alt_weaken (by omega) y⟩
    rw [show r+1+t = r+(t+1) by omega]
    exact ih _ _ _ rest acc
theorem variation_counts (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (r : Nat) (s : Bool) (a : Alt (drawDiff g h) r s 0) :
    ∃ z, Alt (matchDiff g h) r z 0 := by
  rw [output_diff g h hg hh] at a
  have v := variation _ _ _ a
  exact reverse_acc (reversed_entry g h hg hh he) r 0 0 s v trivial
theorem matchDiff_cutoff (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (i : Nat) (hi : g.sum/2 < i) :
    matchDiff g h i = 0 := by
  rw [matchDiff, cutoff g hg _ hi, cutoff h hh _ (by omega), Int.sub_self]
theorem alt_span {f : Nat → Int} {k n : Nat}
    (hb : ∀ i, f i ≠ 0 → k ≤ i ∧ i ≤ n) (r lo : Nat) (s : Bool)
    (a : Alt f (r+1) s lo) : max k lo + r ≤ n := by
  induction r generalizing lo s with
  | zero =>
    obtain ⟨i, hi, hs, _⟩ := a
    have h := hb i (sign_ne hs)
    omega
  | succ r ih =>
    obtain ⟨i, hi, hs, tail⟩ := a
    have h := hb i (sign_ne hs)
    have t := ih _ _ tail
    omega
theorem discrepancy_interval (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (k : Nat) (ha : ∀ i, i < k → m g i = m h i)
    (i : Nat) (hi : matchDiff g h i ≠ 0) : k ≤ i ∧ i ≤ g.sum/2 := by
  constructor
  · apply Nat.le_of_not_gt
    intro hlt
    exact hi (by rw [matchDiff, ha i hlt, Int.sub_self])
  · exact Nat.le_of_not_gt fun hlt => hi (matchDiff_cutoff g h hg hh he i hlt)
theorem initial_agreement (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (k : Nat) (ha : ∀ i, i < k → m g i = m h i)
    (r : Nat) (s : Bool) (a : Alt (drawDiff g h) (r+1) s 0) : k+r ≤ g.sum/2 := by
  obtain ⟨z, hz⟩ := variation_counts g h hg hh he _ s a
  have ht := alt_span (discrepancy_interval g h hg hh he k ha) _ _ _ hz
  omega
def denominator (g : List Nat) (d : Nat) : Nat := (Words.words (List.range g.sum) d).length
theorem space (g : List Nat) (d : Nat) :
    (Words.words (List.range g.sum) d).Nodup ∧ denominator g d = g.sum^d := by
  refine ⟨Words.nodup_words List.nodup_range _, ?_⟩
  rw [denominator, Words.length_words, List.length_range]
theorem positive_space (g : List Nat) (hn : 0 < g.sum) (d : Nat) :
    0 < denominator g d := by rw [(space g d).2]; exact Nat.pow_pos hn
noncomputable def cross (g h : List Nat) (d : Nat) : Int :=
  ((successes g d * denominator h d : Nat) : Int) -
  ((successes h d * denominator g d : Nat) : Int)
theorem cross_eq (g h : List Nat) (he : g.sum = h.sum) (d : Nat) :
    cross g h d = drawDiff g h d * (denominator g d : Int) := by
  have hd : denominator h d = denominator g d := by
    rw [(space h d).2, (space g d).2, he]
  rw [cross, hd, Int.natCast_mul, Int.natCast_mul, drawDiff, Int.sub_mul]
theorem cross_sign (g h : List Nat) (he : g.sum = h.sum) (hn : 0 < g.sum)
    (s : Bool) (d : Nat) : Sign s (cross g h d) ↔ Sign s (drawDiff g h d) := by
  have hx := positive_space g hn d
  have hp : (0 : Int) < (denominator g d : Int) := by omega
  rw [cross_eq g h he]
  cases s
  · change drawDiff g h d * _ < 0 ↔ drawDiff g h d < 0
    simpa only [Int.zero_mul] using
      (Int.mul_lt_mul_right (b := drawDiff g h d) (c := 0) hp)
  · change 0 < drawDiff g h d * _ ↔ 0 < drawDiff g h d
    simpa only [Int.zero_mul] using
      (Int.mul_lt_mul_right (b := 0) (c := drawDiff g h d) hp)
theorem cross_alt (g h : List Nat) (he : g.sum = h.sum) (hn : 0 < g.sum)
    (r : Nat) (s : Bool) (lo : Nat) :
    Alt (cross g h) r s lo ↔ Alt (drawDiff g h) r s lo := by
  induction r generalizing lo s with
  | zero => rfl
  | succ r ih => simp only [Alt, cross_sign g h he hn, ih]
theorem variation_probabilities (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (hn : 0 < g.sum) (r : Nat) (s : Bool)
    (a : Alt (cross g h) r s 0) : ∃ z, Alt (matchDiff g h) r z 0 :=
  variation_counts g h hg hh he r s ((cross_alt g h he hn _ _ _).mp a)
def atLeast (f : Nat → Int) (r : Nat) : Prop := r = 0 ∨ ∃ s, Alt f (r+1) s 0
def changeCount (f : Nat → Int) (r : Nat) : Prop :=
  atLeast f r ∧ ∀ q, atLeast f q → q ≤ r
theorem count_unique (f : Nat → Int) (r q : Nat)
    (hr : changeCount f r) (hq : changeCount f q) : r = q :=
  Nat.le_antisymm (hq.2 r hr.1) (hr.2 q hq.1)
theorem count_exists (f : Nat → Int) (n : Nat) (hb : ∀ r, atLeast f r → r ≤ n) :
    ∃ r, changeCount f r := by
  induction n with
  | zero => exact ⟨0, Or.inl rfl, hb⟩
  | succ n ih =>
    by_cases h : atLeast f (n+1)
    · exact ⟨n+1, h, hb⟩
    · apply ih
      intro r hr
      have hl := hb _ hr
      have he : r ≠ n+1 := by intro he; exact h (he ▸ hr)
      omega
theorem match_bound (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (k : Nat) (ha : ∀ i, i < k → m g i = m h i)
    (r : Nat) (hr : atLeast (matchDiff g h) r) : r ≤ g.sum/2-k := by
  rcases hr with rfl | ⟨s, h₁⟩
  · exact Nat.zero_le _
  have h₂ := alt_span (discrepancy_interval g h hg hh he k ha) _ _ _ h₁
  omega
theorem changes_transfer (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (r : Nat) (hr : atLeast (drawDiff g h) r) :
    atLeast (matchDiff g h) r := by
  rcases hr with rfl | ⟨s, h₁⟩
  · exact Or.inl rfl
  · exact Or.inr (variation_counts g h hg hh he _ s h₁)
theorem variation_bound (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) :
    ∃ r q, changeCount (drawDiff g h) r ∧ changeCount (matchDiff g h) q ∧
      r ≤ q ∧ q ≤ g.sum/2 := by
  have hb : ∀ q, atLeast (matchDiff g h) q → q ≤ g.sum/2 :=
    match_bound g h hg hh he 0 (fun i hi => by omega)
  obtain ⟨q, hq⟩ := count_exists _ _ hb
  have hd (r : Nat) (hr : atLeast (drawDiff g h) r) : r ≤ q :=
    hq.2 r (changes_transfer g h hg hh he r hr)
  obtain ⟨r, hr⟩ := count_exists _ _ hd
  exact ⟨r, q, hr, hq, hd _ hr.1, hb _ hq.1⟩
theorem cross_count (g h : List Nat) (he : g.sum = h.sum) (hn : 0 < g.sum) (r : Nat) :
    changeCount (cross g h) r ↔ changeCount (drawDiff g h) r := by
  simp only [changeCount, atLeast, cross_alt g h he hn]
theorem probability_bound (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (hn : 0 < g.sum) :
    ∃ r q, changeCount (cross g h) r ∧ changeCount (drawDiff g h) r ∧
      changeCount (matchDiff g h) q ∧ r ≤ q ∧ q ≤ g.sum/2 := by
  obtain ⟨r, q, hr, hq, hle, hb⟩ := variation_bound g h hg hh he
  exact ⟨r, q, (cross_count g h he hn _).mpr hr, hr, hq, hle, hb⟩
theorem first_discrepancy (g h : List Nat) (hg : admissible g) (hh : admissible h)
    (he : g.sum = h.sum) (hn : 0 < g.sum) (k : Nat)
    (ha : ∀ i, i < k → m g i = m h i) (hk : m g k ≠ m h k) :
    k ≤ g.sum/2 ∧ ∃ r q, changeCount (cross g h) r ∧ changeCount (drawDiff g h) r ∧
      changeCount (matchDiff g h) q ∧ r ≤ q ∧ q ≤ g.sum/2-k ∧ r ≤ g.sum/2-k := by
  have hne : matchDiff g h k ≠ 0 := by unfold matchDiff; omega
  have hle := (discrepancy_interval g h hg hh he k ha k hne).2
  obtain ⟨r, q, hc, hr, hq, hrq, _⟩ := probability_bound g h hg hh he hn
  have hb := match_bound g h hg hh he k ha q hq.1
  exact ⟨hle, r, q, hc, hr, hq, hrq, hb, Nat.le_trans hrq hb⟩
end Coupon.GraphVariation
namespace Coupon.Deletion
variable {α : Type}
def block (heads : List α) (tails : List (List α)) : List (List α) :=
  heads.flatMap fun a => tails.map (List.cons a)
def words (A : List α) : Nat → List (List α)
  | 0 => [[]]
  | s+1 => block A (words A s)
theorem mem_words (A : List α) (s : Nat) (w : List α) :
    w ∈ words A s ↔ w.length = s ∧ w ⊆ A := by
  induction s generalizing w with
  | zero => cases w <;> simp [words]
  | succ s ih =>
    cases w with
    | nil => simp [words, block]
    | cons x w =>
      simp [words, block, ih, List.cons_subset]
      grind
theorem block_nodup {P : List α} {W : List (List α)}
    (hp : P.Nodup) (hw : W.Nodup) : (block P W).Nodup := by
  induction P with
  | nil => simp [block]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hp
    change (W.map (List.cons x) ++ block xs W).Nodup
    refine List.nodup_append.mpr ⟨?_, ih hxs, ?_⟩
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact hw.imp (by simp)
    · intro a ha b hb he
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, t⟩ := List.mem_flatMap.mp hb
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp t
      cases he
      exact hx hy
theorem words_nodup {A : List α} (h : A.Nodup) (s : Nat) : (words A s).Nodup := by
  induction s with
  | zero => simp [words]
  | succ s ih => exact block_nodup h ih
def count (A : List α) (ok : List α → Bool) (s : Nat) : Nat :=
  (words A s).countP ok
def SupportOnly (ok : List α → Bool) : Prop :=
  ∀ u v : List α, (∀ a, a ∈ u ↔ a ∈ v) → ok u = ok v
def cuts : List α → List (List α)
  | [] => []
  | a :: w => w :: (cuts w).map (List.cons a)
theorem cuts_length (w : List α) : (cuts w).length = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [cuts, ih]
theorem saved (ok : List α → Bool) (h : SupportOnly ok) (w : List α) (good : ok w) :
    ∃ R : List α, R.Nodup ∧ R ⊆ w ∧ w.length ≤ R.length + (cuts w).countP ok := by
  induction w generalizing ok with
  | nil => exact ⟨[], by simp⟩
  | cons a w ih =>
    have fixed : SupportOnly (ok ∘ List.cons a) := by
      intro u v huv
      apply h
      intro b
      simp only [List.mem_cons, huv b]
    obtain ⟨R, hr, sub, bound⟩ := ih _ fixed good
    rw [cuts, List.countP_cons, List.countP_map, List.length_cons]
    by_cases ha : a ∈ w
    · have gw : ok w = true := by
        rw [h w (a :: w) (by intro b; simp only [List.mem_cons]; grind)]
        exact good
      refine ⟨R, hr, List.subset_cons_of_subset a sub, ?_⟩
      rw [ite_eq_left gw]
      omega
    · have ar : a ∉ R := fun hm => ha (sub hm)
      exact ⟨a :: R, List.nodup_cons.mpr ⟨ar, hr⟩, List.cons_subset_cons a sub,
        by rw [List.length_cons]; omega⟩
def sameSupport [DecidableEq α] (w v : List α) : Bool :=
  w.all (fun a => v.contains a) && v.all (fun a => w.contains a)
theorem sameSupport_iff [DecidableEq α] (w v : List α) :
    sameSupport w v = true ↔ ∀ a, a ∈ w ↔ a ∈ v := by
  simp only [sameSupport, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  exact ⟨fun ⟨f,g⟩ a => ⟨f a, g a⟩, fun h => ⟨fun a => (h a).mp, fun a => (h a).mpr⟩⟩
theorem preserving [DecidableEq α] (w A : List α) (sub : w ⊆ A) :
    w.length - A.length ≤ (cuts w).countP (sameSupport w) := by
  have stable : SupportOnly (sameSupport w) := by
    intro u v h
    rw [Bool.eq_iff_iff, sameSupport_iff, sameSupport_iff]
    simp only [h]
  obtain ⟨R, hr, rw', bound⟩ := saved (sameSupport w) stable w
    ((sameSupport_iff w w).mpr (fun _ => Iff.rfl))
  have size := hr.length_le_of_subset (rw'.trans sub)
  omega
theorem saved_total (ok : List α → Bool) (k : Nat) (W : List (List α))
    (h : ∀ w ∈ W, ok w → k ≤ (cuts w).countP ok) :
    k * W.countP ok ≤ (W.flatMap cuts).countP ok := by
  induction W with
  | nil => simp
  | cons w W ih =>
    have rest := ih (fun v hv => h v (by simp [hv]))
    rw [List.countP_cons, List.flatMap_cons, List.countP_append, Nat.mul_add]
    split
    · next hw => have := h w (by simp) hw; rw [Nat.mul_one]; omega
    · rw [Nat.mul_zero]; omega
theorem head_split (a : α) (ok : List α → Bool) (W : List (List α)) :
    ((W.map (List.cons a)).flatMap cuts).countP ok =
      W.countP ok + (W.flatMap cuts).countP (ok ∘ List.cons a) := by
  induction W with
  | nil => simp
  | cons w W ih =>
    simp only [List.map_cons, List.flatMap_cons, List.countP_append, cuts,
      List.countP_cons, List.countP_map, ih]
    omega
theorem reinsertion (A : List α) (ok : List α → Bool) (s : Nat) :
    ((words A s).flatMap cuts).countP ok = s * A.length * count A ok (s-1) := by
  induction s generalizing ok with
  | zero => simp [words, cuts]
  | succ s ih =>
    have blocks (P : List α) :
        ((block P (words A s)).flatMap cuts).countP ok =
        P.length * count A ok s +
          s * A.length * (block P (words A (s-1))).countP ok := by
      induction P with
      | nil => simp [block]
      | cons a P ip =>
        unfold block at *
        simp only [List.flatMap_cons, List.flatMap_append, List.countP_append,
          head_split, List.countP_map, ih, ip, List.length_cons]
        unfold count
        grind only
    rw [words, blocks, Nat.succ_sub_one]
    cases s with
    | zero => simp
    | succ s =>
      rw [Nat.succ_sub_one]
      change A.length * count A ok (s+1) + (s+1) * A.length * count A ok (s+1) = _
      grind only
theorem deletion (A : List α) (ok : List α → Bool) (h : SupportOnly ok) (s : Nat) :
    (s - A.length) * count A ok s ≤ s * A.length * count A ok (s-1) := by
  rw [← reinsertion]
  apply saved_total
  intro w hw good
  obtain ⟨len, sub⟩ := (mem_words A s w).mp hw
  obtain ⟨R, hr, rw', bound⟩ := saved ok h w good
  have size := hr.length_le_of_subset (rw'.trans sub)
  omega
def covers [DecidableEq α] (clauses : List (List α)) (w : List α) : Bool :=
  clauses.all fun C => C.any fun a => w.contains a
theorem covers_iff [DecidableEq α] (clauses : List (List α)) (w : List α) :
    covers clauses w = true ↔ ∀ C ∈ clauses, ∃ a ∈ C, a ∈ w := by
  simp [covers, List.all_eq_true, List.any_eq_true]
theorem covers_support [DecidableEq α] (clauses : List (List α)) :
    SupportOnly (covers clauses) := by
  intro u v h
  rw [Bool.eq_iff_iff, covers_iff, covers_iff]
  simp only [h]
def falling (d : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => d * falling (d-1) k
theorem falling_split (d a b : Nat) :
    falling d (a+b) = falling d a * falling (d-a) b := by
  induction a generalizing d with
  | zero => simp [falling]
  | succ a ih =>
    rw [Nat.succ_add, falling, ih, falling, Nat.mul_assoc]
    rw [show d-1-a = d-(a+1) by omega]
theorem falling_factorial {k d : Nat} (h : k ≤ d) :
    falling d k * falling (d-k) (d-k) = falling d d := by
  rw [← falling_split, Nat.add_sub_of_le h]
theorem deletion_product (A : List α) (ok : List α → Bool) (h : SupportOnly ok)
    (d r : Nat) :
    falling (d - A.length) r * count A ok d ≤
      falling d r * A.length ^ r * count A ok (d-r) := by
  induction r generalizing d with
  | zero => simp [falling]
  | succ r ih =>
    rw [falling, falling, Nat.pow_succ]
    have hstep := deletion A ok h d
    have hprod := ih (d-1)
    rw [show d - 1 - A.length = d - A.length - 1 by omega,
      show d-1-r = d-(r+1) by omega] at hprod
    calc
      _ = falling (d - A.length - 1) r * ((d - A.length) * count A ok d) := by ac_rfl
      _ ≤ falling (d - A.length - 1) r * (d * A.length * count A ok (d-1)) :=
        Nat.mul_le_mul_left _ hstep
      _ = d * A.length * (falling (d - A.length - 1) r * count A ok (d-1)) := by ac_rfl
      _ ≤ d * A.length * (falling (d-1) r * A.length ^ r * count A ok (d-(r+1))) :=
        Nat.mul_le_mul_left _ hprod
      _ = _ := by ac_rfl
theorem power_lower {z d r : Nat} (h : z ≤ d-r) : z^r ≤ falling d r := by
  induction r generalizing d with
  | zero => simp [falling]
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_comm, falling]
    exact Nat.mul_le_mul (by omega) (ih (by omega))
theorem deletion_power (A : List α) (ok : List α → Bool) (h : SupportOnly ok)
    {d₀ d L r : Nat} (hd : d₀ ≤ d) (hr : r ≤ 2*L) :
    (d₀ - 2*L - A.length)^r * count A ok d ≤
      falling d r * A.length ^ r * count A ok (d-r) := by
  apply Nat.le_trans _ (deletion_product A ok h d r)
  exact Nat.mul_le_mul_right _ (power_lower (by omega))
theorem cover_deletion [DecidableEq α] (A : List α) (clauses : List (List α))
    (s : Nat) :
    (s - A.length) * count A (covers clauses) s ≤
      s * A.length * count A (covers clauses) (s-1) :=
  deletion A _ (covers_support clauses) s
def sumTo (L : Nat) (f : Nat → Nat) : Nat :=
  match L with
  | 0 => 0
  | i+1 => sumTo i f + f (i+1)
theorem sum_mono (L : Nat) (f g : Nat → Nat)
    (h : ∀ i, 1 ≤ i → i ≤ L → f i ≤ g i) :
    sumTo L f ≤ sumTo L g := by
  induction L with
  | zero => exact Nat.le_refl _
  | succ L ih =>
    exact Nat.add_le_add (ih (fun i hi hi' => h i hi (by omega)))
      (h (L+1) (by omega) (Nat.le_refl _))
theorem mul_sum (a L : Nat) (f : Nat → Nat) :
    a * sumTo L f = sumTo L (fun i => a * f i) := by
  induction L with
  | zero => simp [sumTo]
  | succ L ih => rw [sumTo, Nat.mul_add, ih]; rfl
theorem sum_mul (L : Nat) (f : Nat → Nat) (a : Nat) :
    sumTo L f * a = sumTo L (fun i => f i * a) := by
  induction L with
  | zero => simp [sumTo]
  | succ L ih => rw [sumTo, Nat.add_mul, ih]; rfl
def scaledTerm (L N z i : Nat) : Nat :=
  falling L (L-i) * N^(L-i) * z^i
def insertTerm (L d : Nat) (D : Nat → Nat) (a b : Nat) : Nat :=
  falling L (L-a) * falling L (L-b) * falling d (a+b) * D (d-(a+b))
theorem insert_bound (A : List α) (ok : List α → Bool) (h : SupportOnly ok)
    {d₀ d L a b : Nat} (hd : d₀ ≤ d) (ha : a ≤ L) (hb : b ≤ L) :
    scaledTerm L A.length (d₀-2*L-A.length) a *
      scaledTerm L A.length (d₀-2*L-A.length) b * count A ok d ≤
      A.length^(2*L) * insertTerm L d (count A ok) a b := by
  have step := deletion_power A ok h hd (L := L) (r := a+b) (by omega)
  have powers : A.length^(L-a) * A.length^(L-b) * A.length^(a+b) = A.length^(2*L) := by
    rw [← Nat.pow_add, ← Nat.pow_add, show L-a+(L-b)+(a+b) = 2*L by omega]
  unfold scaledTerm insertTerm
  let t := falling L (L-a) * falling L (L-b) * A.length^(L-a) * A.length^(L-b)
  calc
    _ = t * ((d₀-2*L-A.length)^(a+b) * count A ok d) := by
      unfold t
      rw [Nat.pow_add]
      ac_rfl
    _ ≤ t * (falling d (a+b) * A.length^(a+b) * count A ok (d-(a+b))) :=
      Nat.mul_le_mul_left _ step
    _ = _ := by unfold t; rw [← powers]; ac_rfl
theorem truncated_square (A : List α) (ok : List α → Bool) (h : SupportOnly ok)
    {d₀ d : Nat} (hd : d₀ ≤ d) (L : Nat) :
    (sumTo L (scaledTerm L A.length (d₀-2*L-A.length)))^2 * count A ok d ≤
      A.length^(2*L) * sumTo L (fun a => sumTo L (insertTerm L d (count A ok) a)) := by
  rw [Nat.pow_two, sum_mul, sum_mul, mul_sum]
  apply sum_mono
  intro a _ ha
  rw [mul_sum, sum_mul, mul_sum]
  apply sum_mono
  intro b _ hb
  exact insert_bound A ok h hd ha hb
def extend (A : List α) : List (Option α) := none :: A.map some
theorem extend_nodup {A : List α} (h : A.Nodup) : (extend A).Nodup := by
  refine List.nodup_cons.mpr ⟨by simp, ?_⟩
  unfold List.Nodup
  rw [List.pairwise_map]
  exact h.imp (by simp)
def multiplicity : List (Option α) → Nat
  | [] => 0
  | none :: w => multiplicity w + 1
  | some _ :: w => multiplicity w
def strip : List (Option α) → List α
  | [] => []
  | none :: w => strip w
  | some a :: w => a :: strip w
def exactly (i : Nat) (ok : List α → Bool) (w : List (Option α)) : Bool :=
  (multiplicity w == i) && ok (strip w)
def required (ok : List α → Bool) (w : List (Option α)) : Bool :=
  decide (0 < multiplicity w) && ok (strip w)
def fac (i : Nat) := falling i i
theorem fac_succ (i : Nat) : fac (i+1) = (i+1) * fac i := by
  simp [fac, falling]
theorem quotient_factor {i L : Nat} (h : i ≤ L) :
    falling L (L-i) * fac i = fac L := by
  have e := falling_factorial (Nat.sub_le L i)
  rw [Nat.sub_sub_self h] at e
  exact e
theorem scaled_factor {i L : Nat} (h : i ≤ L) (N z : Nat) :
    scaledTerm L N z i * fac i = fac L * N^(L-i) * z^i := by
  unfold scaledTerm
  rw [← quotient_factor h]
  ac_rfl
theorem falling_zero {n k : Nat} (h : n < k) : falling n k = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [falling]
    cases n with
    | zero => simp
    | succ n => rw [ih (by omega), Nat.mul_zero]
theorem falling_head (n k : Nat) :
    (k+1) * falling n k + falling n (k+1) = falling (n+1) (k+1) := by
  rw [falling_split n k 1]
  simp only [falling, Nat.succ_sub_one, Nat.mul_one]
  by_cases h : k ≤ n
  · rw [Nat.mul_comm (falling n k), ← Nat.add_mul, show k+1+(n-k) = n+1 by omega]
  · rw [falling_zero (show n < k by omega)]
    simp
theorem marked_fresh (A : List α) (ok : List α → Bool) (n k : Nat) :
    fac k * count (extend A) (exactly k ok) n =
      falling n k * count A ok (n-k) := by
  induction n generalizing k ok with
  | zero =>
    cases k with
    | zero => simp [count, words, exactly, strip, multiplicity, fac, falling]
    | succ k => simp [count, words, exactly, multiplicity, falling]
  | succ n ih =>
    have old (P : List α) (j : Nat) :
        fac j * (block (P.map some) (words (extend A) n)).countP (exactly j ok) =
        falling n j * (block P (words A (n-j))).countP ok := by
      induction P with
      | nil => simp [block]
      | cons a P ip =>
        have t := ih (ok ∘ List.cons a) j
        change fac j * ((words (extend A) n).map (List.cons (some a)) ++
          block (P.map some) (words (extend A) n)).countP (exactly j ok) = _
        rw [List.countP_append, Nat.mul_add, ip, List.countP_map]
        change fac j * count (extend A) (exactly j (ok ∘ List.cons a)) n + _ =
          falling n j * ((words A (n-j)).map (List.cons a) ++
            block P (words A (n-j))).countP ok
        rw [t, List.countP_append, List.countP_map, Nat.mul_add]
        rfl
    change fac k * ((words (extend A) n).map (List.cons none) ++
      block (A.map some) (words (extend A) n)).countP (exactly k ok) = _
    rw [List.countP_append, Nat.mul_add, old, List.countP_map]
    cases k with
    | zero =>
      have e : exactly 0 ok ∘ List.cons none = fun _ => false := by
        funext w
        simp [exactly, multiplicity]
      rw [e, List.countP_false]
      simp [Function.const, falling, count, words]
    | succ k =>
      have e : exactly (k+1) ok ∘ List.cons none = exactly k ok := by
        funext w
        simp [exactly, multiplicity, strip]
      rw [e, fac_succ, Nat.mul_assoc, ← count, ih, Nat.succ_sub_succ_eq_sub, ← falling_head]
      change _ + falling n (k+1) * count A ok (n-(k+1)+1) = _
      by_cases h : k+1 ≤ n
      · rw [show n-(k+1)+1 = n-k by omega, ← Nat.mul_assoc, ← Nat.add_mul]
      · rw [falling_zero (by omega : n < k+1)]
        simp [Nat.mul_assoc]
theorem marked_pair (A : List α) (ok : List α → Bool) (d a b : Nat) :
    fac a * fac b * count (extend (extend A)) (exactly a (exactly b ok)) d =
      falling d (a+b) * count A ok (d-(a+b)) := by
  rw [Nat.mul_comm (fac a), Nat.mul_assoc, marked_fresh, Nat.mul_left_comm,
    marked_fresh, falling_split, Nat.sub_sub, Nat.mul_assoc]
theorem insert_eq (A : List α) (ok : List α → Bool) (d : Nat)
    {L a b : Nat} (ha : a ≤ L) (hb : b ≤ L) :
    insertTerm L d (count A ok) a b =
      (fac L)^2 * count (extend (extend A)) (exactly a (exactly b ok)) d := by
  unfold insertTerm
  rw [Nat.mul_assoc, ← marked_pair]
  calc
    _ = (falling L (L-a) * fac a) * (falling L (L-b) * fac b) *
        count (extend (extend A)) (exactly a (exactly b ok)) d := by ac_rfl
    _ = _ := by rw [quotient_factor ha, quotient_factor hb, Nat.pow_two]
theorem sum_add (L : Nat) (f g : Nat → Nat) :
    sumTo L (fun i => f i + g i) = sumTo L f + sumTo L g := by
  induction L with
  | zero => simp [sumTo]
  | succ L ih => simp only [sumTo, ih]; omega
theorem single_point (L k : Nat) (t : Bool) :
    sumTo L (fun i => if k = i ∧ t then 1 else 0) =
      if 0 < k ∧ k ≤ L ∧ t then 1 else 0 := by
  induction L with
  | zero => rw [sumTo]; grind
  | succ L ih =>
    rw [sumTo, ih]
    grind
theorem count_truncated (W : List (List (Option α))) (ok : List α → Bool) (L : Nat) :
    sumTo L (fun i => W.countP (exactly i ok)) ≤ W.countP (required ok) := by
  induction W with
  | nil => induction L <;> simp_all [sumTo]
  | cons w W ih =>
    have e (i : Nat) : (w :: W).countP (exactly i ok) =
        W.countP (exactly i ok) + if multiplicity w = i ∧ ok (strip w) then 1 else 0 := by
      rw [List.countP_cons]
      simp [exactly]
    simp only [e]
    rw [sum_add, single_point, List.countP_cons]
    apply Nat.add_le_add ih
    simp only [required, Bool.and_eq_true, decide_eq_true_eq]
    grind
theorem count_exact (W : List (List (Option α))) (a : Nat) (ok : List α → Bool) :
    W.countP (exactly a ok) =
      ((W.filter (fun w => multiplicity w == a)).map strip).countP ok := by
  rw [List.countP_map, List.countP_filter]
  simp only [Bool.and_comm]
  rfl
theorem pair_truncated (W : List (List (Option (Option α)))) (ok : List α → Bool)
    (L : Nat) :
    sumTo L (fun a => sumTo L (fun b => W.countP (exactly a (exactly b ok)))) ≤
      W.countP (required (required ok)) := by
  apply Nat.le_trans _ (count_truncated W (required ok) L)
  apply sum_mono
  intro a _ _
  simp only [count_exact W a]
  exact count_truncated _ ok L
theorem two_required (A : List α) (ok : List α → Bool) (h : SupportOnly ok)
    {d₀ d : Nat} (hd : d₀ ≤ d) (L : Nat) :
    (sumTo L (scaledTerm L A.length (d₀-2*L-A.length)))^2 * count A ok d ≤
      (fac L * A.length^L)^2 * count (extend (extend A)) (required (required ok)) d := by
  apply Nat.le_trans (truncated_square A ok h hd L)
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm L 2, Nat.mul_comm (fac L ^ 2), Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (pair_truncated (words (extend (extend A)) d) ok L))
  rw [mul_sum]
  apply sum_mono
  intro a _ ha
  rw [mul_sum]
  apply sum_mono
  intro b _ hb
  exact Nat.le_of_eq (insert_eq A ok d ha hb)
theorem mem_strip (w : List (Option α)) (a : α) : a ∈ strip w ↔ some a ∈ w := by
  induction w with
  | nil => simp [strip]
  | cons x w ih => cases x <;> simp [strip, ih]
theorem fresh_present (w : List (Option α)) : 0 < multiplicity w ↔ none ∈ w := by
  induction w with
  | nil => simp [multiplicity]
  | cons x w ih => cases x <;> simp [multiplicity, ih]
theorem required_pair_iff [DecidableEq α] (clauses : List (List α))
    (w : List (Option (Option α))) :
    required (required (covers clauses)) w = true ↔
      none ∈ w ∧ some none ∈ w ∧ ∀ C ∈ clauses, ∃ a ∈ C, some (some a) ∈ w := by
  simp only [required, Bool.and_eq_true, decide_eq_true_eq, fresh_present, covers_iff, mem_strip]
theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [fac_succ]
    exact Nat.mul_pos (Nat.succ_pos n) ih
theorem scale_pos {N : Nat} (hn : 0 < N) (L : Nat) : 0 < (fac L * N^L)^2 :=
  Nat.pow_pos (Nat.mul_pos (fac_pos L) (Nat.pow_pos hn))
theorem cover_two_required [DecidableEq α] (A : List α) (clauses : List (List α))
    {d₀ d : Nat} (hd : d₀ ≤ d) (L : Nat) :
    (sumTo L (scaledTerm L A.length (d₀-2*L-A.length)))^2 * count A (covers clauses) d ≤
      (fac L * A.length^L)^2 *
        count (extend (extend A)) (required (required (covers clauses))) d :=
  two_required A _ (covers_support clauses) hd L
end Coupon.Deletion
namespace Coupon.WordBridgeTest
open WordSeries Unions Real
noncomputable section
theorem factorial_eq (k : ℕ) : GraphVariation.factorial k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => rw [GraphVariation.factorial, Nat.factorial_succ, ih]
theorem stirling_eq (d k : ℕ) :
    GraphVariation.stirling d k = WordSeries.stirling d k := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    cases k with
    | zero => rfl
    | succ k => rw [GraphVariation.stirling, WordSeries.stirling, ih, ih]
theorem count_law (g : List ℕ) (hg : admissible g) :
    CountLaw g.sum (g.sum/2) (GraphVariation.m g) (successes g) := by
  intro d
  rw [GraphVariation.count_formula g hg d]
  simp only [factorial_eq, stirling_eq]
theorem graph_series (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum) (t : ℝ) :
    HasSum (fun d : ℕ => (g.sum:ℝ)^d *
      ((successes g d:ℝ) / GraphVariation.denominator g d) * t^d / d.factorial)
      (Q g.sum (g.sum/2) (GraphVariation.m g) (exp t - 1)) := by
  refine (probability_hasSum hn (count_law g hg) t).congr_fun ?_
  intro d
  rw [(GraphVariation.space g d).2, Nat.cast_pow, probability]
def good (g : List ℕ) : List (List ℕ) := by
  classical
  let A := List.range g.sum
  exact (Words.subsets A).filter (fun M =>
    decide (Words.covered (left g) (right g) (Words.seen (Words.complement A M))))
theorem good_mem (g M : List ℕ) : M ∈ good g ↔
    M.Sublist (List.range g.sum) ∧ Words.matching (left g) (right g) M := by
  simp only [good, List.mem_filter, Words.mem_subsets, decide_eq_true_eq,
    Words.covered_complement (left_mem g) (right_mem g)]
theorem good_nodup (g : List ℕ) : (good g).Nodup :=
  (Words.nodup_subsets List.nodup_range).filter _
theorem hist_good (g : List ℕ) (j : ℕ) : hist (good g) j = GraphVariation.m g j := by
  classical
  unfold hist good GraphVariation.m Words.matchings Words.count
  rw [List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro M _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq,
    Words.covered_complement (left_mem g) (right_mem g)]
theorem full_event (g : List ℕ) (p : ℝ) :
    event p (List.range g.sum) (Words.subsets (List.range g.sum)) = 1 :=
  event_total Words.subsets rfl (fun _ _ => rfl)
    (fun A M => (Words.mem_subsets A M).mp) _ List.nodup_range p
theorem graph_retention (g : List ℕ) (hg : admissible g) (t : ℝ) (ht : 0 ≤ t) :
    let p := 1-exp (-t)
    0 ≤ p ∧ p ≤ 1 ∧
    event p (List.range g.sum) (good g) =
      exp (-(g.sum:ℝ)*t) * Q g.sum (g.sum/2) (GraphVariation.m g) (exp t - 1) := by
  refine ⟨(keep_range ht).1, (keep_range ht).2, ?_⟩
  have e := event_formula (List.range g.sum) (good g)
    (fun M hM => Words.picked_sublist List.nodup_range ((good_mem g M).mp hM).1)
    (hist_good g) (GraphVariation.cutoff g hg) (by rw [List.length_range]; omega) t
  rw [List.length_range] at e
  exact e
def wt (g : List ℕ) (y : ℝ) (w : List Bool) : ℝ := by
  classical
  exact if ok g w then y^(w.count false) else 0
theorem count_bits (w : List Bool) : w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp <;> omega
open scoped Classical in
theorem wt_mask (g : List ℕ) (y : ℝ) (M : List ℕ)
    (hm : M ∈ Words.subsets (List.range g.sum)) :
    wt g y (Words.mask (List.range g.sum) M) =
      (if Words.covered (left g) (right g)
        (Words.seen (Words.complement (List.range g.sum) M)) then y^(g.sum-M.length) else 0) := by
  classical
  have z : (Words.mask (List.range g.sum) M).count true = M.length :=
    Words.mask_size _ M List.nodup_range ((Words.mem_subsets _ _).mp hm)
  have e := count_bits (Words.mask (List.range g.sum) M)
  rw [z, Words.mask_length, List.length_range] at e
  simp only [wt, mask_ok, Words.covered_complement (left_mem g) (right_mem g),
    ← Nat.sub_eq_of_eq_add e.symm]
theorem Q_masks (g : List ℕ) (hg : admissible g) (y : ℝ) :
    Q g.sum (g.sum/2) (GraphVariation.m g) y =
      ((CycleCount.words g.sum).map (wt g y)).sum := by
  classical
  have e := Words.masks_enum (List.range g.sum) List.nodup_range
  rw [List.length_range] at e
  rw [Q_by_support _ (good g) (hist_good g) (GraphVariation.cutoff g hg),
    ← e, List.map_map]
  have z := List.map_congr_left (l := Words.subsets (List.range g.sum)) (wt_mask g y)
  change _ = ((Words.subsets (List.range g.sum)).map
      (fun M => wt g y (Words.mask (List.range g.sum) M))).sum
  rw [z, List.sum_map_ite, List.sum_map_zero, add_zero]
  rfl
theorem same_valid (a b : Bool) (w : List Bool) :
    CycleCount.valid a b w = LogSwitch.valid a b w := by
  induction w generalizing a with
  | nil => rfl
  | cons c w ih => rw [CycleCount.valid, LogSwitch.valid, ih]
theorem same_cyclic (w : List Bool) :
    CycleCount.cyclic w = LogSwitch.cyclic w := by
  cases w with
  | nil => rfl
  | cons b w => exact same_valid b b w
theorem same_words (n : ℕ) :
    CycleCount.words n = LogSwitch.words n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [CycleCount.words, LogSwitch.words, ih]
theorem wt_append (g : List ℕ) (y : ℝ) (u v : List Bool) :
    wt (u.length::g) y (u++v) =
      LogSwitch.cyclicWeight y u * wt g y v := by
  classical
  simp only [wt, ok, List.length_append, Nat.le_add_right, true_and, List.take_left,
    List.drop_left, List.count_append, pow_add, same_cyclic, LogSwitch.cyclicWeight]
  by_cases e : ok g v <;> cases h : LogSwitch.cyclic u <;> simp [e]
theorem map_block (b : Bool) (P R : List (List Bool)) :
    block (P.map (b :: ·)) R = (block P R).map (b :: ·) := by
  simp [block, List.flatMap_map, List.map_flatMap, Function.comp_def]
theorem words_block (n m : ℕ) :
    CycleCount.words (n+m) = block (CycleCount.words n) (CycleCount.words m) := by
  induction n with
  | zero => simp [CycleCount.words, block]
  | succ n ih =>
    rw [Nat.succ_add, CycleCount.words, ih, CycleCount.words]
    have app (P R S : List (List Bool)) : block (P++R) S = block P S ++ block R S := by
      simp [block]
    rw [app, map_block, map_block]
theorem block_sum (g : List ℕ) (y : ℝ) (n : ℕ) (P R : List (List Bool))
    (size : ∀ u ∈ P, u.length = n) :
    ((block P R).map (wt (n::g) y)).sum =
      (P.map (LogSwitch.cyclicWeight y)).sum * (R.map (wt g y)).sum := by
  induction P with
  | nil => simp [block]
  | cons u P ih =>
    have e : block (u::P) R = R.map (u ++ ·) ++ block P R := by rfl
    have z : wt (n::g) y ∘ (u ++ ·) =
        fun v => LogSwitch.cyclicWeight y u * wt g y v := by
      rw [← size u (by simp)]
      funext v
      exact wt_append g y u v
    rw [e, List.map_append, List.sum_append, List.map_map, z,
      List.sum_map_mul_left, ih (fun w hw => size w (by simp [hw])),
      List.map_cons, List.sum_cons, add_mul]
theorem masks_product (g : List ℕ) (hg : admissible g) (y : ℝ) :
    ((CycleCount.words g.sum).map (wt g y)).sum = LogSwitch.coverProduct y g := by
  induction g with
  | nil => simp [CycleCount.words, wt, ok, LogSwitch.coverProduct]
  | cons n g ih =>
    have hn := (hg n (by simp)).2
    have htail : admissible g := fun i hi => hg i (by simp [hi])
    rw [List.sum_cons, words_block, block_sum _ _ _ _ _
      (fun u hu => (CycleCount.mem_words _ _).mp hu), same_words n, ih htail]
    cases n with
    | zero => omega
    | succ n =>
      rw [← LogSwitch.cycle_sum]
      simp [LogSwitch.coverProduct]
theorem Q_product (g : List ℕ) (hg : admissible g) (y : ℝ) :
    Q g.sum (g.sum/2) (GraphVariation.m g) y = LogSwitch.coverProduct y g :=
  (Q_masks g hg y).trans (masks_product g hg y)
theorem union_product (g h : List ℕ) (hg : admissible g) (hh : admissible h) (y : ℝ) :
    Q (g++h).sum ((g++h).sum/2) (GraphVariation.m (g++h)) y =
      Q g.sum (g.sum/2) (GraphVariation.m g) y * Q h.sum (h.sum/2) (GraphVariation.m h) y := by
  have both : admissible (g++h) := by
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact hg i h
    · exact hh i h
  rw [Q_product _ both, Q_product _ hg, Q_product _ hh]
  simp [LogSwitch.coverProduct]
theorem graph_series_product (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum) (t : ℝ) :
    HasSum (fun d : ℕ => (g.sum:ℝ)^d *
      ((successes g d:ℝ) / GraphVariation.denominator g d) * t^d / d.factorial)
      (LogSwitch.coverProduct (exp t - 1) g) := by
  rw [← Q_product g hg]
  exact graph_series g hg hn t
theorem graph_retention_product (g : List ℕ) (hg : admissible g) (t : ℝ) (ht : 0 ≤ t) :
    event (1-exp (-t)) (List.range g.sum) (good g) =
      exp (-(g.sum:ℝ)*t) * LogSwitch.coverProduct (exp t - 1) g := by
  rw [← Q_product g hg]
  exact (graph_retention g hg t ht).2.2
end
end Coupon.WordBridgeTest
namespace Coupon.SmallProbability
open Real LogSwitch Unions
noncomputable section
theorem log_step (x : ℝ) (hx : 0 < x) :
    1 ≤ (x + 1/2) * (log (x+1) - log x) := by
  have lo : 0 ≤ 1/(2*x+1) := by positivity
  have hi : 1/(2*x+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have b := Real.sum_range_le_log_div lo hi 1
  rw [show (1+1/(2*x+1))/(1-1/(2*x+1)) = (x+1)/x by
    rw [div_eq_iff (by linarith)]
    field_simp
    ring, Real.log_div (by positivity) hx.ne'] at b
  simp at b
  have h : 2/(2*x+1) ≤ log (x+1) - log x := by
    rw [div_eq_mul_inv]
    norm_num at b
    linarith
  have := (div_le_iff₀ (by positivity : 0 < 2*x+1)).mp h
  linarith
theorem factorial_bound (n : ℕ) (hn : 0 < n) :
    log (n.factorial : ℝ) ≤ 1 + ((n:ℝ)+1/2) * log n - n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.log_mul
      (by positivity) (by positivity)]
    linarith [log_step n (by exact_mod_cast hn)]
theorem poisson_mass (n : ℕ) (hn : 0 < n) :
    exp (-1) / √(n:ℝ) ≤ exp (-(n:ℝ)) * (n:ℝ)^n / n.factorial := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_exp, Real.log_sqrt h.le, Real.log_pow]
  linarith [factorial_bound n hn]
theorem power_sum (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) (hj : 1 ≤ j) :
    a^j+b^j ≤ (a+b)^j := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [pow_succ, pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (add_nonneg ha hb),
      show 0 ≤ a^j*b by positivity, show 0 ≤ b^j*a by positivity]
theorem pair_cap (g : List ℕ) (hg : admissible g) (a b : ℝ) :
    0 ≤ F a b g ∧ F a b g ≤ (a^2+b^2)^(g.sum/2) := by
  induction g with
  | nil => simp [F]
  | cons n g ih =>
    obtain ⟨h₀,h₁⟩ := hg n List.mem_cons_self
    have ht : admissible g := fun k hk => hg k (List.mem_cons_of_mem n hk)
    obtain ⟨lo,hi⟩ := ih ht
    have he : n = 2*(n/2) := by omega
    have hn : 0 ≤ a^n + b^n := by rw [he, pow_mul, pow_mul]; positivity
    have hb : a^n + b^n ≤ (a^2+b^2)^(n/2) := by
      have t := power_sum _ _ (sq_nonneg a) (sq_nonneg b) (n/2) (by omega)
      rw [← pow_mul, ← pow_mul, ← he] at t
      exact t
    rw [List.sum_cons, show (n+g.sum)/2=n/2+g.sum/2 by omega, pow_add]
    exact ⟨mul_nonneg hn lo, mul_le_mul hb hi lo (by positivity)⟩
theorem signed_counts :
    DrawExample.diff 83 = -4096 * (Nat.factorial 83 : ℤ) ∧
    DrawExample.diff 84 = 58060800 * (Nat.factorial 83 : ℤ) := by
  rw [DrawExample.real_output, DrawExample.real_output]
  set_option maxRecDepth 8000 in
  set_option maxHeartbeats 1500000 in
    decide +kernel
def prob (g : List ℕ) (d : ℕ) : ℝ := (successes g d:ℝ) / GraphVariation.denominator g d
theorem cap (g : List ℕ) (hg : admissible g) (t : ℝ) (ht : 0 < t) :
    exp (-(g.sum:ℝ)*t) * coverProduct (exp t-1) g ≤ (1-exp (-2*t))^(g.sum/2) := by
  have hy : 0 < exp t - 1 := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  rw [cover_eq_F hy]
  have h := (pair_cap g hg (U (exp t-1)) (V (exp t-1))).2
  apply (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans
  have hsum : U (exp t-1)^2 + V (exp t-1)^2 = exp (2*t) - 1 := by
    obtain ⟨s,p,_⟩ := root_relations hy
    rw [two_mul, Real.exp_add]
    nlinarith [congrArg (fun z : ℝ => z^2) s]
  have he := even_sum g hg
  have e : exp (-(g.sum:ℝ)*t) = exp (-2*t) ^ (g.sum/2) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    have hh : (g.sum:ℝ) = 2*((g.sum/2:ℕ):ℝ) := by exact_mod_cast (show g.sum=2*(g.sum/2) by omega)
    rw [hh]
    ring
  rw [hsum,e,← mul_pow,mul_sub,← Real.exp_add,show -2*t+2*t=0 by ring,Real.exp_zero,mul_one]
theorem single (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum)
    (d : ℕ) (t : ℝ) (ht : 0 < t) (hh : (g.sum:ℝ)*t=d) :
    exp (-(d:ℝ)) * (d:ℝ)^d / d.factorial * prob g d ≤ (1-exp (-2*t))^(g.sum/2) := by
  have S := WordBridgeTest.graph_series_product g hg hn t
  apply le_trans _ (cap g hg t ht)
  rw [neg_mul,hh]
  have single :
      (g.sum:ℝ)^d * prob g d * t^d / d.factorial ≤ coverProduct (exp t-1) g := by
    rw [← S.tsum_eq]
    apply S.summable.le_tsum d
    intro k _
    positivity
  have a := mul_le_mul_of_nonneg_left single (exp_pos (-(d:ℝ))).le
  convert a using 1
  rw [show (d:ℝ)^d = (g.sum:ℝ)^d*t^d by rw [← mul_pow,hh]]
  ring
theorem compact_cap (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum)
    (d : ℕ) (hd : 0 < d) (b : ℝ) (hdn : (d:ℝ) ≤ b * g.sum) :
    exp (-1) / √(d:ℝ) * prob g d ≤ exp (-(exp (-2*b)/2) * g.sum) := by
  have hp : 0 ≤ prob g d := by unfold prob; positivity
  have h : (0:ℝ) < g.sum := by exact_mod_cast hn
  let t := (d:ℝ)/g.sum
  have ht : 0 < t := by unfold t; positivity
  have hb' : t ≤ b := (div_le_iff₀ h).mpr hdn
  have hh : (g.sum:ℝ)*t=d := mul_div_cancel₀ _ h.ne'
  apply (mul_le_mul_of_nonneg_right (poisson_mass d hd) hp).trans
  apply (single g hg hn d t ht hh).trans
  have he := even_sum g hg
  have he' : (g.sum:ℝ) = 2*((g.sum/2:ℕ):ℝ) := by
    exact_mod_cast (show g.sum=2*(g.sum/2) by omega)
  rw [show -(exp (-2*b)/2) * g.sum = ((g.sum/2:ℕ):ℝ) * -exp (-2*b) by rw [he']; ring,
      Real.exp_natCast_mul]
  apply pow_le_pow_left₀ (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))
  linarith [exp_le_exp.mpr (show -2*b ≤ -2*t by linarith), Real.add_one_le_exp (-exp (-2*b))]
theorem exponential (b : ℝ) (hb : 0 < b) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ g : List ℕ, admissible g → 0 < g.sum →
      ∀ d : ℕ, 0 < d → (d:ℝ) ≤ b * g.sum → prob g d ≤ C * exp (-c * g.sum) := by
  let c := exp (-2*b)/4
  have hc : 0 < c := by unfold c; positivity
  refine ⟨b / (c * exp (-1)), c, by positivity, hc, ?_⟩
  intro g hg hn d hd hd'
  have h := compact_cap g hg hn d hd b hd'
  have he : exp (-(exp (-2*b)/2) * g.sum) * exp (c*g.sum) = exp (-c*g.sum) := by
    rw [← Real.exp_add]; congr 1; unfold c; ring
  have hs : √(d:ℝ) ≤ (d:ℝ) := by
    have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ d by positivity)]
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  calc
    prob g d ≤ (√(d:ℝ) / exp (-1)) * exp (-(exp (-2*b)/2) * g.sum) := by
      have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ √(d:ℝ) / exp (-1) by positivity)
      convert h' using 1
      field_simp
    _ ≤ (b / (c * exp (-1)) * exp (c*g.sum)) * exp (-(exp (-2*b)/2) * g.sum) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      have hh : c * √(d:ℝ) ≤ b * exp (c*g.sum) := by
        calc
          _ ≤ c * (b*g.sum) := mul_le_mul_of_nonneg_left (hs.trans hd') hc.le
          _ = b * (c*g.sum) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (c*g.sum)]) hb.le
      field_simp
      linarith
    _ = _ := by rw [← he]; ring
end
end Coupon.SmallProbability
namespace Coupon.ProbabilityBridge
open Real Unions SeriesCoefficient
noncomputable section
def probability (g : List ℕ) (d : ℕ) :=
  (successes g d:ℝ) / GraphVariation.denominator g d
def coefficient (g : List ℕ) (d : ℕ) :=
  iteratedDeriv d (fun t : ℝ => LogSwitch.coverProduct (exp t-1) g) 0 / (d.factorial:ℝ)
theorem counting (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum) (d : ℕ) :
    coefficient g d = scale g.sum d * probability g d := by
  refine taylor (a := fun i => scale g.sum i * probability g i) (f := fun t => LogSwitch.coverProduct (exp t-1) g) ?_ d
  intro t
  have h := WordBridgeTest.graph_series_product g hg hn t
  apply h.congr
  intro s
  apply Finset.sum_congr rfl
  intro j _
  unfold scale probability
  ring
theorem bridge (g : List ℕ) (hg : admissible g) (hn : 0 < g.sum)
    {P : ℂ → ℂ} (hP : Differentiable ℂ P)
    (he : ∀ t : ℝ, P t = (LogSwitch.coverProduct (exp t-1) g:ℂ)) :
    Represents P g.sum (probability g) :=
  of_real hP (WordBridgeTest.graph_series_product g hg hn) he
theorem exponential_comparison {g h : List ℕ} (hg : admissible g) (hh : admissible h)
    (hn : 0 < g.sum) (eq : h.sum = g.sum) (d : ℕ) (r : ℝ) :
    exp r * coefficient h d < coefficient g d ↔
      exp r * probability h d < probability g d := by
  rw [counting g hg hn,counting h hh (by omega),eq,mul_left_comm (exp r)]
  exact mul_lt_mul_iff_right₀ (scale_pos hn d)
theorem coefficient_pos {g : List ℕ} (hg : admissible g) (hn : 0 < g.sum) (d : ℕ) :
    0 < coefficient g d ↔ 0 < probability g d := by
  rw [counting g hg hn]
  exact mul_pos_iff_of_pos_left (scale_pos hn d)
theorem log_ratio {g h : List ℕ} (hg : admissible g) (hh : admissible h)
    (hn : 0 < g.sum) (eq : h.sum = g.sum) (d : ℕ)
    (hp : 0 < coefficient g d) (hq : 0 < coefficient h d) :
    exp (log (coefficient g d) - log (coefficient h d)) =
      probability g d / probability h d := by
  rw [exp_sub,exp_log hp,exp_log hq,counting g hg hn,counting h hh (by omega),eq,
    mul_div_mul_left _ _ (scale_pos hn d).ne']
theorem gap {g h : List ℕ} (hg : admissible g) (hh : admissible h)
    (hn : 0 < g.sum) (eq : h.sum = g.sum) (d : ℕ)
    (hp : 0 < coefficient g d) (hq : 0 < coefficient h d) (r : ℝ) :
    r ≤ log (coefficient g d) - log (coefficient h d) ↔
      exp r * probability h d ≤ probability g d := by
  have hv := (coefficient_pos hh (by omega) d).mp hq
  rw [← exp_le_exp, log_ratio hg hh hn eq d hp hq, le_div_iff₀ hv]
end
end Coupon.ProbabilityBridge
namespace Coupon
open Lean.Grind
variable {R : Type} [Lean.Grind.CommRing R]
def cycle (y : R) : Nat → R
  | 0 => 2
  | 1 => y
  | r+2 => y*(cycle y (r+1) + cycle y r)
theorem trace (y u v : R) (a : u+v = y) (b : u*v = -y) (r : Nat) :
    cycle y r = u^r + v^r := by
  induction r using Nat.strongRecOn with
  | ind r hyp =>
    match r with
    | 0 => simp only [cycle, Lean.Grind.Semiring.pow_zero]; grind only
    | 1 => simp only [cycle, Lean.Grind.Semiring.pow_one]; exact a.symm
    | n+2 =>
      rw [cycle, hyp n (by omega), hyp (n+1) (by omega)]
      have hu : u*u = y*(u+1) := by grind only
      have hv : v*v = y*(v+1) := by grind only
      simp only [Lean.Grind.Semiring.pow_succ]
      grind only
theorem paired (y u v : R) (a : u+v = y) (b : u*v = -y) (j r : Nat) :
    v^(j+j)*u^(r+(j+j)) + u^(j+j)*v^(r+(j+j)) =
      y^(j+j)*cycle y r := by
  have key : u^(j+j)*v^(j+j) = y^(j+j) := by
    rw [← Lean.Grind.CommSemiring.mul_pow, b]
    have neg : (-y)^j * (-y)^j = y^j * y^j := by
      rw [← Lean.Grind.CommSemiring.mul_pow, ← Lean.Grind.CommSemiring.mul_pow, show -y * -y = y*y by grind only]
    rw [Lean.Grind.Semiring.pow_add, Lean.Grind.Semiring.pow_add, neg]
  rw [trace y u v a b r, Lean.Grind.Semiring.pow_add u r, Lean.Grind.Semiring.pow_add v r, ← key]
  grind only
theorem midpoint (y u v : R) (b : u*v = -y) (j : Nat) :
    u^(j+j)*v^(j+j) = y^(j+j) := by
  rw [← Lean.Grind.CommSemiring.mul_pow, b, Lean.Grind.Semiring.pow_add, Lean.Grind.Semiring.pow_add,
      ← Lean.Grind.CommSemiring.mul_pow, ← Lean.Grind.CommSemiring.mul_pow, show -y * -y = y*y by grind only]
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
  | nil => simp only [coverProduct, pairs, termSum, Lean.Grind.Semiring.pow_zero]; grind only
  | cons r rs ih =>
    rw [coverProduct, trace y u v a b r, ih, pairs, sum_append]
    rw [term_map _ _ (u^r) (by intro p; cases p; simp only [Lean.Grind.Semiring.pow_add]; grind only)]
    rw [term_map _ _ (v^r) (by intro p; cases p; simp only [Lean.Grind.Semiring.pow_add]; grind only)]
    grind only
end Coupon
namespace Coupon.TailCounts
open Deletion TailWindow Real Filter Finset
noncomputable section
theorem fac_eq (i : ℕ) : fac i = i.factorial := by
  induction i with
  | zero => rfl
  | succ i ih => rw [fac_succ,ih,Nat.factorial_succ]
theorem cast_sum (f : ℕ → ℕ) (L : ℕ) :
    (sumTo L f : ℝ) = ∑ k ∈ Icc 1 L, (f k : ℝ) := by
  induction L with
  | zero => simp [sumTo]
  | succ L ih =>
    have e : Icc 1 (L+1) = insert (L+1) (Icc 1 L) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [sumTo, Nat.cast_add, ih, e, sum_insert (by simp), add_comm]
theorem scaled {i L N : ℕ} (h : i ≤ L) (p : 0 < N) (z : ℕ) :
    (scaledTerm L N z i : ℝ) =
      (fac L * (N : ℝ)^L) * (((z : ℝ)/N)^i/i.factorial) := by
  have e := scaled_factor h N z
  rw [fac_eq i] at e
  have a : (scaledTerm L N z i : ℝ) * i.factorial =
      (fac L : ℝ) * (N:ℝ)^(L-i) * (z:ℝ)^i := by exact_mod_cast e
  have pn : (N:ℝ) ≠ 0 := by positivity
  have pf : (i.factorial:ℝ) ≠ 0 := by positivity
  rw [div_pow, ← mul_div_assoc, eq_div_iff pf, a, ← mul_div_assoc, eq_div_iff (pow_ne_zero i pn)]
  calc
    _ = (fac L : ℝ)*((N:ℝ)^(L-i)*N^i)*z^i := by ring
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel h]
theorem scale_sum {N : ℕ} (p : 0 < N) (L z : ℕ) :
    (sumTo L (scaledTerm L N z) : ℝ) = (fac L * (N:ℝ)^L) *
      ∑ i ∈ Icc 1 L, ((z:ℝ)/N)^i/i.factorial := by
  rw [cast_sum, Finset.mul_sum]
  exact sum_congr rfl fun _ hi => scaled (mem_Icc.mp hi).2 p z
variable {α : Type} [DecidableEq α]
theorem square (A : List α) (clauses : List (List α)) (p : 0 < A.length)
    {d₀ d : ℕ} (hd : d₀ ≤ d) (L : ℕ) :
    let z := d₀-2*L-A.length
    let S := ∑ i ∈ Icc 1 L, ((z:ℝ)/A.length)^i/i.factorial
    S^2 * (count A (covers clauses) d : ℝ) ≤
      count (extend (extend A)) (required (required (covers clauses))) d := by
  intro z S
  let c := (fac L : ℝ) * (A.length : ℝ)^L
  have hc : 0 < c := by unfold c; rw [fac_eq]; positivity
  have he : (sumTo L (scaledTerm L A.length z) : ℝ) = c*S :=
    scale_sum p L z
  have h : (sumTo L (scaledTerm L A.length z) : ℝ)^2 *
      count A (covers clauses) d ≤
      ((fac L : ℝ)*(A.length:ℝ)^L)^2 *
      count (extend (extend A)) (required (required (covers clauses))) d := by
    exact_mod_cast cover_two_required A clauses hd L
  rw [he, mul_pow, mul_assoc] at h
  exact le_of_mul_le_mul_left h (pow_pos hc 2)
theorem uniform (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : List α) (clauses : List (List α)),
      n ≤ 2*A.length → A.length ≤ n → ∀ d : ℕ, start n B ≤ d →
      (n : ℝ) * count A (covers clauses) d ≤
        4*exp (3-B)*count (extend (extend A)) (required (required (covers clauses))) d := by
  filter_upwards [tail B, eventually_ge_atTop 1] with n hn pn
  intro A clauses lo hi d hd
  have p : 0 < A.length := by omega
  have a := (hn A.length lo hi).2
  have b := square A clauses p hd (cut n)
  refine le_trans (mul_le_mul_of_nonneg_right a (Nat.cast_nonneg _)) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left b (by positivity)
end
end Coupon.TailCounts
namespace Coupon.TailOnto
open Deletion TailWindow Real Filter
noncomputable section
variable {α : Type}
theorem map_words (f : α → ℕ) (A : List α) (d : ℕ) :
    (words A d).map (List.map f) = Words.words (A.map f) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [words,block,Words.words,← ih,List.map_flatMap,List.flatMap_map]
    simp [Function.comp_def]
theorem count_onto (A : List α) (ha : A.Nodup) (p : List α → Bool)
    (hp : ∀ w : List α, p w = true ↔ A ⊆ w) (f : α → ℕ)
    (hf : Function.Injective f) (d : ℕ) :
    (count A p d : ℤ) = onto d A.length := by
  classical
  have hm := ha.map hf
  have h := Words.exact_support hm hm (List.Subset.refl _) d
  rw [List.length_map, ← map_words] at h
  rw [← h, count,Words.count,List.filter_map,List.length_map, List.countP_eq_length_filter]
  congr 2
  apply List.filter_congr
  intro w hw
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,decide_eq_true_eq,hp]
  have hw' := (mem_words A d w).mp hw
  constructor
  · intro he
    funext i
    exact propext ⟨fun hi => List.map_subset _ hw'.2 hi,fun hi => List.map_subset _ he hi⟩
  · intro h x hx
    have hx' : Words.seen (A.map f) (f x) := List.mem_map_of_mem hx
    rw [← h] at hx'
    obtain ⟨y,hy,hyx⟩ := List.mem_map.mp hx'
    rwa [← hf hyx]
def codeLetter (f : α → ℕ) : Option α → ℕ
  | none => 0
  | some a => f a + 1
theorem inj_codeLetter {f : α → ℕ} (h : Function.Injective f) :
    Function.Injective (codeLetter f) := by
  intro a b e
  cases a <;> cases b <;> simp [codeLetter,h.eq_iff] at *
  assumption
def singletons (A : List ℕ) := A.map fun i => [i]
theorem singles (A w : List ℕ) : covers (singletons A) w = true ↔ A ⊆ w := by
  simp [covers_iff,singletons, List.subset_def]
theorem doubles (A : List ℕ) (w : List (Option (Option ℕ))) :
    required (required (covers (singletons A))) w = true ↔ extend (extend A) ⊆ w := by
  simp [required_pair_iff, singletons, extend, List.subset_def]
theorem transfer (d k : ℕ) :
    onto d k = ((k.factorial * WordSeries.stirling d k : ℕ) : ℤ) := by
  induction d generalizing k with
  | zero => cases k <;> simp [onto, WordSeries.stirling]
  | succ d ih =>
    rw [onto, advance, ih, ih]
    cases k with
    | zero => simp [WordSeries.stirling]
    | succ k =>
      rw [Nat.add_sub_cancel, WordSeries.stirling, Nat.factorial_succ]
      push_cast
      ring
def weight (d k : ℕ) : ℝ := (k.factorial : ℝ) * WordSeries.stirling d k
theorem cast_count (A : List α) (ha : A.Nodup) (p : List α → Bool)
    (hp : ∀ w : List α, p w = true ↔ A ⊆ w) (f : α → ℕ)
    (hf : Function.Injective f) (d : ℕ) :
    (count A p d : ℝ) = weight d A.length := by
  have e := count_onto A ha p hp f hf d
  rw [transfer] at e
  unfold weight
  exact_mod_cast e
theorem uniform (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n ≤ 2*k → k ≤ n →
      ∀ d : ℕ, start n B ≤ d → (n:ℝ)*weight d k ≤ 4*exp (3-B)*weight d (k+2) := by
  filter_upwards [TailCounts.uniform (α := ℕ) B] with n hn
  intro k lo hi d hd
  let A := List.range k
  have ha : A.Nodup := List.nodup_range
  have e : A.length = k := List.length_range
  have h := hn A (singletons A) (by rwa [e]) (by rwa [e]) d hd
  rw [cast_count A ha _ (singles A) id Function.injective_id,
      cast_count _ (extend_nodup (extend_nodup ha)) _ (doubles A) _
        (inj_codeLetter (inj_codeLetter Function.injective_id))] at h
  simpa only [extend, List.length_cons, List.length_map, e, Nat.add_assoc] using h
theorem egf (k : ℕ) (t : ℝ) :
    HasSum (fun d : ℕ => weight d k * t^d / d.factorial) ((exp t - 1)^k) :=
  WordSeries.onto_hasSum k t
end
end Coupon.TailOnto
namespace Coupon.TailTrace
open TailWindow TailOnto Real Filter
noncomputable section
def tr (W : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => W j + W j
  | 1, j => W (j+1)
  | r+2, j => tr W (r+1) (j+1) + tr W r (j+1)
def prod (W : ℕ → ℝ) : List ℕ → ℕ → ℝ
  | [] => W
  | r :: g => tr (prod W g) r
def rest (g : List ℕ) (r : ℕ) := if r = 0 then g else r :: g
def K (g : List ℕ) (j r d : ℕ) := prod (weight d) (rest g r) j
theorem lift_tr (U V : ℕ → ℝ) (a b : ℝ) (r j : ℕ)
    (h : ∀ k : ℕ, 2*j+r ≤ 2*k → k ≤ j+r → a*U k ≤ b*V (k+2)) :
    a*tr U r j ≤ b*tr V r (j+2) := by
  induction r using Nat.strongRecOn generalizing j with
  | ind r ih =>
    match r with
    | 0 =>
      rw [tr,tr,mul_add,mul_add]
      exact add_le_add (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
    | 1 =>
      rw [tr,tr]
      exact h _ (by omega) (by omega)
    | r+2 =>
      rw [tr,tr,mul_add,mul_add]
      apply add_le_add
      · exact ih (r+1) (by omega) (j+1) fun k l u => h k (by omega) (by omega)
      · exact ih r (by omega) (j+1) fun k l u => h k (by omega) (by omega)
theorem lift_prod (U V : ℕ → ℝ) (a b : ℝ) (g : List ℕ) (j : ℕ)
    (h : ∀ k : ℕ, 2*j+g.sum ≤ 2*k → k ≤ j+g.sum → a*U k ≤ b*V (k+2)) :
    a*prod U g j ≤ b*prod V g (j+2) := by
  induction g generalizing j with
  | nil => exact h j (by simp) (by simp)
  | cons r g ih =>
    rw [List.sum_cons] at h
    apply lift_tr
    intro k l u
    exact ih k fun m x y => h m (by omega) (by omega)
theorem tr_pos (W : ℕ → ℝ) (r j : ℕ)
    (h : ∀ k : ℕ, 2*j+r ≤ 2*k → k ≤ j+r → 0 < W k) : 0 < tr W r j := by
  induction r using Nat.strongRecOn generalizing j with
  | ind r ih =>
    match r with
    | 0 =>
      rw [tr]
      exact add_pos (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
    | 1 => rw [tr]; exact h _ (by omega) (by omega)
    | r+2 =>
      rw [tr]
      exact add_pos (ih (r+1) (by omega) (j+1) fun k l u => h k (by omega) (by omega))
        (ih r (by omega) (j+1) fun k l u => h k (by omega) (by omega))
theorem prod_pos (W : ℕ → ℝ) (g : List ℕ) (j : ℕ)
    (h : ∀ k : ℕ, 2*j+g.sum ≤ 2*k → k ≤ j+g.sum → 0 < W k) :
    0 < prod W g j := by
  induction g generalizing j with
  | nil => exact h j (by simp) (by simp)
  | cons r g ih =>
    rw [List.sum_cons] at h
    apply tr_pos
    intro k l u
    exact ih k fun m x y => h m (by omega) (by omega)
theorem rest_sum (g : List ℕ) (r : ℕ) : (rest g r).sum = r + g.sum := by
  by_cases e : r=0 <;> simp [rest,e]
theorem stirling_pos {d k : ℕ} (p : 0 < k) (h : k ≤ d) : 0 < WordSeries.stirling d k := by
  induction d generalizing k with
  | zero => omega
  | succ d ih =>
    obtain _|k := k
    · omega
    rw [WordSeries.stirling]
    by_cases he : k+1 ≤ d
    · have : 0 < WordSeries.stirling d (k+1) := ih p he
      positivity
    · by_cases hk : k = 0
      · have : d = 0 := by omega
        subst k d
        decide
      · have : 0 < WordSeries.stirling d k := ih (by omega) (by omega)
        omega
theorem positive (g : List ℕ) (j r d : ℕ) (p : 0 < 2*j+r+g.sum)
    (hd : 2*j+r+g.sum ≤ d) : 0 < K g j r d := by
  apply prod_pos
  rw [rest_sum]
  intro k l u
  have h := stirling_pos (d:=d) (k:=k) (by omega) (by omega)
  unfold weight
  positivity
theorem step (W : ℕ → ℝ) (r j : ℕ) (h : ∀ k : ℕ, j+1 ≤ k → k ≤ j+r → 0 < W k) :
    tr W r (j+1) ≤ tr W (r+1) j ∨ r = 0 := by
  cases r with
  | zero => exact .inr rfl
  | succ r =>
    left
    conv_rhs => rw [tr]
    exact le_add_of_nonneg_right (tr_pos W r (j+1) fun k l u => h k (by omega) (by omega)).le
theorem insert_four (W : ℕ → ℝ) (r j : ℕ)
    (h : ∀ k : ℕ, j+1 ≤ k → k ≤ j+r+4 → 0 < W k) :
    (if r = 0 then W (j+4) else tr W r (j+4)) ≤ tr W (r+4) j := by
  have e3 := (step W (r+3) j fun k l u => h k (by omega) (by omega)).resolve_right (by omega)
  apply le_trans _ e3
  have e2' := (step W (r+2) (j+1) fun k l u => h k (by omega) (by omega)).resolve_right (by omega)
  apply le_trans _ e2'
  have e1' := (step W (r+1) (j+2) fun k l u => h k (by omega) (by omega)).resolve_right (by omega)
  apply le_trans _ e1'
  split
  · subst r; exact le_rfl
  · exact (step W r (j+3) fun k l u => h k (by omega) (by omega)).resolve_right (by omega)
theorem compare (g : List ℕ) (j r d : ℕ) (hd : 2*j+(r+4)+g.sum ≤ d) :
    K g (j+4) r d ≤ K g j (r+4) d := by
  have h := insert_four (prod (weight d) g) r j (by
    intro k l u
    apply prod_pos
    intro m x y
    have p := stirling_pos (d := d) (k := m) (by omega) (by omega)
    unfold weight
    positivity)
  by_cases e : r = 0 <;> simpa [K,rest,prod,e] using h
theorem uniform (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (g : List ℕ) (j r d : ℕ),
      n = 2*j+(r+4)+g.sum → start n B ≤ d →
      0 < K g j (r+4) d ∧ 0 < K g (j+2) r d ∧
      K g (j+2) r d / K g j (r+4) d ≤ 4*exp (3-B)/n := by
  filter_upwards [TailOnto.uniform B, TailWindow.numeric B] with n hn hn'
  intro g j r d e hd
  have np := hn'.2.1
  have lo := (hn'.2.2 n (by omega) le_rfl).1
  unfold rate at lo
  have nd : n ≤ d := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,zero_div] at lo
    exact lt_irrefl _ lo
  have p := positive g j (r+4) d (by omega) (by omega)
  refine ⟨p, positive _ _ _ _ (by omega) (by omega), ?_⟩
  rw [div_le_div_iff₀ p (by positivity),mul_comm _ (n:ℝ)]
  have h := lift_prod (weight d) (weight d) (n:ℝ) (4*exp (3-B)) (rest g r) (j+2) (by
    rw [rest_sum]
    intro k l u
    exact hn k (by omega) (by omega) d hd)
  exact h.trans (mul_le_mul_of_nonneg_left (compare g j r d (by omega)) (by positivity))
end
end Coupon.TailTrace
namespace Coupon.TailKernel
open TailTrace TailWindow TailOnto Real Filter
noncomputable section
def egf (W : ℕ → ℝ) (t v : ℝ) :=
  HasSum (fun d : ℕ => W d * t^d / d.factorial) v
theorem add {U V : ℕ → ℝ} {t u v : ℝ} (a : egf U t u) (b : egf V t v) :
    egf (fun d => U d + V d) t (u+v) := by
  unfold egf at *
  simpa only [add_mul,add_div] using a.add b
theorem trace_series (W : ℕ → ℕ → ℝ) (t y f : ℝ)
    (h : ∀ j, egf (fun d => W d j) t (y^j*f)) (r j : ℕ) :
    egf (fun d => tr (W d) r j) t (y^j*(Coupon.cycle y r*f)) := by
  induction r using Nat.strongRecOn generalizing j with
  | ind r ih =>
    match r with
    | 0 =>
      rw [Coupon.cycle,show y^j*(2*f)=y^j*f+y^j*f by ring]
      exact add (h j) (h j)
    | 1 =>
      rw [Coupon.cycle,show y^j*(y*f)=y^(j+1)*f by ring]
      exact h (j+1)
    | r+2 =>
      rw [Coupon.cycle,show y^j*(y*(Coupon.cycle y (r+1)+Coupon.cycle y r)*f)=
        y^(j+1)*(Coupon.cycle y (r+1)*f)+y^(j+1)*(Coupon.cycle y r*f) by ring]
      exact add (ih (r+1) (by omega) (j+1)) (ih r (by omega) (j+1))
theorem prod_series (g : List ℕ) (t : ℝ) (j : ℕ) :
    egf (fun d => prod (weight d) g j) t ((exp t-1)^j*coverProduct (exp t-1) g) := by
  induction g generalizing j with
  | nil => rw [coverProduct,mul_one]; exact TailOnto.egf j t
  | cons r g ih =>
    rw [coverProduct]
    exact trace_series (fun d => prod (weight d) g) t (exp t-1) _ ih r j
def Bfun (g : List ℕ) (j r : ℕ) (t : ℝ) :=
  let y := exp t - 1
  coverProduct y g * y^j * (if r = 0 then 1 else Coupon.cycle y r)
theorem series (g : List ℕ) (j r : ℕ) (t : ℝ) :
    egf (K g j r) t (Bfun g j r t) := by
  have e : Bfun g j r t = (exp t-1)^j*coverProduct (exp t-1) (rest g r) := by
    by_cases h : r=0
    · simp [Bfun,rest,h,mul_comm]
    · simp [Bfun,rest,h,coverProduct]
      ring
  rw [e]
  exact prod_series (rest g r) t j
def kernel (g : List ℕ) (j r d : ℕ) :=
  (d.factorial : ℝ) * (iteratedDeriv d (Bfun g j r) 0 / d.factorial)
theorem coefficient (g : List ℕ) (j r d : ℕ) :
    kernel g j r d = K g j r d := by
  have he := SeriesCoefficient.taylor (f := Bfun g j r) (a := fun i => K g j r i/i.factorial)
    (fun t => by
      have h := series g j r t
      unfold egf at h
      simpa only [div_mul_eq_mul_div] using h) d
  rw [kernel,he,mul_div_cancel₀ _ (by positivity : (d.factorial : ℝ) ≠ 0)]
theorem kernel_pos (g : List ℕ) (m j d : ℕ)
    (hp : 0 < m+g.sum) (hj : 2*j ≤ m) (hd : m+g.sum ≤ d) :
    0 < kernel g j (m-2*j) d := by
  rw [coefficient]
  exact positive _ _ _ _ (by omega) (by omega)
theorem ratio (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (g : List ℕ) (m j d : ℕ),
      n = m+g.sum → 2*(j+2) ≤ m → start n B ≤ d →
      0 < kernel g j (m-2*j) d ∧ 0 < kernel g (j+2) (m-2*(j+2)) d ∧
      kernel g (j+2) (m-2*(j+2)) d / kernel g j (m-2*j) d ≤ 4*exp (3-B)/n := by
  filter_upwards [TailTrace.uniform B] with n hn
  intro g m j d he h hd
  rw [coefficient,coefficient,show m-2*j = m-2*(j+2)+4 by omega]
  exact hn g j _ d (by omega) hd
end
end Coupon.TailKernel
namespace Coupon.TailWords
open TailKernel WordSeries WordBridgeTest Unions Real
noncomputable section
theorem law (g : List ℕ) :
    CountLaw g.sum g.sum (GraphVariation.m g) (successes g) := by
  intro d
  apply Int.ofNat_inj.mp
  rw [successes, Words.matching_formula List.nodup_range (left_mem g) (right_mem g),
      List.length_range]
  simp only [TailOnto.transfer, Nat.mul_assoc]
  exact GraphVariation.dot_as_sum (fun j => (g.sum-j).factorial * stirling d (g.sum-j))
    (GraphVariation.m g) _
theorem cutoff (g : List ℕ) (j : ℕ) (h : g.sum < j) : GraphVariation.m g j = 0 := by
  rw [← hist_good, hist, List.filter_eq_nil_iff.mpr]
  · rfl
  intro M hm
  have hl := ((good_mem g M).mp hm).1.length_le
  rw [List.length_range] at hl
  simp [show M.length ≠ j by omega]
theorem all_masks (g : List ℕ) (y : ℝ) :
    Q g.sum g.sum (GraphVariation.m g) y =
      ((CycleCount.words g.sum).map (wt g y)).sum := by
  classical
  have e := Words.masks_enum (List.range g.sum) List.nodup_range
  rw [List.length_range] at e
  rw [Q_by_support _ (good g) (hist_good g) (cutoff g),
    ← e, List.map_map]
  have z := List.map_congr_left (l := Words.subsets (List.range g.sum)) (wt_mask g y)
  change _ = ((Words.subsets (List.range g.sum)).map
      (fun M => wt g y (Words.mask (List.range g.sum) M))).sum
  rw [z, List.sum_map_ite, List.sum_map_zero, add_zero]
  rfl
theorem all_product (g : List ℕ) (hg : ∀ i ∈ g, 0 < i) (y : ℝ) :
    ((CycleCount.words g.sum).map (wt g y)).sum = LogSwitch.coverProduct y g := by
  induction g with
  | nil => simp [CycleCount.words, wt, ok, LogSwitch.coverProduct]
  | cons n g ih =>
    have hn := hg n (by simp)
    have htail : ∀ i ∈ g, 0 < i := fun i hi => hg i (by simp [hi])
    rw [List.sum_cons, words_block, block_sum _ _ _ _ _
      (fun u hu => (CycleCount.mem_words _ _).mp hu), same_words n, ih htail]
    cases n with
    | zero => omega
    | succ n =>
      rw [← LogSwitch.cycle_sum]
      simp [LogSwitch.coverProduct]
theorem same_cycle (y : ℝ) (r : ℕ) : LogSwitch.cycle y r = Coupon.cycle y r := by
  rw [LogSwitch.cycle_trace]
  induction r using Nat.strongRecOn with
  | ind r ih =>
    match r with
    | 0 => norm_num [LogSwitch.trace, LogSwitch.transfer, Coupon.cycle]
    | 1 => norm_num [LogSwitch.trace, LogSwitch.transfer, Coupon.cycle]
    | r+2 =>
      rw [LogSwitch.trace_step, Coupon.cycle, ih r (by omega), ih (r+1) (by omega)]
theorem same_product (g : List ℕ) (y : ℝ) :
    LogSwitch.coverProduct y g = Coupon.coverProduct y g := by
  induction g with
  | nil => simp [LogSwitch.coverProduct,Coupon.coverProduct]
  | cons r g ih => simp [LogSwitch.coverProduct,Coupon.coverProduct,same_cycle] at ih ⊢; simp [ih]
theorem series (g : List ℕ) (hg : ∀ i ∈ g, 0 < i) (t : ℝ) :
    egf (fun d => (successes g d : ℝ)) t (Coupon.coverProduct (exp t - 1) g) := by
  rw [← same_product, ← all_product g hg, ← all_masks]
  exact count_hasSum (law g) t
def blocks (g : List ℕ) (j r : ℕ) := List.replicate j 1 ++ TailTrace.rest g r
theorem block_length (g : List ℕ) (j r : ℕ) : (blocks g j r).sum = j + (r + g.sum) := by
  simp [blocks, TailTrace.rest_sum]
theorem block_pos {g : List ℕ} (hg : ∀ i ∈ g, 0 < i) (j r : ℕ) :
    ∀ i ∈ blocks g j r, 0 < i := by
  intro i hi
  rw [blocks,List.mem_append] at hi
  rcases hi with e|e
  · have := (List.mem_replicate.mp e).2
    omega
  by_cases h : r = 0
  · exact hg _ (by simpa [TailTrace.rest,h] using e)
  simp only [TailTrace.rest,ite_eq_right h,List.mem_cons] at e
  rcases e with e|e
  · omega
  · exact hg _ e
theorem required (y : ℝ) (g : List ℕ) (j : ℕ) :
    Coupon.coverProduct y (List.replicate j 1 ++ g) = y^j * Coupon.coverProduct y g := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,Coupon.coverProduct,Coupon.cycle,ih]
    ring
theorem block_product (g : List ℕ) (j r : ℕ) (t : ℝ) :
    Coupon.coverProduct (exp t-1) (blocks g j r) = Bfun g j r t := by
  rw [blocks, required]
  by_cases h : r=0
  · simp [Bfun,TailTrace.rest,h,mul_comm]
  · simp [Bfun,TailTrace.rest,h,Coupon.coverProduct]
    ring
theorem count_kernel {g : List ℕ} (hg : ∀ i ∈ g, 0 < i) (j r d : ℕ) :
    kernel g j r d = (successes (blocks g j r) d : ℝ) := by
  have he := SeriesCoefficient.taylor (f := Bfun g j r)
    (a := fun i => (successes (blocks g j r) i : ℝ)/i.factorial)
    (fun t => by
      have h := series _ (block_pos hg j r) t
      rw [block_product] at h
      unfold egf at h
      simpa only [div_mul_eq_mul_div] using h) d
  rw [kernel,he,mul_div_cancel₀ _ (by positivity : (d.factorial : ℝ) ≠ 0)]
def clauses (g : List ℕ) :=
  (List.finRange g.sum).map fun v => [left g v, right g v]
theorem cover (g w : List ℕ) :
    Deletion.covers (clauses g) w = true ↔ Words.covered (left g) (right g) (Words.seen w) := by
  simp [Deletion.covers_iff, clauses, Words.covered, Words.seen]
theorem words (A : List ℕ) (d : ℕ) : Deletion.words A d = Words.words A d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Deletion.words,Deletion.block,Words.words,ih]
theorem count_eq (g : List ℕ) (d : ℕ) :
    Deletion.count (List.range g.sum) (Deletion.covers (clauses g)) d = successes g d := by
  classical
  rw [Deletion.count, words, List.countP_eq_length_filter,successes,Words.successes,Words.count]
  congr 1
  apply List.filter_congr
  intro w _
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,cover])
theorem deletion {g : List ℕ} (hg : ∀ i ∈ g, 0 < i) (j r s : ℕ) :
    let N := j+(r+g.sum)
    ((s-N:ℕ):ℝ) * kernel g j r s ≤ s*(N:ℝ)*kernel g j r (s-1) := by
  intro N
  have h := Deletion.cover_deletion (List.range (blocks g j r).sum) (clauses (blocks g j r)) s
  rw [count_eq,count_eq,List.length_range,block_length] at h
  rw [count_kernel hg, count_kernel hg]
  exact_mod_cast h
def hits (g : List ℕ) (P : ℕ → Prop) := Words.covered (left g) (right g) P
theorem split (n : ℕ) (g : List ℕ) (P : ℕ → Prop) : hits (n::g) P ↔
    (∀ i : ℕ, i < n → P i ∨ P ((i+1)%n)) ∧ hits g (fun i => P (n+i)) := by
  unfold hits Words.covered left right
  constructor
  · intro h
    constructor
    · intro i hi
      have a := h ⟨i,by simp; omega⟩
      simpa only [following,ite_eq_left hi] using a
    · intro v
      have a := h ⟨n+v.val,by simp⟩
      simpa only [following_tail] using a
  · rintro ⟨a,b⟩ ⟨i,hi⟩
    change P i ∨ P (following _ i)
    rw [List.sum_cons] at hi
    by_cases e : i < n
    · rw [following,ite_eq_left e]
      exact a i e
    · rw [following,ite_eq_right e]
      simpa only [Nat.add_sub_of_le (by omega : n ≤ i)] using b ⟨i-n,by omega⟩
theorem one (g : List ℕ) (P : ℕ → Prop) :
    hits (1::g) P ↔ P 0 ∧ hits g (fun i => P (i+1)) := by
  rw [split]
  simp [Nat.add_comm]
theorem two (g : List ℕ) (P : ℕ → Prop) :
    hits (2::g) P ↔ (P 0 ∨ P 1) ∧ hits g (fun i => P (i+2)) := by
  rw [split]
  simp only [Nat.add_comm 2]
  apply and_congr_left
  intro _
  constructor
  · exact fun h => h 0 (by omega)
  · intro h i hi
    have e : i=0 ∨ i=1 := by omega
    rcases e with e|e
    · subst i; exact h
    · subst i; exact h.symm
open TailOnto
def renumber := codeLetter (codeLetter (id : ℕ → ℕ))
theorem range (n : ℕ) :
    (Deletion.extend (Deletion.extend (List.range n))).map renumber =
      List.range (n+2) := by
  have h (m : ℕ) : List.range (m+1) = 0 :: (List.range m).map Nat.succ := by
    induction m with
    | zero => rfl
    | succ m ih =>
      conv_lhs => rw [List.range_succ, ih]
      rw [List.range_succ, List.map_append]
      rfl
  rw [h (n+1), h n]
  simp [Deletion.extend,renumber,codeLetter,Function.comp_def]
theorem required_pair (g : List ℕ) (w : List (Option (Option ℕ))) :
    Deletion.required (Deletion.required (Deletion.covers (clauses g))) w = true ↔
      hits (1::1::g) (Words.seen (w.map renumber)) := by
  rw [Deletion.required_pair_iff,one,one]
  have z (a : Option (Option ℕ)) :
      Words.seen (w.map renumber) (renumber a) ↔ a ∈ w :=
    List.mem_map_of_injective (inj_codeLetter (inj_codeLetter Function.injective_id))
  change _ ↔ Words.seen _ (renumber none) ∧ Words.seen _ (renumber (some none)) ∧
    hits g (fun i => Words.seen _ (renumber (some (some i))))
  simp only [z,clauses,List.forall_mem_map,List.mem_finRange,forall_const,hits,Words.covered]
  simp
theorem pair_count (g : List ℕ) (d : ℕ) :
    Deletion.count (Deletion.extend (Deletion.extend (List.range g.sum)))
      (Deletion.required (Deletion.required (Deletion.covers (clauses g)))) d =
      successes (1::1::g) d := by
  classical
  rw [Deletion.count, List.countP_eq_length_filter, successes, Words.successes, Words.count]
  have he : (1::1::g).sum = g.sum+2 := by simp; omega
  rw [congrArg List.range he,← range,← map_words,List.filter_map,List.length_map]
  congr 1
  apply List.filter_congr
  intro w _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,decide_eq_true_eq]
  exact required_pair g w
theorem block_square (g : List ℕ) (hp : 0 < g.sum) {D d : ℕ} (hd : D ≤ d) (L : ℕ) :
    let z := D-2*L-g.sum
    let S := ∑ i ∈ Finset.Icc 1 L, ((z:ℝ)/g.sum)^i/i.factorial
    S^2*(successes g d : ℝ) ≤ successes (1::1::g) d := by
  have h := TailCounts.square (List.range g.sum) (clauses g) (by simpa using hp) hd L
  rw [count_eq, pair_count,List.length_range] at h
  exact h
theorem square {g : List ℕ} (hg : ∀ i ∈ g, 0 < i)
    (j r d D L : ℕ) (hd : D ≤ d) (hn : 2*j+(r+4)+g.sum ≤ d) :
    let N := j+2+(r+g.sum)
    let v := ((D-2*L-N : ℕ):ℝ)/N
    let S := ∑ i ∈ Finset.Icc 1 L, v^i/i.factorial
    S^2 * kernel g (j+2) r d ≤ kernel g j (r+4) d := by
  intro N v S
  have h := block_square (blocks g (j+2) r) (by rw [block_length]; omega) hd L
  rw [block_length,← count_kernel hg] at h
  have e : 1::1::blocks g (j+2) r = blocks g (j+4) r := by
    unfold blocks
    rw [show j+4=j+2+1+1 by omega, List.replicate_succ,List.replicate_succ]
    rfl
  rw [e,← count_kernel hg] at h
  apply le_trans h
  rw [coefficient, coefficient]
  exact TailTrace.compare g j r d hn
end
end Coupon.TailWords
namespace Coupon.TiltBounds
open Real TailTrace TailKernel
noncomputable section
theorem linear_trace (U V : ℕ → ℝ) (a b : ℝ) (r j : ℕ)
    (h : ∀ k : ℕ, 2*j+r ≤ 2*k → k ≤ j+r → a*U k ≤ b*V k) :
    a*tr U r j ≤ b*tr V r j := by
  induction r using Nat.strongRecOn generalizing j with
  | ind r ih =>
    match r with
    | 0 =>
      rw [tr,tr,mul_add,mul_add]
      exact add_le_add (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
    | 1 =>
      rw [tr,tr]
      exact h _ (by omega) (by omega)
    | r+2 =>
      rw [tr,tr,mul_add,mul_add]
      exact add_le_add
        (ih (r+1) (by omega) (j+1) fun k l u => h k (by omega) (by omega))
        (ih r (by omega) (j+1) fun k l u => h k (by omega) (by omega))
theorem linear_prod (U V : ℕ → ℝ) (a b : ℝ) (g : List ℕ) (j : ℕ)
    (h : ∀ k : ℕ, 2*j+g.sum ≤ 2*k → k ≤ j+g.sum → a*U k ≤ b*V k) :
    a*prod U g j ≤ b*prod V g j := by
  induction g generalizing j with
  | nil => exact h j (by simp) (by simp)
  | cons r g ih =>
    rw [List.sum_cons] at h
    apply linear_trace
    intro k l u
    exact ih k fun m x y => h m (by omega) (by omega)
theorem nonneg (g : List ℕ) (j r d : ℕ) : 0 ≤ K g j r d := by
  have h := linear_prod (TailOnto.weight d) (TailOnto.weight d) 0 1 (rest g r) j
    (fun k _ _ => by rw [zero_mul, one_mul, TailOnto.weight]; positivity)
  simpa only [zero_mul,one_mul,K] using h
theorem trace_eq (W : ℕ → ℝ) (y P : ℝ) (h : ∀ j, W j = y^j*P) (r j : ℕ) :
    tr W r j = y^j * (Coupon.cycle y r * P) := by
  induction r using Nat.strongRecOn generalizing j with
  | ind r ih =>
    match r with
    | 0 => rw [tr,h,Coupon.cycle]; ring
    | 1 => rw [tr,h,Coupon.cycle]; ring
    | r+2 =>
      rw [tr,ih (r+1) (by omega),ih r (by omega),Coupon.cycle]
      ring
theorem prod_eq (y : ℝ) (g : List ℕ) (j : ℕ) :
    prod (fun k => y^k) g j = y^j * Coupon.coverProduct y g := by
  induction g generalizing j with
  | nil => rw [prod,Coupon.coverProduct,mul_one]
  | cons r g ih =>
    rw [prod,Coupon.coverProduct]
    exact trace_eq _ _ _ ih r j
theorem base (g : List ℕ) (j r : ℕ) (t : ℝ) :
    Bfun g j r t = prod (fun k => (exp t-1)^k) (rest g r) j := by
  rw [prod_eq]
  by_cases h : r=0
  · simp [Bfun,rest,h,mul_comm]
  · simp [Bfun,rest,h,Coupon.coverProduct]
    ring
theorem positive (g : List ℕ) (j r : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < Bfun g j r t := by
  have he : 0 < exp t-1 := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  rw [base]
  exact TailTrace.prod_pos _ _ _ fun _ _ _ => by positivity
theorem half_scalar {t : ℝ} (ht : log 13 ≤ t) :
    2^2 * (exp (t/2)-1) ≤ exp t-1 := by
  have hp : 13 ≤ exp t := by simpa only [exp_log (by norm_num : (0:ℝ)<13)] using exp_le_exp.mpr ht
  have eq : exp t = exp (t/2)*exp (t/2) := by rw [← exp_add]; ring_nf
  have h : 3 ≤ exp (t/2) := by nlinarith [exp_pos (t/2)]
  nlinarith
theorem double_scalar {t : ℝ} (hl : log 13 ≤ t) (ht : t ≤ log 33) :
    exp (2*t)-1 ≤ 2^6 * (exp t-1) := by
  have hp : 13 ≤ exp t := by simpa only [exp_log (by norm_num : (0:ℝ)<13)] using exp_le_exp.mpr hl
  have hq : exp t ≤ 33 := by simpa only [exp_log (by norm_num : (0:ℝ)<33)] using exp_le_exp.mpr ht
  rw [two_mul, exp_add]
  nlinarith
theorem half (g : List ℕ) (j r n : ℕ) (hn : n = 2*j+r+g.sum)
    {t : ℝ} (ht : log 13 ≤ t) :
    2^n * Bfun g j r (t/2) ≤ Bfun g j r t := by
  have tp : 0 < t := lt_of_lt_of_le (log_pos (by norm_num)) ht
  have hp := half_scalar ht
  have p : 0 < exp (t/2)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by linarith))
  rw [base,base,← one_mul (prod (fun k => (exp t - 1)^k) (rest g r) j)]
  apply linear_prod
  intro k h _
  rw [rest_sum] at h
  rw [one_mul]
  calc
    _ ≤ (2:ℝ)^(2*k) * (exp (t/2)-1)^k := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    _ ≤ _ := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hp _
theorem double (g : List ℕ) (j r n : ℕ) (hn : n = 2*j+r+g.sum)
    {t : ℝ} (hl : log 13 ≤ t) (ht : t ≤ log 33) :
    Bfun g j r (2*t) ≤ 2^(6*n) * Bfun g j r t := by
  have tp : 0 < t := lt_of_lt_of_le (log_pos (by norm_num)) hl
  have hp := double_scalar hl ht
  have p : 0 < exp t-1 := sub_pos.mpr (one_lt_exp_iff.mpr tp)
  have q : 0 < exp (2*t)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by linarith))
  rw [base,base,← one_mul (prod _ _ _)]
  apply linear_prod
  intro k _ h
  rw [rest_sum] at h
  rw [one_mul]
  calc
    _ ≤ ((2:ℝ)^6 * (exp t-1))^k := pow_le_pow_left₀ (by positivity) hp _
    _ ≤ _ := by
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
end
end Coupon.TiltBounds
namespace Coupon.WindowMass
open TailKernel TailTrace Real Finset
noncomputable section
def term (W : ℕ → ℝ) (t : ℝ) (d : ℕ) := W d * t^d / d.factorial
def grid (n : ℕ) := (range (8*n+1)).filter fun d => 3*n ≤ 4*d
def cut (n : ℕ) (W : ℕ → ℝ) (t : ℝ) := ∑ d ∈ grid n, term W t d
theorem member {n d : ℕ} : d ∈ grid n ↔ 3*n ≤ 4*d ∧ d ≤ 8*n := by
  simp only [grid, mem_filter, mem_range]
  omega
theorem mass_nonneg {W : ℕ → ℝ} {t : ℝ} (h : ∀ d, 0 ≤ W d) (ht : 0 ≤ t) (d : ℕ) :
    0 ≤ term W t d := by
  have := h d
  unfold term
  positivity
theorem inside (n : ℕ) (W : ℕ → ℝ) (t : ℝ) :
    HasSum (fun d => if d ∈ grid n then term W t d else 0) (cut n W t) := by
  have e : (∑ d ∈ grid n, if d ∈ grid n then term W t d else 0) = cut n W t :=
    sum_congr rfl fun _ hd => ite_eq_left hd
  rw [← e]
  exact hasSum_sum_of_ne_finset_zero (fun _ hd => ite_eq_right hd)
theorem compare {W : ℕ → ℝ} {t : ℝ} (h : ∀ d, 0 ≤ W d) (ht : 0 < t) (n d : ℕ) :
    2^(n/4) * (term W t d - (if d ∈ grid n then term W t d else 0)) ≤
    2^n * term W (t/2) d + (2^(6*n))⁻¹ * term W (2*t) d := by
  have hp := mass_nonneg h (by positivity : 0 ≤ t/2) d
  have hq := mass_nonneg h (by positivity : 0 ≤ 2*t) d
  have hr := mass_nonneg h ht.le d
  by_cases hd : d ∈ grid n
  · rw [ite_eq_left hd,sub_self,mul_zero]
    positivity
  rw [ite_eq_right hd,sub_zero]
  rw [member] at hd
  by_cases lo : 4*d < 3*n
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have e : term W t d = 2^d * term W (t/2) d := by
      unfold term
      rw [div_pow]
      field_simp
    rw [e,← mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hp
  · apply le_add_of_nonneg_of_le (by positivity)
    have e : term W (2*t) d = 2^d * term W t d := by
      unfold term
      rw [mul_pow]
      ring
    rw [e,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_right_comm,← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hr
theorem tail (n : ℕ) {W : ℕ → ℝ} {E : ℝ → ℝ} (h : ∀ d, 0 ≤ W d)
    (he : ∀ t, HasSum (term W t) (E t)) {t : ℝ} (ht : 0 < t)
    (hl : 2^n * E (t/2) ≤ E t) (hu : E (2*t) ≤ 2^(6*n) * E t) :
    0 ≤ E t - cut n W t ∧ E t - cut n W t ≤ (2 / 2^(n/4)) * E t := by
  have hg := inside n W t
  constructor
  · apply sub_nonneg.mpr
    apply hasSum_le _ hg (he t)
    intro d
    split
    · exact le_rfl
    · exact mass_nonneg h ht.le d
  · have ha := ((he t).sub hg).mul_left ((2:ℝ)^(n/4))
    have hb := ((he (t/2)).mul_left ((2:ℝ)^n)).add
      ((he (2*t)).mul_left (((2:ℝ)^(6*n))⁻¹))
    have hc := hasSum_le (compare h ht n) ha hb
    have hd : ((2:ℝ)^(6*n))⁻¹ * E (2*t) ≤ E t := by
      rw [inv_mul_eq_div,div_le_iff₀ (by positivity),mul_comm (E t)]
      exact hu
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact hc.trans (by linarith)
theorem kernel (g : List ℕ) (j r n : ℕ) (hn : n = 2*j+r+g.sum)
    {t : ℝ} (hl : log 13 ≤ t) (hu : t ≤ log 33) :
    0 ≤ Bfun g j r t - cut n (K g j r) t ∧
      Bfun g j r t - cut n (K g j r) t ≤ (2 / 2^(n/4)) * Bfun g j r t :=
  tail n (TiltBounds.nonneg g j r) (series g j r)
    ((log_pos (by norm_num)).trans_le hl)
    (TiltBounds.half g j r n hn hl) (TiltBounds.double g j r n hn hl hu)
end
end Coupon.WindowMass
namespace Coupon.WindowRatios
open Real Filter WindowMass TailTrace TailKernel
noncomputable section
def loss (n : ℕ) := 2 / (2:ℝ)^(n/4)
theorem small (D : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, loss n ≤ δ * (n:ℝ)^(-D) := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have H := (tendsto_exp_mul_div_rpow_atTop D (log 2 / 8) (by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [H.eventually (eventually_ge_atTop (2/δ)), eventually_ge_atTop 8] with n ha hn
  have h : 2/δ ≤ exp (log 2 / 8 * n) / (n:ℝ)^D := ha
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have e : exp (log 2 / 8 * n) ≤ (2:ℝ)^(n/4) := by
    have u : (n:ℝ) ≤ 8*((n/4:ℕ):ℝ) := by
      exact_mod_cast (show n ≤ 8*(n/4) by omega)
    calc
      _ ≤ exp (((n/4:ℕ):ℝ) * log 2) := exp_le_exp.mpr (by nlinarith)
      _ = _ := by rw [exp_natCast_mul,exp_log (by norm_num)]
  have p' := Real.rpow_pos_of_pos p D
  have hs := h.trans (div_le_div_of_nonneg_right e p'.le)
  rw [div_le_div_iff₀ hd p'] at hs
  rw [loss, Real.rpow_neg p.le, ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) p',
    mul_comm δ]
  exact hs
theorem log_upper {a b ε : ℝ} (ha : 0 < a)
    (he : 0 ≤ ε) (hs : ε ≤ 1/2) (h : (1-ε)*a ≤ b) : log a ≤ log b + 2*ε := by
  have hp : 0 < 1-ε := by linarith
  have eq := log_le_log (mul_pos hp ha) h
  rw [log_mul hp.ne' ha.ne'] at eq
  have v := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at v
  have t : (1-ε)⁻¹ - 1 ≤ 2*ε := by
    rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ hp]
    nlinarith
  linarith
theorem directed (n : ℕ) (U V : ℕ → ℝ) (t a b δ : ℝ)
    (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (hu : ∀ d ∈ grid n, 0 < U d) (hv : ∀ d ∈ grid n, 0 < V d)
    (hlo : a - cut n U t ≤ loss n * a) (hhi : 0 ≤ b - cut n V t)
    (hs : loss n ≤ 1/2)
    (h : ∀ d ∈ grid n, log (U d) - log (V d) ≤ δ) :
    log a - log b ≤ δ + 2 * loss n := by
  have le : cut n U t ≤ exp δ * cut n V t := by
    rw [cut,cut,Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have ha' := hu d hd
    have hb' := hv d hd
    have h' := exp_le_exp.mpr (sub_le_iff_le_add.mp (h d hd))
    rw [exp_add,exp_log ha',exp_log hb'] at h'
    unfold term
    rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h' (by positivity)) (by positivity)
  have lo : (1 - loss n) * a ≤ cut n U t := by linarith
  have H := log_upper ha
    (by unfold loss; positivity) hs (lo.trans (le.trans
      (mul_le_mul_of_nonneg_left (sub_nonneg.mp hhi) (exp_pos δ).le)))
  rw [log_mul (exp_pos δ).ne' hb.ne', log_exp] at H
  linarith
theorem transfer (n : ℕ) (U V : ℕ → ℝ) (t a b δ : ℝ)
    (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (hu : ∀ d ∈ grid n, 0 < U d) (hv : ∀ d ∈ grid n, 0 < V d)
    (hu' : 0 ≤ a - cut n U t ∧ a - cut n U t ≤ loss n * a)
    (hv' : 0 ≤ b - cut n V t ∧ b - cut n V t ≤ loss n * b)
    (hs : loss n ≤ 1/2)
    (h : δ + 2 * loss n < |log (a/b)|) :
    ∃ d ∈ grid n, δ ≤ |log (U d / V d)| := by
  by_contra! H
  have z (d : ℕ) (hd : d ∈ grid n) : |log (U d) - log (V d)| ≤ δ := by
    rw [← log_div (hu d hd).ne' (hv d hd).ne']
    exact (H d hd).le
  have m := directed n U V t a b δ ht ha hb hu hv hu'.2 hv'.1 hs
    (fun d hd => (abs_le.mp (z d hd)).2)
  have v := directed n V U t b a δ ht hb ha hv hu hv'.2 hu'.1 hs
    (fun d hd => by linarith [(abs_le.mp (z d hd)).1])
  rw [log_div ha.ne' hb.ne'] at h
  exact h.not_ge (abs_le.mpr ⟨by linarith,m⟩)
end
end Coupon.WindowRatios
namespace Coupon.WindowPositive
open TailTrace TailOnto WindowMass TiltBounds
noncomputable section
theorem trace_ge (U : ℕ → ℝ) (h : ∀ k, 0 ≤ U k) (r j : ℕ) : 0 ≤ tr U r j := by
  have q := linear_trace U U 0 1 r j (fun k _ _ => by rw [zero_mul,one_mul]; exact h k)
  simpa only [zero_mul,one_mul] using q
theorem prod_ge (U : ℕ → ℝ) (h : ∀ k, 0 ≤ U k) (g : List ℕ) (j : ℕ) : 0 ≤ prod U g j := by
  have q := linear_prod U U 0 1 g j (fun k _ _ => by rw [zero_mul,one_mul]; exact h k)
  simpa only [zero_mul,one_mul] using q
theorem min_tr (U : ℕ → ℝ) (h : ∀ k, 0 ≤ U k) (r j : ℕ) (hr : r%2=0) :
    U (j+r/2) ≤ tr U r j := by
  induction r using Nat.strongRecOn generalizing j with
  | ind r ih =>
    match r with
    | 0 =>
      rw [tr,show j+0/2 = j by omega]
      exact le_add_of_nonneg_right (h j)
    | 1 => omega
    | r+2 =>
      rw [tr,show j+(r+2)/2 = j+1+r/2 by omega]
      exact le_add_of_nonneg_of_le (trace_ge U h _ _) (ih r (by omega) (j+1) (by omega))
theorem min_prod (U : ℕ → ℝ) (h : ∀ k, 0 ≤ U k) (g : List ℕ) (j : ℕ)
    (hg : ∀ i ∈ g, i%2=0) : U (j+g.sum/2) ≤ prod U g j := by
  induction g generalizing j with
  | nil => simp [prod]
  | cons r g ih =>
    have hr := hg r (by simp)
    rw [prod,List.sum_cons,show j+(r+g.sum)/2 = (j+r/2)+g.sum/2 by omega]
    exact (ih (j+r/2) (fun i hi => hg i (by simp [hi]))).trans
      (min_tr _ (prod_ge U h g) r j hr)
theorem in_grid (g : List ℕ) (j r n d : ℕ) (hn : 2 ≤ n) (he : n = 2*j+r+g.sum)
    (hg : ∀ i ∈ g, i%2=0) (hr : r%2=0) (hd : d ∈ grid n) :
    0 < K g j r d := by
  have he' : ∀ i ∈ rest g r, i%2=0 := by
    intro i hi
    by_cases h : r=0
    · exact hg i (by simpa [rest,h] using hi)
    · simp only [rest,ite_eq_right h,List.mem_cons] at hi
      exact hi.elim (fun e => e ▸ hr) (hg i)
  have m := min_prod (weight d) (fun k => by unfold weight; positivity) (rest g r) j he'
  rw [rest_sum,show j+(r+g.sum)/2=n/2 by omega] at m
  have hl := (member.mp hd).1
  have hs := stirling_pos (d := d) (k := n/2) (by omega) (by omega)
  exact lt_of_lt_of_le (by unfold weight; positivity) m
end
end Coupon.WindowPositive
namespace Coupon.ShortSignal
open Real Filter WindowMass WindowRatios TailTrace TailKernel ProbabilityBridge Unions
noncomputable section
theorem original {g : List ℕ} (hg : admissible g) {n : ℕ} (hn : 0 < n)
    (e : g.sum = n) (d : ℕ) :
    probability g d = K g 0 0 d / (n:ℝ)^d ∧ 0 < (n:ℝ)^d := by
  have eq := TailWords.count_kernel (Unions.positive g hg) 0 0 d
  rw [TailKernel.coefficient] at eq
  simp only [TailWords.blocks,List.replicate_zero,List.nil_append,rest,
    ite_true] at eq
  rw [probability,(GraphVariation.space g d).2,e,eq,Nat.cast_pow]
  exact ⟨rfl,by positivity⟩
theorem value (g : List ℕ) (t : ℝ) :
    Bfun g 0 0 t = LogSwitch.coverProduct (exp t-1) g := by
  simp [Bfun,TailWords.same_product]
theorem ratio {g h : List ℕ} (hg : admissible g) (hh : admissible h) {n : ℕ} (hn : 0 < n)
    (eg : g.sum = n) (eh : h.sum = n) (d : ℕ) :
    probability g d / probability h d = K g 0 0 d / K h 0 0 d := by
  obtain ⟨a,p⟩ := original hg hn eg d
  rw [a,(original hh hn eh d).1,div_div_div_cancel_right₀ p.ne']
theorem positive {g : List ℕ} (hg : admissible g) {n : ℕ} (hn : 2 ≤ n)
    (e : g.sum = n) (d : ℕ) (hd : d ∈ grid n) : 0 < K g 0 0 d := by
  exact WindowPositive.in_grid _ _ _ n d hn (by omega)
    (fun i hi => (hg i hi).1) rfl hd
theorem slack (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, loss n ≤ 1/2 ∧
    (n:ℝ)^(-(D+1)) + 2*loss n < (n:ℝ)^(-D) := by
  filter_upwards [small D (by norm_num : (0:ℝ)<1/8),small 0 (by norm_num : (0:ℝ)<1/2),
    eventually_ge_atTop 4] with n h u hn
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < (n:ℝ)^(-D) := Real.rpow_pos_of_pos np _
  refine ⟨by simpa using u,?_⟩
  have q : (n:ℝ)^(-(D+1)) ≤ (n:ℝ)^(-D)/4 := by
    rw [neg_add,Real.rpow_add np,Real.rpow_neg_one,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hp.le (by norm_num) (by exact_mod_cast hn)
  linarith
theorem short (L : ℝ) (hL : 0 ≤ L) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (A B : List ℕ) (k : ℕ), admissible A → admissible B →
      A.sum = n → B.sum = n → 0 < k → (k:ℝ) ≤ L * log n →
      (∀ i < k, A.count i = B.count i) → A.count k ≠ B.count k →
      ∃ d ∈ grid n, 0 < probability A d ∧ 0 < probability B d ∧
        (n:ℝ)^(-D) ≤ |log (probability A d / probability B d)| := by
  let P := 10 + L * log 32
  have pp : 0 < P := by
    have h : 0 ≤ log 32 := log_nonneg (by norm_num)
    unfold P
    positivity
  refine ⟨P+1, by positivity, ?_⟩
  filter_upwards [slack P, eventually_ge_atTop 8] with n h hn
  intro A B k ha hb ea eb hk hl hc hne
  have np : 0 < n := by omega
  have np' : 0 < (n:ℝ) := by exact_mod_cast np
  have hp : 2 ≤ n := by omega
  obtain ⟨t,h₁,h₂,_,pa,pb,bd,_⟩ :=
    ContrastLists.detect hn hk A B (fun i hi => (ha i hi).1) (fun i hi => (hb i hi).1)
      ea eb hc hne
  rw [← value A t] at pa bd
  rw [← value B t] at pb bd
  have tp := (log_pos (by norm_num : (1:ℝ) < 13)).trans_le h₁
  have lb : (n:ℝ)^(-P) ≤ |log (Bfun A 0 0 t/Bfun B 0 0 t)| :=
    (ContrastLists.short_scale np' L hl).trans bd
  obtain ⟨d,hd,eq⟩ := transfer n (K A 0 0) (K B 0 0) t _ _ ((n:ℝ)^(-(P+1))) tp pa pb
    (positive ha hp ea) (positive hb hp eb)
    (WindowMass.kernel A 0 0 n (by omega) h₁ h₂)
    (WindowMass.kernel B 0 0 n (by omega) h₁ h₂) h.1 (h.2.trans_le lb)
  refine ⟨d,hd,?_,?_,?_⟩
  · rw [(original ha np ea d).1]
    exact div_pos (positive ha hp ea d hd) (by positivity)
  · rw [(original hb np eb d).1]
    exact div_pos (positive hb hp eb d hd) (by positivity)
  · rw [ratio ha hb np ea eb d]
    exact eq
end
end Coupon.ShortSignal
namespace Coupon.TailSign
open Finset Real Filter TailKernel TailWindow
noncomputable section
theorem geometric {e : ℝ} (hp : 0 ≤ e) (he : e ≤ 1/4) (q : ℕ) :
    (∑ i ∈ Finset.range q, 2 * e^(i+1)) ≤ 2/3 := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    rw [sum_range_succ']
    have h : (∑ i ∈ Finset.range q, 2 * e^(i+1+1)) =
        e * (∑ i ∈ Finset.range q, 2 * e^(i+1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ e (i+1)]
      ring
    rw [h,pow_one]
    linarith [mul_le_mul_of_nonneg_left ih hp]
theorem decay (n e : ℝ) (K : ℕ → ℝ) (q : ℕ)
    (hn : 0 < n) (hp : 0 ≤ e) (h : ∀ i, i < q → 0 < K i ∧ K (i+1)/K i ≤ e/n)
    (i : ℕ) (hi : i ≤ q) : n^i*K i ≤ e^i*K 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨p,l⟩ := h i hi
    have a := (div_le_div_iff₀ p hn).mp l
    calc
      _ = n^i * (K (i+1)*n) := by ring
      _ ≤ n^i * (e*K i) := mul_le_mul_of_nonneg_left a (by positivity)
      _ = e * (n^i*K i) := by ring
      _ ≤ e * (e^i*K 0) := mul_le_mul_of_nonneg_left (ih (by omega)) hp
      _ = _ := by ring
theorem leading (n e : ℝ) (K b : ℕ → ℝ) (q : ℕ)
    (hn : 0 < n) (hp : 0 ≤ e) (he : e ≤ 1/4) (hk : ∀ i, i ≤ q → 0 < K i)
    (h : ∀ i, i < q → K (i+1)/K i ≤ e/n) (h₀ : 1 ≤ b 0)
    (hb : ∀ i, 0 < i → i ≤ q → |b i| ≤ 2*n^i) :
    0 < ∑ i ∈ Finset.range (q+1), b i * K i := by
  have hK := hk 0 (by omega)
  have est : (∑ i ∈ Finset.range q, -(b (i+1)*K (i+1))) ≤ (2/3)*K 0 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (geometric hp he q) hK.le)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have l := Finset.mem_range.mp hi
    have d := decay n e K q hn hp (fun j p => ⟨hk j p.le,h j p⟩) (i+1) l
    rw [← neg_mul, mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_right
      ((neg_le_abs _).trans (hb (i+1) (by omega) l)) (hk (i+1) l).le)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left d (by norm_num)
  rw [Finset.sum_neg_distrib] at est
  rw [sum_range_succ']
  linarith [mul_le_mul_of_nonneg_right h₀ hK.le]
def sequence (g : List ℕ) (m k d i : ℕ) :=
  kernel g (k+2*i) (m-2*(k+2*i)) d
theorem sign :
    ∀ᶠ n : ℕ in atTop, ∀ (g : List ℕ) (m k d : ℕ) (b : ℕ → ℝ),
      n = m+g.sum → 2*k ≤ m → start n 20 ≤ d → 1 ≤ b 0 →
      (∀ i : ℕ, 0 < i → i ≤ (m-2*k)/4 → |b i| ≤ 2*(n:ℝ)^i) →
      0 < ∑ i ∈ Finset.range ((m-2*k)/4+1), b i * sequence g m k d i := by
  filter_upwards [ratio 20, TailWindow.numeric 20] with n hn ho
  intro g m k d b e hk hd h₀ hb
  have np := ho.2.1
  have nd : n ≤ d := by
    by_contra! h
    have lo := (ho.2.2 n (by omega) le_rfl).1
    unfold rate at lo
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,zero_div] at lo
    exact lt_irrefl _ lo
  have small : 4*exp (3-20) ≤ 1/4 := by
    rw [show (3:ℝ)-20 = -17 by norm_num,exp_neg,← div_eq_mul_inv]
    rw [div_le_iff₀ (exp_pos 17)]
    linarith [add_one_le_exp 17]
  refine leading n _ _ _ _ (by positivity) (by positivity) small ?_ ?_ h₀ hb
  · intro i hi
    exact kernel_pos g m (k+2*i) d (by omega) (by omega) (by omega)
  · intro i hi
    unfold sequence
    rw [show k+2*(i+1)=k+2*i+2 by omega]
    exact (hn g m (k+2*i) d e (by omega) hd).2.2
end
end Coupon.TailSign
namespace Coupon.TailSubsets
open Finset Filter
noncomputable section
def choices (g : List ℕ) (j : ℕ) :=
  (pairs g).countP (fun p => decide (p.2 = j))
theorem nil (j : ℕ) : choices [] j = if j=0 then 1 else 0 := by
  simp [choices,pairs,eq_comm]
theorem cons (g : List ℕ) (r j : ℕ) :
    choices (r::g) j = choices g j + if r ≤ j then choices g (j-r) else 0 := by
  unfold choices
  rw [pairs,List.countP_append,List.countP_map,List.countP_map]
  by_cases h : r ≤ j
  · rw [ite_eq_left h]
    congr 1
    apply List.countP_congr
    intro p _
    change decide (r+p.2 = j) = true ↔ decide (p.2 = j-r) = true
    simp [show r+p.2=j ↔ p.2=j-r by omega]
  · rw [ite_eq_right h]
    congr 1
    apply List.countP_eq_zero.mpr
    intro p _
    change ¬ decide (r+p.2 = j) = true
    simp [show r+p.2 ≠ j by omega]
theorem max_count (k s j : ℕ) (g : List ℕ)
    (hg : ∀ r ∈ g, k ≤ r) (hj : j < (s+1)*k) :
    choices g j ≤ (g.length+1)^s := by
  induction g generalizing s j with
  | nil =>
    simp only [List.length_nil,zero_add,one_pow,nil]
    split <;> omega
  | cons r g ih =>
    have hr := hg r (by simp)
    have ht : ∀ t ∈ g, k ≤ t := fun t h => hg t (by simp [h])
    rw [cons,List.length_cons]
    have a := ih s j ht hj
    split
    next h =>
      cases s with
      | zero => simp only [zero_add,one_mul] at hj; omega
      | succ s =>
        rw [Nat.succ_mul] at hj
        have b := ih s (j-r) ht (by omega)
        apply (Nat.add_le_add a b).trans
        rw [pow_succ, pow_succ, ← Nat.mul_succ]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) s)
    next =>
      rw [add_zero]
      exact a.trans (Nat.pow_le_pow_left (by omega) s)
theorem empty (g : List ℕ) (hg : ∀ i ∈ g, 0 < i) : choices g 0 = 1 := by
  induction g with
  | nil => rfl
  | cons r g ih =>
    have h := hg r (by simp)
    rw [cons,ite_eq_right (by omega),add_zero]
    exact ih fun i hi => hg i (by simp [hi])
theorem below (g : List ℕ) (k j : ℕ) (hg : ∀ i ∈ g, k ≤ i)
    (p : 0 < j) (l : j < k) : choices g j = 0 := by
  induction g with
  | nil => rw [nil, ite_eq_right (by omega)]
  | cons r g ih =>
    have h := hg r (by simp)
    rw [cons,ite_eq_right (by omega),add_zero]
    exact ih fun i hi => hg i (by simp [hi])
theorem first (g : List ℕ) (k : ℕ) (hk : 0 < k) (hg : ∀ i ∈ g, k ≤ i) :
    choices g k = g.count k := by
  induction g with
  | nil => simp [nil, hk.ne']
  | cons r g ih =>
    have h := hg r (by simp)
    have ht : ∀ i ∈ g, k ≤ i := fun i hi => hg i (by simp [hi])
    rw [cons,ih ht,List.count_cons]
    by_cases e : r=k
    · subst r
      simp [empty g (fun i hi => hk.trans_le (ht i hi))]
    · simp [show ¬ r ≤ k by omega,e]
theorem coarse (g : List ℕ) (k : ℕ) (hk : 4 ≤ k) (hg : ∀ i ∈ g, k ≤ i) :
    4*g.length ≤ g.sum := by
  induction g with
  | nil => simp
  | cons r g ih =>
    have h := hg r (by simp)
    have t := ih fun i hi => hg i (by simp [hi])
    rw [List.sum_cons,List.length_cons]
    omega
theorem bound (g : List ℕ) (k n i : ℕ) (hk : 4 ≤ k)
    (hg : ∀ r ∈ g, k ≤ r) (hu : g.sum ≤ n) (hn : 0 < n) (hi : 0 < i) :
    choices g (k+2*i) ≤ n^i := by
  have h := coarse g k hk hg
  apply (max_count k i _ g hg ?_).trans (Nat.pow_le_pow_left (by omega) _)
  rw [Nat.add_mul i 1 k,one_mul]
  have := Nat.mul_le_mul_left i hk
  omega
def diff (l r : List ℕ) (j : ℕ) := (choices l j:ℝ) - choices r j
theorem diff_bound (l r : List ℕ) (k n i : ℕ) (hk : 4 ≤ k)
    (hl : ∀ a ∈ l, k ≤ a) (hr : ∀ a ∈ r, k ≤ a)
    (ul : l.sum ≤ n) (ur : r.sum ≤ n) (hn : 0 < n) (hi : 0 < i) :
    |diff l r (k+2*i)| ≤ 2*(n:ℝ)^i := by
  have a : (choices l (k+2*i):ℝ) ≤ (n:ℝ)^i := by exact_mod_cast bound l k n i hk hl ul hn hi
  have b : (choices r (k+2*i):ℝ) ≤ (n:ℝ)^i := by exact_mod_cast bound r k n i hk hr ur hn hi
  unfold diff
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (choices r (k+2*i)), Nat.cast_nonneg (α:=ℝ) (choices l (k+2*i))]
theorem dominant :
    ∀ᶠ n : ℕ in atTop, ∀ (g l r : List ℕ) (k d : ℕ),
      n = l.sum+g.sum → r.sum = l.sum → 4 ≤ k → 2*k ≤ l.sum →
      (∀ a ∈ l, k ≤ a) → (∀ a ∈ r, k ≤ a) → r.count k < l.count k →
      TailWindow.start n 20 ≤ d →
      0 < ∑ i ∈ Finset.range ((l.sum-2*k)/4+1),
        diff l r (k+2*i) * TailSign.sequence g l.sum k d i := by
  filter_upwards [TailSign.sign] with n h
  intro g l r k d e eq hk hk' hl hr hc hd
  apply h g l.sum k d (fun i => diff l r (k+2*i)) e hk' hd
  · simp only [mul_zero,add_zero,diff,first l k (by omega) hl, first r k (by omega) hr]
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 1+r.count k ≤ l.count k by omega)
  · intro i hi _
    exact diff_bound _ _ _ _ _ hk hl hr (by omega) (by omega) (by omega) hi
theorem sharp (g : List ℕ) (k n i : ℕ) (hk : 4 ≤ k)
    (hg : ∀ r ∈ g, k ≤ r) (hu : g.sum ≤ n) (hn : 0 < n) :
    choices g (k+2*i) ≤ n^(1+2*i/k) := by
  have h := coarse g k hk hg
  apply (max_count k (1+2*i/k) _ g hg ?_).trans (Nat.pow_le_pow_left (by omega) _)
  have a := Nat.mod_lt (2*i) (show 0 < k by omega)
  have b := Nat.mod_add_div (2*i) k
  rw [Nat.add_mul, Nat.add_mul, one_mul, Nat.mul_comm (2*i/k)]
  omega
theorem sum_small {e : ℝ} (hp : 0 ≤ e) (he : e ≤ 1/4) :
    2 * (∑' i : ℕ, e^(i+1)) < 1 := by
  have h := hasSum_geometric_of_lt_one hp (by linarith : e < 1)
  simp only [pow_succ]
  rw [(h.mul_right e).tsum_eq, inv_mul_eq_div,← mul_div_assoc,div_lt_iff₀ (by linarith : 0 < 1-e)]
  linarith
end
end Coupon.TailSubsets
namespace Coupon.TailPair
open Finset TailSubsets
noncomputable section
theorem member (g : List ℕ) (p : ℕ × ℕ) (h : p ∈ pairs g) :
    p.1+p.2 = g.sum := by
  induction g generalizing p with
  | nil => simp [pairs] at h; simp [h]
  | cons r g ih =>
    rw [pairs, List.mem_append] at h
    rw [List.sum_cons]
    rcases h with h|h <;>
      obtain ⟨⟨a,b⟩,hp,rfl⟩ := List.mem_map.mp h <;>
      have := ih _ hp <;> simp only at this ⊢ <;> omega
theorem flipped (g : List ℕ) :
    ((pairs g).map Prod.swap).Perm (pairs g) := by
  induction g with
  | nil => exact List.Perm.refl _
  | cons r g ih =>
    rw [pairs, List.map_append, List.map_map, List.map_map]
    apply List.Perm.trans _ List.perm_append_comm
    apply List.Perm.append
    · have a := ih.map (fun p : ℕ × ℕ => (p.1,r+p.2))
      rw [List.map_map] at a
      exact a
    · have a := ih.map (fun p : ℕ × ℕ => (r+p.1,p.2))
      rw [List.map_map] at a
      exact a
theorem mirror (g : List ℕ) (j : ℕ) (h : j ≤ g.sum) :
    choices g (g.sum-j) = choices g j := by
  unfold choices
  rw [← (flipped g).countP_eq (p:=fun p => decide (p.2 = j)), List.countP_map]
  apply List.countP_congr
  intro p hp
  have := member g p hp
  change decide (p.2=g.sum-j) = true ↔ decide (p.1=j) = true
  simp only [decide_eq_true_eq]
  omega
theorem parity (g : List ℕ) (hg : ∀ r ∈ g, r%2=0) (j : ℕ) (hj : j%2 ≠ 0) :
    choices g j = 0 := by
  induction g generalizing j with
  | nil => rw [nil,ite_eq_right (by omega)]
  | cons r g ih =>
    have e := hg r (by simp)
    have h : ∀ a ∈ g, a%2=0 := fun a ha => hg a (by simp [ha])
    rw [TailSubsets.cons, ih h j hj]
    split
    · rw [ih h (j-r) (by omega),zero_add]
    · rfl
theorem group (u v : ℂ) (m : ℕ) (l : List (ℕ × ℕ))
    (h : ∀ p ∈ l, p.1+p.2 = m) :
    termSum (fun p => u^p.1*v^p.2) l =
      ∑ j ∈ Finset.range (m+1), (l.countP fun p => decide (p.2=j) : ℂ)*(u^(m-j)*v^j) := by
  induction l with
  | nil => simp [termSum]
  | cons p l ih =>
    have e := h p (by simp)
    rw [termSum, ih (fun q hq => h q (by simp [hq]))]
    simp only [List.countP_cons, decide_eq_true_eq, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    simp only [Nat.cast_ite, Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq]
    rw [ite_eq_left (by simp;omega),show m-p.2=p.1 by omega,add_comm]
theorem product (g : List ℕ) (y u v : ℂ) (a : u+v=y) (b : u*v= -y) :
    coverProduct y g =
      ∑ j ∈ Finset.range (g.sum+1), (choices g j:ℂ)*(u^(g.sum-j)*v^j) := by
  rw [Coupon.expand y u v a b g]
  exact group u v _ _ (member g)
def fold (m : ℕ) (F : ℕ → ℂ) (j : ℕ) :=
  (if 2*j ≤ m then F j else 0) + (if 2*j < m then F (m-j) else 0)
theorem pack (F : ℕ → ℂ) (m : ℕ) :
    ∑ j ∈ Finset.range (m+1), F j = ∑ j ∈ Finset.range (m+1), fold m F j := by
  unfold fold
  rw [Finset.sum_add_distrib,← Finset.sum_range_reflect (fun j => if 2*j<m then F (m-j) else 0)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [show m+1-1=m by omega, Nat.sub_sub_self (by omega : i ≤ m)]
  split_ifs <;> first | omega | simp
theorem roots (y : ℝ) : ∃ u v : ℂ, u+v=y ∧ u*v= -(y:ℂ) := by
  let D := y^2+4*y
  have ex : ∃ z : ℂ, z^2 = D := by
    by_cases h : 0 ≤ D
    · refine ⟨(Real.sqrt D:ℂ),?_⟩
      exact_mod_cast Real.sq_sqrt h
    · refine ⟨Complex.I*(Real.sqrt (-D):ℂ),?_⟩
      rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow, Real.sq_sqrt (by linarith),Complex.ofReal_neg]
      ring
  obtain ⟨z,hz⟩ := ex
  refine ⟨((y:ℂ)+z)/2,((y:ℂ)-z)/2,by ring,?_⟩
  unfold D at hz
  push_cast at hz
  linear_combination -hz/4
def part (l r : List ℕ) (u v : ℂ) (i : ℕ) :=
  (diff l r i:ℂ) * (u^(l.sum-i)*v^i)
theorem signed (l r : List ℕ) (e : r.sum = l.sum)
    (y u v : ℂ) (a : u+v=y) (b : u*v= -y) :
    coverProduct y l - coverProduct y r =
      ∑ i ∈ Finset.range (l.sum+1), fold l.sum (part l r u v) i := by
  rw [product _ _ _ _ a b,product _ _ _ _ a b,e, ← Finset.sum_sub_distrib,← pack]
  simp [part,diff,sub_mul]
theorem even_term (l r : List ℕ) (e : r.sum = l.sum)
    (y u v : ℂ) (a : u+v=y) (b : u*v= -y) (i : ℕ) (p : i%2=0) (hi : 2*i ≤ l.sum) :
    fold l.sum (part l r u v) i = (diff l r i:ℂ)*y^i*
      (if l.sum-2*i = 0 then 1 else Coupon.cycle y (l.sum-2*i)) := by
  have f : diff l r (l.sum-i) = diff l r i := by
    unfold diff
    rw [mirror l i (by omega),← e,mirror r i (by omega)]
  unfold fold part
  rw [ite_eq_left hi,f,Nat.sub_sub_self (by omega : i ≤ l.sum)]
  by_cases z : 2*i = l.sum
  · rw [ite_eq_right (by omega),ite_eq_left (by omega),show l.sum-i=i by omega]
    have q := Coupon.midpoint y u v b (i/2)
    rw [show i/2+i/2=i by omega] at q
    rw [q,add_zero,mul_one]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega),← mul_add]
    have q := Coupon.paired y u v a b (i/2) (l.sum-2*i)
    rw [show i/2+i/2=i by omega, show l.sum-2*i+i=l.sum-i by omega,mul_comm (v^i)] at q
    rw [q,mul_assoc]
theorem vanish (l r : List ℕ) (k j : ℕ) (e : r.sum = l.sum)
    (hk : 0 < k) (hl : ∀ i ∈ l, k ≤ i) (hr : ∀ i ∈ r, k ≤ i)
    (el : ∀ i ∈ l, i%2=0) (er : ∀ i ∈ r, i%2=0)
    (h : j < k ∨ j%2 ≠ 0) (hj : 2*j ≤ l.sum) (u v : ℂ) :
    fold l.sum (part l r u v) j = 0 := by
  have z : diff l r j = 0 := by
    unfold diff
    rcases h with h|h
    · by_cases p : 0 < j
      · rw [below l k j hl p h, below r k j hr p h]; simp
      · rw [show j=0 by omega, TailSubsets.empty l (fun i hi => hk.trans_le (hl i hi)),
          TailSubsets.empty r (fun i hi => hk.trans_le (hr i hi))]
        simp
    · rw [parity l el j h, parity r er j h]
      simp
  have z' : diff l r (l.sum-j) = 0 := by
    unfold diff
    rw [mirror l j (by omega),← e, mirror r j (by omega)]
    exact z
  simp [fold, part, z, z']
theorem restrict (l r : List ℕ) (k : ℕ) (e : r.sum = l.sum)
    (hk : 0 < k) (ek : k%2=0) (sk : 2*k ≤ l.sum)
    (hl : ∀ i ∈ l, k ≤ i) (hr : ∀ i ∈ r, k ≤ i)
    (el : ∀ i ∈ l, i%2=0) (er : ∀ i ∈ r, i%2=0) (u v : ℂ) :
    ∑ j ∈ Finset.range (l.sum+1), fold l.sum (part l r u v) j =
      ∑ i ∈ Finset.range ((l.sum-2*k)/4+1), fold l.sum (part l r u v) (k+2*i) := by
  let s := Finset.range ((l.sum-2*k)/4+1)
  let f := fun i => k+2*i
  have inj : Set.InjOn f ↑s := by intro i _ j _ h; unfold f at h; omega
  have sub : s.image f ⊆ Finset.range (l.sum+1) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_range]
    have := Finset.mem_range.mp hi
    unfold f
    omega
  rw [← Finset.sum_image (f := fold l.sum (part l r u v)) inj]
  symm
  apply Finset.sum_subset sub
  intro j _ hj
  by_cases h : 2*j ≤ l.sum
  · apply vanish l r k j e hk hl hr el er _ h
    by_contra! hn
    apply hj
    exact Finset.mem_image.mpr ⟨(j-k)/2,Finset.mem_range.mpr (by omega),by unfold f;omega⟩
  · simp [fold,h,show ¬2*j<l.sum by omega]
theorem coe_cycle (y : ℝ) (r : ℕ) : ((Coupon.cycle y r:ℝ):ℂ) = Coupon.cycle (y:ℂ) r := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    match r with
    | 0 => simp [Coupon.cycle]
    | 1 => rfl
    | r+2 =>
      rw [Coupon.cycle,Coupon.cycle,Complex.ofReal_mul,Complex.ofReal_add,ih r (by omega),
        ih (r+1) (by omega)]
theorem coe_product (y : ℝ) (g : List ℕ) :
    ((Coupon.coverProduct y g:ℝ):ℂ) = Coupon.coverProduct (y:ℂ) g := by
  induction g with
  | nil => simp [Coupon.coverProduct]
  | cons r g ih =>
    rw [Coupon.coverProduct,Coupon.coverProduct,Complex.ofReal_mul,coe_cycle,ih]
theorem real_difference (l r : List ℕ) (k : ℕ) (e : r.sum = l.sum)
    (hk : 0 < k) (ek : k%2=0) (sk : 2*k ≤ l.sum)
    (hl : ∀ i ∈ l, k ≤ i) (hr : ∀ i ∈ r, k ≤ i)
    (el : ∀ i ∈ l, i%2=0) (er : ∀ i ∈ r, i%2=0) (y : ℝ) :
    coverProduct y l - coverProduct y r =
      ∑ i ∈ Finset.range ((l.sum-2*k)/4+1),
        diff l r (k+2*i) * y^(k+2*i) *
          (if l.sum-2*(k+2*i) = 0 then 1 else Coupon.cycle y (l.sum-2*(k+2*i))) := by
  obtain ⟨u,v,a,b⟩ := roots y
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,coe_product,coe_product,signed l r e _ _ _ a b,
    restrict l r k e hk ek sk hl hr el er u v,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [even_term l r e _ _ _ a b _ (by omega) (by omega)]
  split <;> simp [coe_cycle]
end
end Coupon.TailPair
namespace Coupon.TailDifference
open TailKernel TailSubsets TailPair Finset Unions Real Filter
noncomputable section
theorem append (y : ℝ) (g a : List ℕ) :
    Coupon.coverProduct y (g++a) = Coupon.coverProduct y g * Coupon.coverProduct y a := by
  induction g with
  | nil => simp [Coupon.coverProduct]
  | cons r g ih => rw [List.cons_append,Coupon.coverProduct,ih,Coupon.coverProduct,mul_assoc]
theorem perm (y : ℝ) {g h : List ℕ} (e : g.Perm h) :
    Coupon.coverProduct y g = Coupon.coverProduct y h := by
  rw [← TailWords.same_product,← TailWords.same_product]
  exact (e.map (LogSwitch.cycle y)).prod_eq
def good (g : List ℕ) (k : ℕ) := ∀ i ∈ g, k ≤ i ∧ i%2 = 0
def sum (g l r : List ℕ) (k d : ℕ) :=
  ∑ i ∈ Finset.range ((l.sum-2*k)/4+1),
    diff l r (k+2*i) * TailSign.sequence g l.sum k d i
def value (g l r : List ℕ) (t : ℝ) :=
  let y := exp t-1
  Coupon.coverProduct y g * (Coupon.coverProduct y l - Coupon.coverProduct y r)
theorem series (g l r : List ℕ) (k : ℕ) (e : r.sum = l.sum)
    (hk : 0 < k) (ek : k%2 = 0) (sk : 2*k ≤ l.sum) (hl : good l k) (hr : good r k)
    (t : ℝ) :
    egf (sum g l r k) t (value g l r t) := by
  let M := Finset.range ((l.sum-2*k)/4+1)
  let a := fun i => diff l r (k+2*i)
  let j := fun i => k+2*i
  let z := fun i => l.sum-2*j i
  have h (i : ℕ) : HasSum
      (fun d => a i * TailSign.sequence g l.sum k d i * t^d / d.factorial)
      (a i * Bfun g (j i) (z i) t) := by
    have ht := TailKernel.series g (j i) (z i) t
    unfold egf at ht
    apply (ht.mul_left (a i)).congr_fun
    intro d
    simp only [TailSign.sequence,← coefficient,j,z]
    ring
  have hs := hasSum_sum (s:=M) (fun i _ => h i)
  have ev : value g l r t =
      ∑ i ∈ M, a i * Bfun g (j i) (z i) t := by
    dsimp only [value]
    rw [real_difference l r k e hk ek sk (fun i p => (hl i p).1) (fun i p => (hr i p).1)
      (fun i p => (hl i p).2) (fun i p => (hr i p).2), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [a,j,z,Bfun]
    ring
  rw [ev]
  apply hs.congr_fun
  intro d
  simp only [sum,Finset.sum_mul,Finset.sum_div,M,a]
theorem unique {U V : ℕ → ℝ} {f : ℝ → ℝ}
    (a : ∀ t, egf U t (f t)) (b : ∀ t, egf V t (f t)) (d : ℕ) : U d = V d := by
  have h (W : ℕ → ℝ) (e : ∀ t, egf W t (f t)) :
      iteratedDeriv d f 0 / d.factorial = W d/d.factorial := by
    exact SeriesCoefficient.taylor (a := fun j => W j/j.factorial) (f := f)
      (fun t => by simpa only [egf,div_mul_eq_mul_div] using e t) d
  exact (div_left_inj₀ (by positivity : (d.factorial:ℝ) ≠ 0)).mp ((h U a).symm.trans (h V b))
theorem actual (A B g l r : List ℕ) (k d : ℕ) (e : r.sum = l.sum)
    (ha : admissible A) (hb : admissible B)
    (pa : A.Perm (g++l)) (pb : B.Perm (g++r))
    (hk : 0 < k) (ek : k%2 = 0) (sk : 2*k ≤ l.sum) (hl : good l k) (hr : good r k) :
    (successes A d:ℝ) - successes B d = sum g l r k d := by
  refine unique (U := fun d => (successes A d : ℝ) - successes B d)
    (f := value g l r) ?_ (series g l r k e hk ek sk hl hr) d
  intro t
  have a := TailWords.series A (Unions.positive A ha) t
  have b := TailWords.series B (Unions.positive B hb) t
  rw [perm _ pa, append] at a
  rw [perm _ pb, append] at b
  unfold egf at *
  simpa only [value,mul_sub,sub_mul,sub_div] using a.sub b
end
end Coupon.TailDifference
namespace Coupon.TailFinish
open TailDifference TailSubsets ProbabilityBridge Unions Filter
noncomputable section
def common (A B : List ℕ) := A.diff (A.diff B)
theorem cancel (A B : List ℕ) :
    A.Perm (common A B ++ A.diff B) ∧ B.Perm (common A B ++ B.diff A) := by
  constructor <;> rw [List.perm_iff_count] <;> intro i <;>
    simp only [List.count_append,common,List.count_diff] <;> omega
theorem at_least (g : List ℕ) (k : ℕ) (h : ∀ i ∈ g, k ≤ i) :
    k*g.length ≤ g.sum := by
  induction g with
  | nil => simp
  | cons i g ih =>
    have a := ih fun j hj => h j (by simp [hj])
    have b := h i (by simp)
    rw [List.length_cons,Nat.mul_succ,List.sum_cons]
    omega
theorem lower (A B : List ℕ) (k : ℕ) (ha : admissible A)
    (h : ∀ i < k, A.count i = B.count i) : good (A.diff B) k := by
  intro i hi
  refine ⟨?_,(ha i (List.diff_subset _ _ hi)).1⟩
  by_contra! p
  have w : 0 < (A.diff B).count i := List.count_pos_iff.mpr hi
  rw [List.count_diff,h i p,Nat.sub_self] at w
  omega
theorem size (l r : List ℕ) (k : ℕ) (e : r.sum = l.sum)
    (hk : 0 < k) (hl : good l k) (hr : good r k) (cl : 0 < l.count k) (cr : r.count k = 0) :
    2*k ≤ l.sum := by
  have bound := at_least l k fun i hi => (hl i hi).1
  have big : ∀ i ∈ r, k+1 ≤ i := by
    intro i hi
    have a := (hr i hi).1
    have b : 0 < r.count i := List.count_pos_iff.mpr hi
    by_cases eq : i=k
    · subst i; omega
    · omega
  have t := at_least r (k+1) big
  by_cases h : 2 ≤ l.length
  · have := Nat.mul_le_mul_left k h
    omega
  have hmem := List.count_pos_iff.mp cl
  have le : l.sum = k := by
    match l with
    | [] => simp at hmem
    | [a] => simp at hmem; simp [hmem]
    | _::_::_ => simp at h
  by_cases z : r = []
  · simp [z,le] at e; omega
  · have p : 1 ≤ r.length := List.length_pos_iff.mpr z
    have a := Nat.mul_le_mul_left (k+1) p
    omega
theorem finish :
    ∀ᶠ n : ℕ in atTop, ∀ (A B : List ℕ) (k d : ℕ),
      admissible A → admissible B → A.sum = n → B.sum = n →
      (∀ i < k, A.count i = B.count i) → B.count k < A.count k →
      TailWindow.start n 20 ≤ d → probability B d < probability A d := by
  filter_upwards [dominant, eventually_gt_atTop 0] with n hn np
  intro A B k d ha hb ea eb h c hd
  obtain ⟨pa,pb⟩ := cancel A B
  have a := pa.sum_eq
  have b := pb.sum_eq
  rw [List.sum_append] at a b
  have e : (B.diff A).sum = (A.diff B).sum := by omega
  have hl := lower A B k ha h
  have hr := lower B A k hb fun i hi => (h i hi).symm
  obtain ⟨ek,hk⟩ := ha k (List.count_pos_iff.mp (by omega))
  have cl : 0 < (A.diff B).count k := by rw [List.count_diff]; omega
  have cr : (B.diff A).count k = 0 := by rw [List.count_diff]; omega
  have sk := size _ _ k e (by omega) hl hr cl cr
  have pos := hn (common A B) (A.diff B) (B.diff A) k d (by omega) e hk sk
    (fun i hi => (hl i hi).1) (fun i hi => (hr i hi).1) (by omega) hd
  have win : (successes B d : ℝ) < successes A d := by
    rw [← sub_pos,actual A B _ _ _ k d e ha hb pa pb (by omega) ek sk hl hr]
    exact pos
  rw [probability,probability,(GraphVariation.space B d).2,(GraphVariation.space A d).2,ea,eb]
  exact div_lt_div_of_pos_right win (by positivity)
theorem equal {A B : List ℕ} (ha : admissible A) (hb : admissible B)
    (h : ∀ i, A.count i = B.count i) (d : ℕ) : probability A d = probability B d := by
  have p := List.perm_iff_count.mpr h
  have e : (successes A d:ℝ) = successes B d := by
    refine unique (U := fun s => (successes A s : ℝ)) (V := fun s => (successes B s : ℝ))
      (f := fun t => Coupon.coverProduct (Real.exp t-1) B) ?_ ?_ d
    · intro t
      rw [← perm _ p]
      exact TailWords.series A (Unions.positive A ha) t
    · exact TailWords.series B (Unions.positive B hb)
  rw [probability,probability,e,(GraphVariation.space B d).2,(GraphVariation.space A d).2,p.sum_eq]
theorem direction :
    ∀ᶠ n : ℕ in atTop, ∀ (A B : List ℕ),
      admissible A → admissible B → A.sum = n → B.sum = n →
      (∀ d : ℕ, probability A d = probability B d) ∨
      ∃ k : ℕ, (∀ i < k, A.count i = B.count i) ∧ A.count k ≠ B.count k ∧
        ∀ d : ℕ, TailWindow.start n 20 ≤ d →
        ((B.count k < A.count k ∧ probability B d < probability A d) ∨
         (A.count k < B.count k ∧ probability A d < probability B d)) := by
  filter_upwards [finish] with n hn
  intro A B ha hb ea eb
  by_cases h : ∀ i, A.count i = B.count i
  · exact .inl (equal ha hb h)
  push Not at h
  let k := Nat.find h
  have w : A.count k ≠ B.count k := Nat.find_spec h
  have m : ∀ i < k, A.count i = B.count i := fun i hi => not_not.mp (Nat.find_min h hi)
  refine .inr ⟨k,m,w,?_⟩
  intro d hd
  rcases lt_or_gt_of_ne w with c|c
  · exact .inr ⟨c,hn B A k d hb ha eb ea (fun i hi => (m i hi).symm) c hd⟩
  · exact .inl ⟨c,hn A B k d ha hb ea eb m c hd⟩
end
end Coupon.TailFinish
namespace Coupon.SubsetMass
open Finset Real TailSubsets
noncomputable section
def partialSum (g : List ℕ) (w : ℝ) (q : ℕ) :=
  ∑ j ∈ range q, (choices g j:ℝ) * w^j
theorem shift (g : List ℕ) (r q : ℕ) (w : ℝ) :
    partialSum (r::g) w q = partialSum g w q + w^r * partialSum g w (q-r) := by
  unfold partialSum
  simp_rw [TailSubsets.cons, Nat.cast_add,add_mul]
  rw [sum_add_distrib]
  congr 1
  by_cases le : r ≤ q
  · nth_rw 1 [← Nat.add_sub_of_le le]
    rw [sum_range_add]
    have z : (∑ j ∈ range r, ((if r ≤ j then choices g (j-r) else 0 : ℕ):ℝ) * w^j) = 0 := by
      exact sum_eq_zero (fun j hj => by rw [ite_eq_right (not_le.mpr (mem_range.mp hj))]; simp)
    rw [z, zero_add, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left,pow_add]
    ring
  · rw [Nat.sub_eq_zero_of_le (by omega), range_zero, sum_empty,mul_zero]
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [ite_eq_right (by omega)]
    simp
theorem bound (g : List ℕ) (q k : ℕ) (hg : ∀ r ∈ g, k ≤ r) {w : ℝ}
    (hp : 0 < w) (hw : w ≤ 1) :
    partialSum g w q ≤ (1+w^k)^g.length := by
  induction g generalizing q with
  | nil =>
    cases q with
    | zero => simp [partialSum]
    | succ q => simp [partialSum,nil]
  | cons r g ih =>
    have hl := hg r (by simp)
    have h (i : ℕ) (hi : i ∈ g) := hg i (by simp [hi])
    rw [shift,List.length_cons,pow_succ']
    have p := pow_le_pow_of_le_one hp.le hw hl
    have n : 0 ≤ partialSum g w (q-r) := sum_nonneg fun i _ => by positivity
    have t := mul_le_mul p (ih (q-r) h) n (pow_nonneg hp.le _)
    linarith [ih q h]
theorem image (g : List ℕ) (s : Finset ℕ) (k q : ℕ) (hk : 0 < k)
    (hq : 0 < q) (hs : ∀ i ∈ s, k+2*i < q) (hg : ∀ r ∈ g, k ≤ r) {w : ℝ} (hp : 0 < w) :
    1 + w^k * (∑ i ∈ s, (choices g (k+2*i):ℝ) * w^(2*i)) ≤ partialSum g w q := by
  let b (j : ℕ) := (choices g j:ℝ) * w^j
  let t := s.image (fun i => k+2*i)
  have hn : 0 ∉ t := by
    intro h
    obtain ⟨i,_,e⟩ := mem_image.mp h
    omega
  have h₀ : b 0 = 1 := by
    simp only [b, TailSubsets.empty g (fun r hr => hk.trans_le (hg r hr)), Nat.cast_one,
      pow_zero, mul_one]
  have e : ∑ j ∈ insert 0 t, b j =
      1 + w^k * (∑ i ∈ s, (choices g (k+2*i):ℝ) * w^(2*i)) := by
    rw [sum_insert hn,h₀,mul_sum]
    congr 1
    unfold t
    rw [sum_image (by intro i _ j _ he; dsimp at he; omega)]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [b]
    rw [pow_add]
    ring
  rw [← e]
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj
    rw [mem_range]
    rcases mem_insert.mp hj with rfl | hj
    · omega
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact hs i hi
  · intro j _ _
    dsimp only [b]
    positivity
theorem one_side (g : List ℕ) (p k n : ℕ) (hk : 0 < k)
    (hg : ∀ r ∈ g, k ≤ r) (hn : g.length ≤ n) {w : ℝ}
    (hp : 0 < w) (hw : w ≤ 1) :
    w^k * (∑ i ∈ range p, (choices g (k+2*i):ℝ) * w^(2*i)) ≤ exp (n*w^k)-1 := by
  have hi := image g (range p) k (k+2*p+1) hk (by omega)
    (fun i h => by have := mem_range.mp h; omega) hg hp
  have b := hi.trans (bound g _ k hg hp hw)
  have h : (1+w^k)^g.length ≤ exp (n*w^k) := by
    calc
      _ ≤ (exp (w^k))^g.length := pow_le_pow_left₀ (by positivity)
        (by linarith [add_one_le_exp (w^k)]) _
      _ ≤ _ := by
        rw [← exp_natCast_mul]
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity))
  linarith
theorem both (l r : List ℕ) (p k n : ℕ) (hk : 0 < k)
    (hl : ∀ i ∈ l, k ≤ i) (hr : ∀ i ∈ r, k ≤ i)
    (h₁ : l.length ≤ n) (h₂ : r.length ≤ n) {w : ℝ}
    (hp : 0 < w) (hw : w ≤ 1) :
    (∑ i ∈ range p, |diff l r (k+2*i)| * w^(2*i)) ≤ 2*(exp (n*w^k)-1)/w^k := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  have b : (∑ i ∈ range p, |diff l r (k+2*i)| * w^(2*i)) ≤
      ∑ i ∈ range p, ((choices l (k+2*i):ℝ)*w^(2*i) + (choices r (k+2*i):ℝ)*w^(2*i)) := by
    apply sum_le_sum
    intro i _
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold diff
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg _)])
  rw [sum_add_distrib] at b
  apply (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ w^k)).trans
  rw [mul_add,two_mul]
  exact add_le_add (one_side l p k n hk hl h₁ hp hw) (one_side r p k n hk hr h₂ hp hw)
theorem linear (l r : List ℕ) (p k n : ℕ) (hk : 0 < k)
    (hl : ∀ i ∈ l, k ≤ i) (hr : ∀ i ∈ r, k ≤ i)
    (h₁ : l.length ≤ n) (h₂ : r.length ≤ n) {w : ℝ}
    (hp : 0 < w) (hw : w ≤ 1) (hs : (n:ℝ)*w^k ≤ 1) :
    (∑ i ∈ range p, |diff l r (k+2*i)| * w^(2*i)) ≤ 2 * exp 1 * n := by
  apply (both l r p k n hk hl hr h₁ h₂ hp hw).trans
  let x := (n:ℝ)*w^k
  have h₃ : exp x - 1 ≤ x * exp 1 := by
    have v := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
    rw [← exp_add, neg_add_cancel, exp_zero] at v
    have b : 0 ≤ x := by unfold x; positivity
    have u := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show x ≤ 1 from hs)) b
    linarith
  rw [div_le_iff₀ (by positivity)]
  dsimp only [x] at h₃
  linarith
theorem length_scale {v : ℝ} (hp : 0 < v) (hv : v < 1)
    {n k : ℕ} (hn : 0 < n) (hl : log n / (-log v) ≤ k)
    {w : ℝ} (hw : 0 < w) (hle : w ≤ v) :
    (n:ℝ)*w^k ≤ 1 := by
  have e := (div_le_iff₀ (neg_pos.mpr (log_neg hp hv))).mp hl
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hle k) p.le).trans
  have h := exp_le_exp.mpr (show log n + (k:ℝ)*log v ≤ 0 by linarith)
  rwa [exp_add,exp_natCast_mul,exp_log hp,exp_log p,exp_zero] at h
end
end Coupon.SubsetMass
namespace Coupon.LongBounds
open Real Filter LogSwitch ContrastField TailKernel TailTrace WindowMass
noncomputable section
theorem parameter {t : ℝ} (ht : log 13 ≤ t) :
    let y := exp t-1
    0 < y ∧ ∃ w : ℝ, 0 < w ∧ w ≤ 1/8 ∧ V y = -w * U y ∧ y = U y^2*w := by
  have hp : 13 ≤ exp t := by simpa only [exp_log (by norm_num : (0:ℝ)<13)] using exp_le_exp.mpr ht
  let y := exp t-1
  have hy : 12 ≤ y := by dsimp [y]; linarith
  have p : 0 < y := by linarith
  obtain ⟨a,b,_⟩ := root_bounds p
  obtain ⟨s,e,_⟩ := root_relations p
  have h : y ≤ U y := by linarith
  refine ⟨p,y/U y^2,by positivity,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · change V y = -(y/U y^2) * U y
    field_simp
    linarith
  · change y = U y^2*(y/U y^2)
    field_simp
theorem normalized (g : List ℕ) (m j : ℕ) (hs : 2*j ≤ m) (he : m%2 = 0)
    {w t : ℝ} (hy : 0 < exp t-1) (hv : V (exp t-1) = -w * U (exp t-1))
    (hu : exp t-1 = U (exp t-1)^2*w) :
    Bfun g j (m-2*j) t =
    (Coupon.coverProduct (exp t-1) g * U (exp t-1)^m) * w^j * extra w (m-2*j) := by
  have h := base_eq g m j hs he hy hv hu
  simp only [ContrastField.base,TailWords.same_product,TailWords.same_cycle] at h
  exact h
theorem local_bound (g : List ℕ) (m k i : ℕ) (hs : 2*(k+2*i) ≤ m) (he : m%2=0)
    (hg : ∀ j ∈ g, j%2=0) {w t : ℝ} (hy : 0 < exp t-1)
    (hp : 0 < w) (hw : w ≤ 1) (hv : V (exp t-1) = -w * U (exp t-1))
    (hu : exp t-1 = U (exp t-1)^2*w) :
    Bfun g (k+2*i) (m-2*(k+2*i)) t ≤
      w^(2*i) * (2 * Bfun g k (m-2*k) t) := by
  have p := scale hy hp.le hv g hg m
  rw [TailWords.same_product] at p
  have e (d : ℕ) : 1 ≤ extra w d ∧ extra w d ≤ 2 := by
    unfold extra
    split
    · norm_num
    · have a := pow_le_one₀ hp.le hw (n:=d)
      have b := pow_nonneg hp.le d
      constructor <;> linarith
  rw [normalized g m (k+2*i) hs he hy hv hu, normalized g m k (by omega) he hy hv hu,pow_add]
  have q : extra w (m-2*(k+2*i)) ≤ 2*extra w (m-2*k) :=
    (e _).2.trans (by linarith [(e (m-2*k)).1])
  exact (mul_le_mul_of_nonneg_left q (by positivity)).trans_eq (by ring)
theorem total (n k : ℕ) (g l r : List ℕ) (hg : ∀ i ∈ g, i%2=0)
    (hl : ∀ i ∈ l, k ≤ i) (hr : ∀ i ∈ r, k ≤ i)
    (h₁ : l.length ≤ n) (h₂ : r.length ≤ n)
    (hn : 0 < n) (hk : 0 < k) (hs : 2*k ≤ l.sum) (he : l.sum%2=0)
    {t : ℝ} (ht : log 13 ≤ t) (hL : log n / (-log (1/8)) ≤ k) :
    (∑ i ∈ Finset.range ((l.sum-2*k)/4+1),
      |TailSubsets.diff l r (k+2*i)| * Bfun g (k+2*i) (l.sum-2*(k+2*i)) t) ≤
    4 * exp 1 * n * Bfun g k (l.sum-2*k) t := by
  obtain ⟨hy,w,hp,hw,hv,hu⟩ := parameter ht
  have h := SubsetMass.length_scale (by norm_num : (0:ℝ)<1/8) (by norm_num) hn hL hp hw
  have q := SubsetMass.linear l r ((l.sum-2*k)/4+1) k n hk hl hr h₁ h₂ hp
    (by linarith) h
  have tp : 0 < t := (log_pos (by norm_num : (1:ℝ) < 13)).trans_le ht
  have bp := TiltBounds.positive g k (l.sum-2*k) tp
  have u := mul_le_mul_of_nonneg_right q
    (by positivity : 0 ≤ 2*Bfun g k (l.sum-2*k) t)
  rw [Finset.sum_mul] at u
  apply le_trans _ (u.trans_eq (by ring))
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_assoc]
  have hi' := Finset.mem_range.mp hi
  exact mul_le_mul_of_nonneg_left (local_bound g l.sum k i (by omega) he hg hy hp
    (by linarith) hv hu) (abs_nonneg _)
end
end Coupon.LongBounds
namespace Coupon.LongCut
open Real Finset TailTrace TailKernel WindowMass WindowRatios TailSubsets
noncomputable section
theorem expand (n p : ℕ) (U : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (t : ℝ) :
    cut n (fun d => ∑ i ∈ range p, a i * U i d) t =
      ∑ i ∈ range p, a i * cut n (U i) t := by
  unfold cut term
  simp_rw [sum_mul,Finset.sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro d _
  ring
theorem signed (n p : ℕ) (U : ℕ → ℕ → ℝ) (a E : ℕ → ℝ) (t : ℝ)
    (h : ∀ i ∈ range p, 0 ≤ E i - cut n (U i) t ∧ E i - cut n (U i) t ≤ loss n * E i) :
    |(∑ i ∈ range p, a i * E i) - cut n (fun d => ∑ i ∈ range p, a i * U i d) t| ≤
      loss n * (∑ i ∈ range p, |a i| * E i) := by
  rw [expand,← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (h i hi).1,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i hi).2 (abs_nonneg _)
theorem difference (n k : ℕ) (g l r : List ℕ) (hg : ∀ i ∈ g, i%2=0)
    (hl : TailDifference.good l k) (hr : TailDifference.good r k)
    (h₁ : l.length ≤ n) (h₂ : r.length ≤ n)
    (hn : 0 < n) (hk : 0 < k) (hs : 2*k ≤ l.sum) (he : l.sum%2=0)
    (eq : n = l.sum+g.sum) (eq' : r.sum=l.sum) (ek : k%2=0)
    {t : ℝ} (ht : log 13 ≤ t) (ht' : t ≤ log 33) (hL : log n / (-log (1/8)) ≤ k) :
    |TailDifference.value g l r t - cut n (TailDifference.sum g l r k) t| ≤
      loss n * (4 * exp 1 * n * Bfun g k (l.sum-2*k) t) := by
  let j (i : ℕ) := k+2*i
  let z (i : ℕ) := l.sum-2*j i
  let a (i : ℕ) := diff l r (j i)
  let M := (l.sum-2*k)/4+1
  let U (i : ℕ) := K g (j i) (z i)
  let E (i : ℕ) := Bfun g (j i) (z i) t
  have ev : TailDifference.value g l r t = ∑ i ∈ range M, a i * E i := by
    dsimp only [TailDifference.value]
    rw [TailPair.real_difference l r k eq' hk ek hs (fun i hi => (hl i hi).1)
      (fun i hi => (hr i hi).1) (fun i hi => (hl i hi).2) (fun i hi => (hr i hi).2), mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp only [E,a,z,j,Bfun]
    ring
  have ec : TailDifference.sum g l r k = fun d => ∑ i ∈ range M, a i * U i d := by
    funext d
    simp only [TailDifference.sum,TailSign.sequence,TailKernel.coefficient,M,a,U,z,j]
  rw [ev,ec]
  apply (signed n M U a E t ?_).trans
  · exact mul_le_mul_of_nonneg_left
      (LongBounds.total n k g l r hg (fun i hi => (hl i hi).1)
        (fun i hi => (hr i hi).1) h₁ h₂ hn hk hs he ht hL) (by unfold loss; positivity)
  intro i hi
  have h := mem_range.mp hi
  dsimp only [M] at h
  exact WindowMass.kernel g (j i) (z i) n (by unfold z j; omega) ht ht'
theorem extract (n : ℕ) (W Z : ℕ → ℝ) (t A B δ ε : ℝ) (ht : 0 < t)
    (hb : 0 < B) (hd : 0 ≤ δ) (hz : ∀ d ∈ grid n, 0 < Z d) (hu : cut n Z t ≤ B)
    (he : |A - cut n W t| ≤ ε * B) (h : δ + ε < |A|/B) :
    ∃ d ∈ grid n, δ ≤ |W d|/Z d := by
  by_contra! H
  have le : |cut n W t| ≤ δ * cut n Z t := by
    rw [cut,cut,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun d h₁ => ?_
    have q := (div_lt_iff₀ (hz d h₁)).mp (H d h₁)
    rw [term,term,abs_div,abs_mul,abs_of_pos (by positivity : 0 < t^d),
      abs_of_pos (by positivity : 0 < (d.factorial:ℝ)),← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right q.le (by positivity)) (by positivity)
  have ll := le.trans (mul_le_mul_of_nonneg_left hu hd)
  have v := (lt_div_iff₀ hb).mp h
  have u : |A| ≤ |A-cut n W t| + |cut n W t| := by
    simpa only [sub_add_cancel] using abs_add_le (A-cut n W t) (cut n W t)
  nlinarith
theorem slack :
    ∀ᶠ n : ℕ in Filter.atTop,
    1/(n:ℝ)^11 + loss n * (4*exp 1*n) < 1/(2*(n:ℝ)^10) := by
  have hp : 0 < 1/(16*exp 1) := by positivity
  filter_upwards [small 11 hp, Filter.eventually_ge_atTop 8] with n h hn
  have np : (8:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  rw [Real.rpow_neg p.le, show (11:ℝ) = (11:ℕ) by norm_num,Real.rpow_natCast] at h
  apply lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ 4*exp 1*n)))
  field_simp
  linarith
end
end Coupon.LongCut
namespace Coupon.LongSignal
open Filter Real TailTrace TailKernel WindowMass Unions
noncomputable section
theorem enough (A B : List ℕ) (k : ℕ) (hk : 0 < k) (h : A.count k ≠ B.count k)
    (ha : TailDifference.good (A.diff B) k) (hb : TailDifference.good (B.diff A) k)
    (e : (B.diff A).sum=(A.diff B).sum) : 2*k ≤ (A.diff B).sum := by
  rcases lt_or_gt_of_ne h with l | l
  · rw [← e]
    exact TailFinish.size _ _ k e.symm hk hb ha (by rw [List.count_diff]; omega)
      (by rw [List.count_diff]; omega)
  · exact TailFinish.size _ _ k e hk ha hb (by rw [List.count_diff]; omega)
      (by rw [List.count_diff]; omega)
theorem even_index (A B : List ℕ) (k : ℕ) (ha : admissible A) (hb : admissible B)
    (h : A.count k ≠ B.count k) : k%2=0 := by
  rcases lt_or_gt_of_ne h with l | l
  · exact (hb k (List.count_pos_iff.mp (by omega))).1
  · exact (ha k (List.count_pos_iff.mp (by omega))).1
theorem long :
    ∀ᶠ n : ℕ in atTop, ∀ (A B : List ℕ) (k : ℕ), admissible A → admissible B →
      A.sum = n → B.sum = n → 0 < k → log n / (-log (1/8)) ≤ k →
      (∀ i < k, A.count i = B.count i) → A.count k ≠ B.count k →
      ∃ d ∈ grid n,
        let C := K (ContrastLists.common A B) k ((A.diff B).sum-2*k) d
        0 < C ∧ 1/(n:ℝ)^11 ≤ |(successes A d : ℝ) - successes B d| / C := by
  filter_upwards [LongCut.slack,eventually_ge_atTop 8] with n hδ hn
  intro A B k ha hb ea eb hk hL hc hne
  have np : 0 < n := by omega
  let g := ContrastLists.common A B
  let l := A.diff B
  let r := B.diff A
  obtain ⟨pa,pb⟩ := ContrastLists.split A B
  have hg (i : ℕ) (hi : i ∈ g) := (ha i (List.diff_subset _ _ hi)).1
  have hl := TailFinish.lower A B k ha hc
  have hr := TailFinish.lower B A k hb (fun i hi => (hc i hi).symm)
  have e₁ : n = l.sum + g.sum := by
    rw [← ea,pa.sum_eq,List.sum_append,add_comm]
  have e₂ : r.sum = l.sum := by
    have x : n = r.sum+g.sum := by rw [← eb,pb.sum_eq,List.sum_append,add_comm]
    omega
  have hs := enough A B k hk hne hl hr e₂
  have ek := even_index A B k ha hb hne
  have a := ContrastLists.length_bound l k hl
  have b := ContrastLists.length_bound r k hr
  have h₁ : l.length ≤ n := (Nat.le_mul_of_pos_left _ hk).trans (a.1.trans (by omega))
  have h₂ : r.length ≤ n := (Nat.le_mul_of_pos_left _ hk).trans (b.1.trans (by omega))
  obtain ⟨t,ht,ht',_,_,_,_,bd⟩ :=
    ContrastLists.detect hn hk A B (fun i hi => (ha i hi).1) (fun i hi => (hb i hi).1)
      ea eb hc hne
  let q := l.sum-2*k
  have eq : n = 2*k+q+g.sum := by
    change 2*k ≤ l.sum at hs
    unfold q
    omega
  have te : 0 < t := (log_pos (by norm_num : (1:ℝ)<13)).trans_le ht
  have v : 1/(2*(n:ℝ)^10) ≤ |TailDifference.value g l r t| / Bfun g k q t := by
    simp only [ContrastField.base,TailWords.same_product,TailWords.same_cycle] at bd
    rw [TailDifference.perm _ pa,TailDifference.perm _ pb,TailDifference.append,
      TailDifference.append, ← mul_sub] at bd
    exact bd
  have eq' : q%2=0 := by unfold q; omega
  have pos (d : ℕ) (hd : d ∈ grid n) := WindowPositive.in_grid g k q n d
    (by omega) eq hg eq' hd
  have herr := LongCut.difference n k g l r hg hl hr h₁ h₂ np hk hs a.2 e₁ e₂ ek ht ht' hL
  have he : |TailDifference.value g l r t - cut n (TailDifference.sum g l r k) t| ≤
      WindowRatios.loss n * (4 * exp 1 * n) * Bfun g k q t := herr.trans_eq (mul_assoc _ _ _).symm
  obtain ⟨d,hd,u⟩ := LongCut.extract n (TailDifference.sum g l r k) (K g k q) t
    _ _ (1/(n:ℝ)^11) _ te (TiltBounds.positive g k q te) (by positivity) pos
    (sub_nonneg.mp (WindowMass.kernel g k q n eq ht ht').1) he (hδ.trans_le v)
  refine ⟨d,hd,pos d hd,?_⟩
  rw [TailDifference.actual A B g l r k d e₂ ha hb pa pb hk ek hs hl hr]
  exact u
end
end Coupon.LongSignal
