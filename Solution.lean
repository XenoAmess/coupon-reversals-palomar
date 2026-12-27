module
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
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
namespace Coupon.SharpRolle
open Filter Set RolleZeros
open scoped Topology
noncomputable section
variable {I : Domains}
theorem sharp {r : ℕ} {H : Frame} (hc : ∀ n, (I n).OrdConnected)
    (hp : ∀ n, ∀ x ∈ I n, 0 < x) (u : Good I r H) :
    ∀ᶠ n in atTop, ∀ a x, Roots (I n) (mix r H a n) (r+1) x → ∀ i ≤ r, a i = 0 := by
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
theorem bound {r : ℕ} {ε : Frame}
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ x ∈ I n, 0 < x)
    (small : ∀ i ≤ r, Small I r (ε i)) :
    ∀ᶠ n in atTop, ∀ (a x : ℕ → ℝ), Roots (I n)
      (fun y => ∑ i ∈ Finset.range (r+1), a i * y^i * (1 + ε i n y)) (r+1) x →
        ∀ i ≤ r, a i = 0 :=
  sharp hc hp (good_errors hp small)
end
end Coupon.SharpRolle
namespace Coupon.DrawGrid
open Set RolleZeros
open scoped Classical
noncomputable section
def Crossing (s : ℕ → ℝ) (a b : ℕ) : Prop :=
  a < b ∧ s a * s b < 0 ∧ ∀ i, a < i → i < b → s i = 0
def Reversal (s : ℕ → ℝ) (b : ℕ) : Prop := ∃ a, Crossing s a b
def InWindow (s : ℕ → ℝ) (L U b : ℕ) : Prop :=
  ∃ a, L ≤ a ∧ Crossing s a b ∧ b ≤ U
variable {s : ℕ → ℝ} {a b c d L U r : ℕ} {J : Set ℝ} {f : ℝ → ℝ} {w : ℕ → ℝ}
theorem ends (h : Crossing s a b) : s a ≠ 0 ∧ s b ≠ 0 := by
  have u := h.2.1.ne
  exact ⟨fun e => u (by rw [e,zero_mul]),fun e => u (by rw [e,mul_zero])⟩
theorem ordered (h : Crossing s a b) (k : Crossing s c d) (lt : b < d) :
    b ≤ c := by
  by_contra! ne
  exact (ends h).2 (k.2.2 b ne lt)
theorem unique (h : Crossing s a b) (k : Crossing s c b) : a = c := by
  rcases lt_trichotomy a c with l|e|l
  · exact ((ends k).1 (h.2.2 _ l k.1)).elim
  · exact e
  · exact ((ends h).1 (k.2.2 _ l h.1)).elim
theorem detect (ab : a < b) (opp : s a * s b < 0) :
    ∃ c d, a ≤ c ∧ Crossing s c d ∧ d ≤ b := by
  have e : ∃ k, a < k ∧ s a * s k < 0 := ⟨b,ab,opp⟩
  let d := Nat.find e
  obtain ⟨ad,h⟩ := Nat.find_spec e
  have z : s a ≠ 0 := fun u => opp.ne (by rw [u,zero_mul])
  let c := Nat.findGreatest (fun k => s k ≠ 0) (d-1)
  have ac : a ≤ c := Nat.le_findGreatest (show a ≤ d-1 by omega) z
  have cd : c ≤ d-1 := Nat.findGreatest_le _
  have nz : s c ≠ 0 := Nat.findGreatest_spec (P := fun k => s k ≠ 0) (by omega : a ≤ d-1) z
  have nn : 0 ≤ s a * s c := by
    rcases ac.eq_or_lt with eq|lt
    · rw [← eq]; exact mul_self_nonneg _
    · by_contra! v
      have l : d ≤ c := Nat.find_min' e ⟨lt,v⟩
      omega
  have pos : 0 < s a * s c := lt_of_le_of_ne nn (mul_ne_zero z nz).symm
  refine ⟨c,d,ac,⟨by omega,?_,?_⟩,Nat.find_min' e ⟨ab,opp⟩⟩
  · apply (mul_lt_mul_iff_right₀ (sq_pos_of_ne_zero z)).mp
    rw [mul_zero,show (s a)^2*(s c*s d) = (s a*s c)*(s a*s d) by ring]
    exact mul_neg_of_pos_of_neg pos h
  · intro k ck kd
    exact by_contra (Nat.findGreatest_is_greatest (P := fun k => s k ≠ 0) (n := d-1) ck (by omega))
def Models (s : ℕ → ℝ) (J : Set ℝ) (f : ℝ → ℝ) (w : ℕ → ℝ) (L U : ℕ) :=
  J.OrdConnected ∧ ContinuousOn f J ∧ StrictAntiOn w (Icc L U) ∧
    ∀ i ∈ Icc L U, w i ∈ J ∧ ∃ t : ℝ, 0 < t ∧ f (w i) = t * s i
theorem root (m : Models s J f w L U) (l : L ≤ a) (u : b ≤ U) (h : Crossing s a b) :
    ∃ y ∈ J, f y = 0 ∧ w b < y ∧ y < w a := by
  have ha : a ∈ Icc L U := ⟨l,h.1.le.trans u⟩
  have hb : b ∈ Icc L U := ⟨l.trans h.1.le,u⟩
  obtain ⟨ma,t,pt,ea⟩ := m.2.2.2 a ha
  obtain ⟨mb,v,pv,eb⟩ := m.2.2.2 b hb
  have le := (m.2.2.1 ha hb h.1).le
  have sub := m.1.out mb ma
  have cont := m.2.1.mono sub
  have n : f (w b)*f (w a) < 0 := by
    rw [ea,eb,show v*s b*(t*s a) = (v*t)*(s a*s b) by ring]
    exact mul_neg_of_pos_of_neg (mul_pos pv pt) h.2.1
  have z : (0:ℝ) ∈ f '' Ioo (w b) (w a) := by
    rcases mul_neg_iff.mp n with q|q
    · exact intermediate_value_Ioo' le cont ⟨q.2,q.1⟩
    · exact intermediate_value_Ioo le cont ⟨q.1,q.2⟩
  obtain ⟨y,hy,e⟩ := z
  exact ⟨y,sub (Ioo_subset_Icc_self hy),e,hy⟩
theorem list_roots (m : Models s J f w L U) (p : ℕ) (x : ℕ → ℕ)
    (mem : ∀ i < p, InWindow s L U (x i)) (lt : ∀ i, i+1 < p → x (i+1) < x i) :
    ∃ y, Roots J f p y ∧ ∀ i < p, ∃ a, L ≤ a ∧ Crossing s a (x i) ∧
      w (x i) < y i ∧ y i < w a := by
  have pick (i : ℕ) : ∃ t, i < p → (t ∈ J ∧ f t = 0) ∧
      ∃ a, L ≤ a ∧ Crossing s a (x i) ∧ w (x i) < t ∧ t < w a := by
    by_cases h : i < p
    · obtain ⟨a,ha,k,u⟩ := mem i h
      obtain ⟨t,ht,e,l,r⟩ := root m ha u k
      exact ⟨t,fun _ => ⟨⟨ht,e⟩,a,ha,k,l,r⟩⟩
    · exact ⟨0,fun t => (h t).elim⟩
  choose y hy using pick
  refine ⟨y,⟨fun i hi => (hy i hi).1,?_⟩,fun i hi => (hy i hi).2⟩
  intro i hi
  obtain ⟨a,ha,k,_,h⟩ := (hy i (by omega)).2
  obtain ⟨b,hb,j,l,_⟩ := (hy (i+1) hi).2
  have e := ordered j k (lt i hi)
  obtain ⟨_,_,_,u⟩ := mem i (by omega)
  have au := k.1.le.trans u
  exact h.trans_le ((m.2.2.1.antitoneOn
    (show x (i+1) ∈ Icc L U from ⟨hb.trans j.1.le,e.trans au⟩)
    ⟨ha,au⟩ e).trans l.le)
def AtMost (J : Set ℝ) (f : ℝ → ℝ) (r : ℕ) := ∀ y, ¬ Roots J f (r+1) y
theorem near (m : Models s J f w L U) (bound : AtMost J f r) (u : b ≤ U)
    (low : L + (r+1) ≤ b) (h : Crossing s a b) : b ≤ a + (r+1) := by
  by_contra! large
  apply bound (fun i => w (b-1-i))
  constructor
  · intro i hi
    have sub := m.2.2.2 (b-1-i) ⟨by omega,by omega⟩
    obtain ⟨t,_,e⟩ := sub.2
    exact ⟨sub.1,by rw [e,h.2.2 _ (by omega) (by omega),mul_zero]⟩
  · intro i hi
    exact m.2.2.1 ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega)
theorem in_band (m : Models s J f w L U) (bound : AtMost J f r)
    (tail : ∀ i, U ≤ i → 0 < s i) (low : L + (r+1) ≤ b) (h : Crossing s a b) :
    L ≤ a ∧ b ≤ U ∧ b ≤ a + (r+1) := by
  have u : b ≤ U := by
    by_contra! l
    by_cases k : U ≤ a
    · exact (not_lt_of_ge (mul_pos (tail a k) (tail b l.le)).le) h.2.1
    · exact (tail U le_rfl).ne' (h.2.2 _ (by omega) l)
  have dist := near m bound u low h
  exact ⟨by omega,u,dist⟩
theorem from_end (m : Models s J f w L U) (bound : AtMost J f r)
    (tail : ∀ i, U ≤ i → 0 < s i) (p : ℕ) (x : ℕ → ℕ)
    (mem : ∀ i < p, L + (r+1) ≤ x i ∧ Reversal s (x i))
    (lt : ∀ i, i+1 < p → x (i+1) < x i) :
    ∃ y, Roots J f p y ∧ ∀ i < p, ∃ a, Crossing s a (x i) ∧
      x i ≤ a + (r+1) ∧ w (x i) < y i ∧ y i < w a := by
  have all (i : ℕ) (hi : i < p) : InWindow s L U (x i) := by
    obtain ⟨l,a,h⟩ := mem i hi
    obtain ⟨ha,u,_⟩ := in_band m bound tail l h
    exact ⟨a,ha,h,u⟩
  obtain ⟨y,hy,h⟩ := list_roots m p x all lt
  refine ⟨y,hy,?_⟩
  intro i hi
  obtain ⟨a,_,ha,q⟩ := h i hi
  exact ⟨a,ha,(in_band m bound tail (mem i hi).1 ha).2.2,q⟩
theorem upper (m : Models s J f w L U) (bound : AtMost J f r)
    (tail : ∀ i, U ≤ i → 0 < s i) (x : ℕ → ℕ)
    (mem : ∀ i < r+1, L + (r+1) ≤ x i ∧ Reversal s (x i))
    (lt : ∀ i, i+1 < r+1 → x (i+1) < x i) : False := by
  obtain ⟨y,hy,_⟩ := from_end m bound tail _ x mem lt
  exact bound y hy
theorem cardinal (m : Models s J f w L U) (bound : AtMost J f r)
    (tail : ∀ i, U ≤ i → 0 < s i) (S : Finset ℕ)
    (sub : ∀ b ∈ S, L + (r+1) ≤ b ∧ Reversal s b) : S.card ≤ r := by
  by_contra! large
  let emb := S.orderEmbOfFin (rfl : S.card = S.card)
  let x := fun i : ℕ => if h : i < r+1 then emb ⟨r-i,by omega⟩ else 0
  apply upper m bound tail x
  · intro i hi
    apply sub
    simp only [x,dite_eq_left hi]
    exact S.orderEmbOfFin_mem _ _
  · intro i hi
    simp only [x,dite_eq_left hi,dite_eq_left (show i < r+1 by omega)]
    exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
theorem at_most_tail (m : Models s J f w L U) (bound : AtMost J f r)
    (tail : ∀ i, U ≤ i → 0 < s i) (B : ℕ) (low : L + (r+1) ≤ B) :
    ∃ S : Finset ℕ, S.card ≤ r ∧ ∀ b, b ∈ S ↔ B ≤ b ∧ Reversal s b := by
  let S := (Finset.Icc B U).filter (Reversal s)
  have exactS (b : ℕ) : b ∈ S ↔ B ≤ b ∧ Reversal s b := by
    constructor
    · intro v
      obtain ⟨i,e⟩ := Finset.mem_filter.mp v
      exact ⟨(Finset.mem_Icc.mp i).1,e⟩
    · rintro ⟨le,a,h⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨le,(in_band m bound tail (low.trans le) h).2.1⟩,a,h⟩
  refine ⟨S,cardinal m bound tail S ?_,exactS⟩
  intro b hb
  obtain ⟨l,v⟩ := (exactS b).mp hb
  exact ⟨low.trans l,v⟩
theorem at_most_window (m : Models s J f w L U) (bound : AtMost J f r) :
    ((Finset.Icc L U).filter (InWindow s L U)).card ≤ r := by
  let S := (Finset.Icc L U).filter (InWindow s L U)
  change S.card ≤ r
  by_contra! large
  let emb := S.orderEmbOfFin (rfl : S.card = S.card)
  let x := fun i : ℕ => if h : i < r+1 then emb ⟨r-i,by omega⟩ else 0
  have mem (i : ℕ) (hi : i < r+1) : InWindow s L U (x i) := by
    have h : x i ∈ S := by
      simp only [x,dite_eq_left hi]
      exact S.orderEmbOfFin_mem _ _
    exact (Finset.mem_filter.mp h).2
  have lt (i : ℕ) (hi : i+1 < r+1) : x (i+1) < x i := by
    simp only [x,dite_eq_left hi,dite_eq_left (show i < r+1 by omega)]
    exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
  obtain ⟨y,hy,_⟩ := list_roots m _ x mem lt
  exact bound y hy
end
end Coupon.DrawGrid
namespace Coupon.WindowGrid
open Set DrawGrid RolleZeros Filter Real
open scoped Topology Classical
noncomputable section
def center (r n d : ℕ) := 2*(d:ℝ)/n - log n / r
def start (r n : ℕ) (a : ℝ) := ⌈(a + log n / r)*n/2⌉₊
theorem cutoff {n : ℕ} (hn : 0 < n) (r d : ℕ) (a : ℝ) :
    start r n a ≤ d ↔ a ≤ center r n d := by
  rw [start,Nat.ceil_le,center,le_sub_iff_add_le,le_div_iff₀ (by positivity : (0:ℝ) < n)]
  constructor <;> intro h <;> linarith
theorem enlarged {n r d : ℕ} (hn : 2*(r+1) ≤ n) {a : ℝ} (large : 1 ≤ a + log n / r)
    (h : a ≤ center r n d) :
    start r n (a-1) + (r+1) ≤ d := by
  have p : 0 < n := by omega
  have c : 2*((r:ℝ)+1) ≤ n := by exact_mod_cast hn
  by_cases k : r+1 ≤ d
  · suffices start r n (a-1) ≤ d-(r+1) by omega
    rw [start,Nat.ceil_le,Nat.cast_sub k,Nat.cast_add,Nat.cast_one]
    rw [← cutoff p,start,Nat.ceil_le] at h
    linarith
  · have lt : (d:ℝ) < (r:ℝ)+1 := by exact_mod_cast lt_of_not_ge k
    rw [← cutoff p,start,Nat.ceil_le] at h
    nlinarith [mul_le_mul_of_nonneg_right large (Nat.cast_nonneg (α := ℝ) n)]
theorem spacing {s : ℕ → ℝ} {n r a b : ℕ} (hn : 0 < n) (h : Crossing s a b) (d : b ≤ a+(r+1)) :
    0 < center r n b - center r n a ∧
      center r n b - center r n a ≤ 2*((r:ℝ)+1)/n := by
  rw [center,center,sub_sub_sub_cancel_right,← sub_div]
  have p : (0:ℝ) < n := by positivity
  have z : (a:ℝ) < b := by exact_mod_cast h.1
  have v : (b:ℝ) ≤ a+((r:ℝ)+1) := by exact_mod_cast d
  exact ⟨div_pos (by linarith) p,div_le_div_of_nonneg_right (by linarith) p.le⟩
def model (r : ℕ) (ε : Frame) (n : ℕ) (A : ℕ → ℝ) (w : ℝ) :=
  ∑ i ∈ Finset.range (r+1), A i * w^i * (1 + ε i n w)
theorem analytic {I : Domains} {r : ℕ} {ε : Frame} (hr : 0 < r)
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ x ∈ I n, 0 < x)
    (small : ∀ i ≤ r, Small I r (ε i)) :
    ∀ᶠ n in atTop, ∀ A : ℕ → ℝ, A 0 ≠ 0 →
      ContinuousOn (model r ε n A) (I n) ∧ AtMost (I n) (model r ε n A) r := by
  have du : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (r+1), ∀ y ∈ I n,
      DifferentiableAt ℝ (ε i n) y := by
    apply (eventually_all_finset _).mpr
    intro i hi
    exact (along_iff I _).mp ((small i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).2 0 hr)
  filter_upwards [du,SharpRolle.bound hc hp small] with n hn h
  intro A ha
  refine ⟨?_,fun y hy => ha (h A y hy 0 (Nat.zero_le _))⟩
  unfold model
  apply continuousOn_finsetSum
  intro i hi
  apply ContinuousOn.mul ((continuous_const.mul (continuous_id.pow _)).continuousOn)
  exact continuousOn_const.add (continuousOn_of_forall_continuousAt fun y hy =>
    (hn i hi y hy).continuousAt)
theorem threshold {r : ℕ} (hr : 0 < r) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ start r n (a-1) + (r+1) ≤ start r n a := by
  have l : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2*(r+1)),l.eventually
    (eventually_ge_atTop ((1-a)*(r:ℝ)))] with n hn h
  have p : 0 < n := by omega
  have q := (le_div_iff₀ (by positivity : (0:ℝ) < r)).mpr h
  exact ⟨p,enlarged hn (by linarith) ((cutoff p _ _ _).mp le_rfl)⟩
theorem window {I : Domains} {r : ℕ} {ε : Frame} (hr : 0 < r)
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ x ∈ I n, 0 < x)
    (small : ∀ i ≤ r, Small I r (ε i)) (a : ℝ) :
    ∀ᶠ n in atTop, ∀ (A s : ℕ → ℝ) (U : ℕ) (w : ℕ → ℝ), A 0 ≠ 0 →
      StrictAntiOn w (Icc (start r n (a-1)) U) →
      (∀ i ∈ Icc (start r n (a-1)) U, w i ∈ I n ∧
        ∃ t : ℝ, 0 < t ∧ model r ε n A (w i) = t * s i) →
      (∀ i, U ≤ i → 0 < s i) →
      (∃ S : Finset ℕ, S.card ≤ r ∧ ∀ b, b ∈ S ↔ a ≤ center r n b ∧ Reversal s b) ∧
      (∀ p (x : ℕ → ℕ), (∀ i < p, a ≤ center r n (x i) ∧ Reversal s (x i)) →
        (∀ i, i+1 < p → x (i+1) < x i) →
        ∃ y, Roots (I n) (model r ε n A) p y ∧ ∀ i < p, ∃ k, Crossing s k (x i) ∧
          center r n (x i)-center r n k ≤ 2*((r:ℝ)+1)/n ∧ w (x i) < y i ∧ y i < w k) := by
  filter_upwards [threshold hr a,analytic hr hc hp small] with n hn h
  intro A s U w hA dec m tail
  obtain ⟨cont,z⟩ := h A hA
  have modl : Models s (I n) (model r ε n A) w (start r n (a-1)) U :=
    ⟨hc n,cont,dec,m⟩
  constructor
  · obtain ⟨S,u,v⟩ := at_most_tail modl z tail _ hn.2
    exact ⟨S,u,fun b => by rw [v,cutoff hn.1]⟩
  · intro p x hx lt
    obtain ⟨y,hy,q⟩ := from_end modl z tail p x (fun i hi =>
      ⟨hn.2.trans ((cutoff hn.1 _ _ _).mpr (hx i hi).1),(hx i hi).2⟩) lt
    refine ⟨y,hy,?_⟩
    intro i hi
    obtain ⟨k,v,d,b⟩ := q i hi
    exact ⟨k,v,(spacing hn.1 v d).2,b⟩
end
end Coupon.WindowGrid
namespace Coupon.LastDraw
open DrawGrid WindowGrid Finset
open scoped Classical
noncomputable section
def Last (s : ℕ → ℝ) {r : ℕ} (x : Fin r → ℕ) : Prop :=
  StrictMono x ∧ (∀ i, Reversal s (x i)) ∧
    ∀ d, Reversal s d → (∀ i, d < x i) ∨ ∃ i, d = x i
theorem identify {s : ℕ → ℝ} {r : ℕ} (x : Fin r → ℕ) (lt : StrictMono x)
    (rev : ∀ i, Reversal s (x i)) {B : ℕ} (lo : ∀ i, B ≤ x i)
    (bound : ∃ S : Finset ℕ, S.card ≤ r ∧ ∀ b, b ∈ S ↔ B ≤ b ∧ Reversal s b) :
    Last s x := by
  obtain ⟨S,c,h⟩ := bound
  have sub : univ.image x ⊆ S := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact (h _).mpr ⟨lo i,rev i⟩
  have e : univ.image x = S := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ lt.injective,card_univ,Fintype.card_fin]
    exact c)
  refine ⟨lt,rev,?_⟩
  intro d hd
  by_cases low : B ≤ d
  · have u := (h d).mpr ⟨low,hd⟩
    rw [← e] at u
    obtain ⟨i,_,hi⟩ := mem_image.mp u
    exact Or.inr ⟨i,hi.symm⟩
  · exact Or.inl fun i => (lt_of_not_ge low).trans_le (lo i)
theorem intervals {s : ℕ → ℝ} {r B : ℕ} (l u : Fin r → ℕ)
    (low : ∀ i, B ≤ l i) (pos : ∀ i, l i < u i)
    (dis : ∀ i j, i < j → u i ≤ l j) (neg : ∀ i, s (l i)*s (u i) < 0)
    (bound : ∃ S : Finset ℕ, S.card ≤ r ∧ ∀ b, b ∈ S ↔ B ≤ b ∧ Reversal s b) :
    ∃ x : Fin r → ℕ, Last s x ∧ ∀ i, l i < x i ∧ x i ≤ u i := by
  choose a x ha using fun i => detect (pos i) (neg i)
  have mem (i : Fin r) : l i < x i ∧ x i ≤ u i :=
    ⟨(ha i).1.trans_lt (ha i).2.1.1,(ha i).2.2⟩
  refine ⟨x,identify x ?_ (fun i => ⟨a i,(ha i).2.1⟩)
    (fun i => (low i).trans (mem i).1.le) bound,mem⟩
  intro i j h
  exact (mem i).2.trans_lt ((dis i j h).trans_lt (mem j).1)
theorem later {s : ℕ → ℝ} {b U : ℕ} (tail : ∀ d, U ≤ d → 0 < s d)
    (h : Reversal s b) (last : ∀ d, b < d → ¬ Reversal s d) : 0 < s b := by
  obtain ⟨a,h⟩ := h
  rcases lt_or_gt_of_ne (ends h).2 with neg|pos
  · have big := tail (U+b+1) (by omega)
    obtain ⟨_,d,l,u,_⟩ := detect (show b < U+b+1 by omega) (mul_neg_of_neg_of_pos neg big)
    exact (last d (l.trans_lt u.1) ⟨_,u⟩).elim
  · exact pos
theorem negated {s : ℕ → ℝ} (b : ℕ) : Reversal (fun d => -s d) b ↔ Reversal s b := by
  simp [Reversal,Crossing]
end
end Coupon.LastDraw
namespace Coupon.GridLimits
open Set Finset Real Filter RolleZeros WindowGrid
open scoped Topology Classical
noncomputable section
variable {r : ℕ} {I : Domains} {φ : ℕ → ℕ}
theorem reindex (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun t : ℕ × ℝ => (φ t.1,t.2)) (along (I ∘ φ)) (along I) := by
  rw [tendsto_def]
  intro s h
  have e : ∀ᶠ n in atTop, ∀ y ∈ I n, (n,y) ∈ s :=
    (along_iff I (fun t => t ∈ s)).mp h
  exact (along_iff (I ∘ φ) (fun t => (φ t.1,t.2) ∈ s)).mpr (hφ.eventually e)
theorem euler (h : RolleZeros.Field) (φ : ℕ → ℕ) (j : ℕ) :
    (eulerD^[j]) (h ∘ φ) = ((eulerD^[j]) h) ∘ φ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    rfl
theorem restrict {h : RolleZeros.Field} (small : Small I r h) (hφ : Tendsto φ atTop atTop) :
    Small (I ∘ φ) r (h ∘ φ) := by
  constructor
  · intro j hj
    rw [euler]
    exact (small.1 j hj).comp (reindex hφ)
  · intro j hj
    rw [euler]
    exact (reindex hφ).eventually (small.2 j hj)
theorem maximum (a : ℕ → ℝ) (r : ℕ) :
    ∃ M, (∃ i ≤ r, |a i| = M) ∧ ∀ i ≤ r, |a i| ≤ M := by
  obtain ⟨i,hi,h⟩ := exists_max_image (range (r+1)) (fun i => |a i|) (by simp)
  exact ⟨|a i|,⟨i,Nat.lt_succ_iff.mp (mem_range.mp hi),rfl⟩,fun k hk =>
    h k (mem_range.mpr (Nat.lt_succ_iff.mpr hk))⟩
theorem select (a u : ℕ → ℕ → ℝ) (M : ℕ → ℝ) (B : ℝ)
    (pos : ∀ n, 1 ≤ M n) (high : ∀ n, ∀ i ≤ r, |a n i| ≤ M n)
    (bound : ∀ᶠ n in atTop, ∀ i < r, u n i ∈ Icc 0 B) :
    ∃ (φ : ℕ → ℕ) (b : ℕ → ℝ) (z : Fin r → ℝ), StrictMono φ ∧
      (∀ i ≤ r, Tendsto (fun n => a (φ n) i / M (φ n)) atTop (𝓝 (b i))) ∧
      (∀ i : Fin r, Tendsto (fun n => u (φ n) i.val) atTop (𝓝 (z i))) := by
  let v (n : ℕ) : (Fin (r+1) → ℝ) × (Fin r → ℝ) :=
    (fun i => a n i.val / M n, fun i => u n i.val)
  let K := Icc (fun _ : Fin (r+1) => (-1:ℝ)) (fun _ => (1:ℝ)) ×ˢ
    Icc (fun _ : Fin r => (0:ℝ)) (fun _ => B)
  have sub : ∀ᶠ n in atTop, v n ∈ K := by
    filter_upwards [bound] with n h
    have p : 0 < M n := lt_of_lt_of_le zero_lt_one (pos n)
    have e (i : Fin (r+1)) : |a n i.val / M n| ≤ 1 := by
      rw [abs_div,abs_of_pos p,div_le_one p]
      exact high n i.val (Nat.lt_succ_iff.mp i.isLt)
    exact ⟨⟨fun i => (abs_le.mp (e i)).1,fun i => (abs_le.mp (e i)).2⟩,
      ⟨fun i => (h _ i.isLt).1, fun i => (h _ i.isLt).2⟩⟩
  have comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨y,_,φ,hφ,t⟩ := comp.tendsto_subseq' sub.frequently
  let b := fun i : ℕ => if h : i ≤ r then y.1 ⟨i,by omega⟩ else 0
  have f : Tendsto (fun n => (v (φ n)).1) atTop (𝓝 y.1) := (continuous_fst.tendsto y).comp t
  have g : Tendsto (fun n => (v (φ n)).2) atTop (𝓝 y.2) := (continuous_snd.tendsto y).comp t
  refine ⟨φ,b,y.2,hφ,?_,fun i => tendsto_pi_nhds.mp g i⟩
  intro i hi
  rw [show b i = y.1 ⟨i,Nat.lt_succ_iff.mpr hi⟩ by simp [b,hi]]
  exact tendsto_pi_nhds.mp f ⟨i,Nat.lt_succ_iff.mpr hi⟩
theorem compact {ε : Frame} {a u : ℕ → ℕ → ℝ} {k : ℕ → ℝ} {B : ℝ}
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ y ∈ I n, 0 < y)
    (bounded : ∀ n, ∀ y ∈ I n, y ≤ B)
    (small : ∀ i ≤ r, Small I r (ε i))
    (lower : ∀ n, 1 ≤ |a n 0|) (short : ∀ n, 4 ≤ k n)
    (upper : ∀ n, (k n + 2*r)*|a n r| ≤ 1)
    (roots : ∀ᶠ n in atTop, Roots (I n) (model r ε n (a n)) r (u n)) :
    ∃ (φ : ℕ → ℕ) (z : Fin r → ℝ) (C : ℝ), StrictMono φ ∧
      (∀ i : Fin r, Tendsto (fun n => u (φ n) i.val) atTop (𝓝 (z i))) ∧
      (∀ i, 0 < z i) ∧ 4 + 2*(r:ℝ) ≤ ∏ i, z i ∧
      ∀ᶠ n in atTop, k (φ n) ≤ C ∧ ∀ i ≤ r, |a (φ n) i| ≤ C := by
  choose M hM using fun n => maximum (a n) r
  have p (n : ℕ) : 1 ≤ M n := (lower n).trans ((hM n).2 0 (Nat.zero_le _))
  have box : ∀ᶠ n in atTop, ∀ i < r, u n i ∈ Icc 0 B := by
    filter_upwards [roots] with n h
    intro i hi
    exact ⟨(hp n _ (h.1 i hi).1).le,bounded n _ (h.1 i hi).1⟩
  obtain ⟨φ,b,z,inc,v,w⟩ := select a u M B p (fun n => (hM n).2) box
  let η : Frame := fun i n => ε i (φ n)
  have sm (i : ℕ) (hi : i ≤ r) : Small (I ∘ φ) r (η i) :=
    restrict (small i hi) inc.tendsto_atTop
  have rz : ∀ᶠ n in atTop, Roots ((I ∘ φ) n)
      (mix r (fun i n y => 1 + η i n y) (fun i => a (φ n) i / M (φ n)) n) r (u (φ n)) := by
    filter_upwards [inc.tendsto_atTop.eventually roots] with n h
    exact LimitPolynomial.scale_roots (r := r) (n := φ n) (H := fun i n y => 1 + ε i n y)
      (a := a (φ n)) (M (φ n)) h
  obtain ⟨lead,_,nz,eq,bd,ev⟩ := LimitPolynomial.normalized_limits (I := I ∘ φ) (a := a ∘ φ)
    (u := u ∘ φ) (M := M ∘ φ) (k := k ∘ φ) (z := z) (fun n => hc (φ n))
    (fun n => hp (φ n)) sm (fun n => p (φ n)) (fun n => (hM (φ n)).1)
    (fun n => lower (φ n)) (fun n => short (φ n)) (fun n => upper (φ n)) v rz w
  have pos (i : Fin r) : 0 < z i :=
    lt_of_le_of_ne (ge_of_tendsto (w i) ((inc.tendsto_atTop.eventually box).mono
      fun n h => (h _ i.isLt).1)) (nz i).symm
  refine ⟨φ,z,2 / |b r|,inc,w,pos,?_,?_⟩
  · simp only [abs_of_pos (pos _)] at eq
    apply (mul_le_mul_iff_right₀ (abs_pos.mpr lead)).mp
    rw [eq,mul_comm]
    exact bd
  · filter_upwards [ev] with n h
    exact ⟨h.2,fun i hi => ((hM (φ n)).2 i hi).trans h.1⟩
end
end Coupon.GridLimits
namespace Coupon.ScaleLimits
open Real Filter WindowGrid DrawGrid GridLimits RolleZeros
open scoped Topology Classical
noncomputable section
def tau (n : ℕ) (k : ℝ) := (n:ℝ)/(n-k)
def coord (r n : ℕ) (k : ℝ) (d : ℕ) :=
  exp (log n / r - 2*tau n k*((d:ℝ)/n))
variable {n r a b : ℕ} {k : ℝ}
theorem value (hn : 0 < n) (r : ℕ) (k : ℝ) (d : ℕ) :
    coord r n k d = (n:ℝ)^((1:ℝ)/r)*exp (-2*tau n k*((d:ℝ)/n)) := by
  rw [coord,Real.rpow_def_of_pos (by positivity : (0:ℝ) < n),← exp_add]
  congr 1
  ring
theorem ratio (hn : 0 < n) (hk : 0 ≤ k) (h : 2*k ≤ n) :
    1 ≤ tau n k ∧ tau n k ≤ 2 := by
  have p : 0 < (n:ℝ) - k := by linarith [show (0:ℝ) < n by positivity]
  rw [tau,le_div_iff₀ p,div_le_iff₀ p]
  constructor <;> linarith
theorem anti (hn : 0 < n) (hk : 0 ≤ k) (h : 2*k ≤ n) (r : ℕ) :
    StrictAnti (coord r n k) := by
  intro d e lt
  have u := (ratio hn hk h).1
  have pos : 0 < 2 * tau n k := by linarith
  rw [coord,coord,exp_lt_exp,sub_lt_sub_iff_left]
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by exact_mod_cast lt) (by positivity)) pos
theorem upper (hn : 0 < n) (hk : 0 ≤ k) (h : 2*k ≤ n)
    {x : ℝ} (low : x ≤ center r n b) : coord r n k b ≤ exp (-x) := by
  unfold center at low
  rw [mul_div_assoc] at low
  rw [coord,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right (ratio hn hk h).1
    (by positivity : (0:ℝ) ≤ (b:ℝ)/n)]
theorem scale (hn : 0 < n) (hk : 0 ≤ k) (h : 2*k ≤ n) (r : ℕ) {C : ℝ}
    (cap : k ≤ C) (u : (b:ℝ)/n ≤ log n) :
    -center r n b - 4*C*(log n/n) ≤ log (coord r n k b) ∧
      log (coord r n k b) ≤ -center r n b := by
  have p : (0:ℝ) < n := by positivity
  have q : 0 < (n:ℝ) - k := by linarith
  have e : 0 ≤ tau n k - 1 := by linarith [(ratio hn hk h).1]
  have v : tau n k - 1 ≤ 2*C/n := by
    rw [sub_le_iff_le_add,tau,div_le_iff₀ q]
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ C by linarith) (show 0 ≤ (n:ℝ)-2*k by linarith),
      mul_le_mul_of_nonneg_left cap p.le]
  have t := mul_le_mul v u (div_nonneg (Nat.cast_nonneg b) p.le) (e.trans v)
  rw [coord,Real.log_exp,center,mul_div_assoc]
  constructor
  · rw [show 2*C/n*log n = 2*C*(log n/n) by ring] at t
    linarith
  · nlinarith [mul_nonneg e (show (0:ℝ) ≤ (b:ℝ)/n by positivity)]
theorem between (hn : 0 < n) (hk : 0 ≤ k) (h : 2*k ≤ n) {C y : ℝ}
    (cap : k ≤ C) (u : (b:ℝ)/n ≤ log n)
    (ab : a < b) (dist : b ≤ a + (r+1))
    (v : coord r n k b < y) (w : y < coord r n k a) :
    -log y - 4*C*(log n/n) ≤ center r n b ∧
      center r n b ≤ -log y + 2*((r:ℝ)+1)/n := by
  have p : (0:ℝ) < n := by positivity
  have q := Real.log_lt_log (show 0 < coord r n k b from exp_pos _) v
  have z := Real.log_lt_log ((exp_pos _).trans v) w
  have l := (scale hn hk h r cap u).1
  have t := (scale hn hk h r cap
    ((div_le_div_of_nonneg_right (show (a:ℝ) ≤ b by exact_mod_cast ab.le) p.le).trans u)).2
  have diff : center r n b - center r n a ≤ 2*((r:ℝ)+1)/n := by
    rw [center,center,sub_sub_sub_cancel_right,← sub_div]
    apply div_le_div_of_nonneg_right _ p.le
    linarith [show (b:ℝ) ≤ a + ((r:ℝ)+1) by exact_mod_cast dist]
  exact ⟨by linarith,by linarith⟩
theorem locate {N D : ℕ → ℕ} {K Y : ℕ → ℝ} {C z : ℝ} (r : ℕ)
    (growth : Tendsto N atTop atTop) (pos : 0 < z) (lim : Tendsto Y atTop (𝓝 z))
    (data : ∀ᶠ m in atTop, 0 ≤ K m ∧ 2*K m ≤ N m ∧ K m ≤ C ∧
      (D m:ℝ)/N m ≤ log (N m) ∧ ∃ a < D m, D m ≤ a+(r+1) ∧
        coord r (N m) (K m) (D m) < Y m ∧ Y m < coord r (N m) (K m) a) :
    Tendsto (fun m => center r (N m) (D m)) atTop (𝓝 (-log z)) := by
  have n : Tendsto (fun m => (N m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp growth
  have l : Tendsto (fun m => log (N m)/(N m:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp n
  have q := (lim.log pos.ne').neg
  have lo := q.sub (l.const_mul (4*C))
  have hi := q.add ((tendsto_const_nhds (x := 2*((r:ℝ)+1))).div_atTop n)
  rw [mul_zero,sub_zero] at lo
  rw [add_zero] at hi
  have e : ∀ᶠ m in atTop, -log (Y m) - 4*C*(log (N m)/(N m:ℝ)) ≤ center r (N m) (D m) ∧
      center r (N m) (D m) ≤ -log (Y m) + 2*((r:ℝ)+1)/(N m:ℝ) := by
    filter_upwards [growth.eventually (eventually_gt_atTop 0),data] with m hn h
    obtain ⟨hk,tk,cap,u,a,ab,dist,v,w⟩ := h
    exact between hn hk tk cap u ab dist v w
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    (e.mono fun _ u => u.1) (e.mono fun _ u => u.2)
theorem region {z : Fin r → ℝ} (pos : ∀ i, 0 < z i)
    (prod : 4 + 2*(r:ℝ) ≤ ∏ i, z i) :
    ∑ i, -log (z i) ≤ -log (4+2*(r:ℝ)) := by
  rw [Finset.sum_neg_distrib,neg_le_neg_iff,← Real.log_prod (fun i _ => (pos i).ne')]
  exact Real.log_le_log (by positivity) prod
end
end Coupon.ScaleLimits
namespace Coupon.BoundaryLimit
open Real Filter RolleZeros GridLimits WindowGrid ScaleLimits DrawGrid
open scoped Topology Classical
noncomputable section
variable {r : ℕ} {I : Domains} {ε : Frame} {A u : ℕ → ℕ → ℝ}
  {N : ℕ → ℕ} {k : ℕ → ℝ} {B : ℝ}
theorem coordinates (D : ℕ → Fin r → ℕ) (growth : Tendsto N atTop atTop)
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ y ∈ I n, 0 < y)
    (bounded : ∀ n, ∀ y ∈ I n, y ≤ B)
    (small : ∀ i ≤ r, Small I r (ε i))
    (lower : ∀ n, 1 ≤ |A n 0|) (short : ∀ n, 4 ≤ k n)
    (upper : ∀ n, (k n + 2*r)*|A n r| ≤ 1)
    (roots : ∀ᶠ n in atTop, Roots (I n) (model r ε n (A n)) r (u n))
    (data : ∀ᶠ n in atTop, 2*k n ≤ N n ∧ StrictMono (D n) ∧
      ∀ i : Fin r, (D n i:ℝ)/N n ≤ log (N n) ∧
        ∃ a < D n i, D n i ≤ a+(r+1) ∧
          coord r (N n) (k n) (D n i) < u n i.rev.val ∧
          u n i.rev.val < coord r (N n) (k n) a) :
    ∃ (φ : ℕ → ℕ) (x : Fin r → ℝ) (C : ℝ), StrictMono φ ∧ Monotone x ∧
      (∑ i, x i) ≤ -log (4+2*(r:ℝ)) ∧
      (∀ i, Tendsto (fun n => center r (N (φ n)) (D (φ n) i)) atTop (𝓝 (x i))) ∧
      ∀ᶠ n in atTop, k (φ n) ≤ C ∧ ∀ i ≤ r, |A (φ n) i| ≤ C := by
  obtain ⟨φ,z,C,inc,lim,pos,prod,cap⟩ := GridLimits.compact hc hp bounded small lower short upper roots
  let x : Fin r → ℝ := fun i => -log (z i.rev)
  have seq := inc.tendsto_atTop
  have g := growth.comp seq
  have cv (i : Fin r) : Tendsto (fun n => center r (N (φ n)) (D (φ n) i)) atTop (𝓝 (x i)) := by
    apply locate (K := k ∘ φ) (D := fun n => D (φ n) i) (C := C)
      (Y := fun n => u (φ n) i.rev.val) r g (pos _) (lim _)
    filter_upwards [seq.eventually data,cap] with n h e
    exact ⟨le_trans (by norm_num) (short _),h.1,e.1,h.2.2 i⟩
  refine ⟨φ,x,C,inc,?_,?_,cv,cap⟩
  · intro i j h
    apply le_of_tendsto_of_tendsto (cv i) (cv j)
    filter_upwards [seq.eventually data] with n v
    unfold center
    apply sub_le_sub _ le_rfl
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast v.2.1.monotone h) (by positivity)
  · have q : ∑ i, x i = ∑ i, -log (z i) := (Equiv.sum_comp Fin.revPerm (fun i => -log (z i)))
    rw [q]
    exact region pos prod
theorem of_limit {D : ℕ → Fin r → ℕ} {x : Fin r → ℝ}
    (cv : ∀ i, Tendsto (fun n => center r (N n) (D n i)) atTop (𝓝 (x i)))
    (sub : ∃ (φ : ℕ → ℕ) (y : Fin r → ℝ) (C : ℝ), StrictMono φ ∧ Monotone y ∧
      (∑ i, y i) ≤ -log (4+2*(r:ℝ)) ∧
      (∀ i, Tendsto (fun n => center r (N (φ n)) (D (φ n) i)) atTop (𝓝 (y i))) ∧
      ∀ᶠ n in atTop, k (φ n) ≤ C ∧ ∀ i ≤ r, |A (φ n) i| ≤ C) :
    Monotone x ∧ (∑ i, x i) ≤ -log (4+2*(r:ℝ)) := by
  obtain ⟨φ,y,_,inc,h,s,t,_⟩ := sub
  have xy : x = y := funext fun i => tendsto_nhds_unique
    ((cv i).comp inc.tendsto_atTop) (t i)
  exact xy.symm ▸ And.intro h s
theorem first {x : Fin r → ℝ} (hr : 0 < r) (m : Monotone x)
    (s : (∑ i, x i) ≤ -log (4+2*(r:ℝ))) :
    x ⟨0,hr⟩ ≤ -log (4+2*(r:ℝ))/r := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < r),mul_comm]
  have q : (∑ _ : Fin r, x ⟨0,hr⟩) ≤ ∑ i, x i :=
    Finset.sum_le_sum fun i _ => m (Fin.mk_le_mk.mpr (Nat.zero_le _))
  simpa using q.trans s
theorem equality (hr : 0 < r) :
    let x : Fin r → ℝ := fun _ => -log (4+2*(r:ℝ))/r
    Monotone x ∧ ∑ i, x i = -log (4+2*(r:ℝ)) := by
  dsimp
  constructor
  · exact monotone_const
  · simp
    field_simp
end
end Coupon.BoundaryLimit
namespace Coupon.Diagonal
open Real Filter RootOrder
open scoped Topology Classical
noncomputable section
variable {r : ℕ}
def Approaches (R : ℕ → (Fin r → ℝ) → Prop) (x : Fin r → ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, Even n →
    ∃ y, R n y ∧ ∀ i, |y i-x i| < δ
theorem closure (R : ℕ → (Fin r → ℝ) → Prop) (hr : 0 < r) (x : Fin r → ℝ)
    (m : Monotone x) (bound : (∑ i, x i) ≤ -log (4+2*(r:ℝ)))
    (strict : ∀ y : Fin r → ℝ, StrictMono y → (∑ i, y i) < -log (4+2*(r:ℝ)) →
      Approaches R y) : Approaches R x := by
  intro δ p
  let t := δ / (2*((r:ℝ)+1))
  have q : 0 < t := by unfold t; positivity
  have z := strict _ (inside_order x m t q) (inside_budget hr x bound t q)
  filter_upwards [z (δ/2) (half_pos p)] with n h
  intro e
  obtain ⟨y,v,u⟩ := h e
  refine ⟨y,v,?_⟩
  intro i
  have c : (i.val:ℝ) < r := by exact_mod_cast i.isLt
  have low : 0 < t*((r:ℝ)-i.val) := mul_pos q (by linarith)
  have high : t*((r:ℝ)-i.val) < δ/2 := by
    unfold t
    rw [div_mul_eq_mul_div,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg p.le (Nat.cast_nonneg (α := ℝ) i.val)]
  have j := abs_lt.mp (u i)
  unfold inside at j
  rw [abs_lt]
  constructor <;> linarith
theorem choose_level (u : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ᶠ n in atTop, u (f n) ≤ n := by
  let f (n : ℕ) := Nat.findGreatest (fun i => u i ≤ n) n
  refine ⟨f,tendsto_atTop.2 ?_,?_⟩
  · intro b
    filter_upwards [eventually_ge_atTop b,eventually_ge_atTop (u b)] with n h k
    exact Nat.le_findGreatest h k
  · filter_upwards [eventually_ge_atTop (u 0)] with n h
    exact Nat.findGreatest_spec (P := fun i => u i ≤ n) (Nat.zero_le _) h
theorem whole {R : ℕ → (Fin r → ℝ) → Prop} {x : Fin r → ℝ} (h : Approaches R x) :
    ∃ y : ℕ → Fin r → ℝ, (∀ᶠ n in atTop, Even n → R n (y n)) ∧
      ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (x i)) := by
  let e (m : ℕ) := 1 / ((m:ℝ)+1)
  have pos (m : ℕ) : 0 < e m := by unfold e; positivity
  choose u hu using fun m => eventually_atTop.1 (h (e m) (pos m))
  obtain ⟨f,lim,event⟩ := choose_level u
  have pick (n : ℕ) : ∃ z, u (f n) ≤ n → (Even n → R n z) ∧ ∀ i, |z i-x i| < e (f n) := by
    by_cases h : u (f n) ≤ n ∧ Even n
    · obtain ⟨z,hz,g⟩ := hu _ _ h.1 h.2
      exact ⟨z,fun _ => ⟨fun _ => hz,g⟩⟩
    · exact ⟨x,fun le => ⟨fun he => (h ⟨le,he⟩).elim,fun i => by simpa using pos (f n)⟩⟩
  choose y hy using pick
  refine ⟨y,event.mono (fun n l => (hy n l).1),?_⟩
  intro i
  have t : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Metric.tendsto_nhds]
  intro ε hp
  filter_upwards [event,(t.comp lim).eventually (gt_mem_nhds hp)] with n l u
  rw [Real.dist_eq]
  exact ((hy n l).2 i).trans u
end
end Coupon.Diagonal
namespace Coupon.RoundCounts
open Filter Real Finset
open scoped Topology Classical
noncomputable section
def scale (n r i : ℕ) := exp ((i:ℝ)/r * log n)
def entries (p : ℕ → ℝ) (n r i : ℕ) := round (p i * scale n r i)
def normalized (p : ℕ → ℝ) (n r i : ℕ) := (entries p n r i : ℝ) / scale n r i
variable {r i : ℕ} {p : ℕ → ℝ}
theorem pos (n r i : ℕ) : 0 < scale n r i := exp_pos _
theorem rpow (n r i : ℕ) (hn : 0 < n) :
    scale n r i = (n:ℝ)^((i:ℝ)/r) := by
  rw [scale,Real.rpow_def_of_pos (by positivity : (0:ℝ) < n),mul_comm]
theorem zero (n r : ℕ) (hp : p 0 = 1) :
    entries p n r 0 = 1 ∧ normalized p n r 0 = 1 := by
  simp [normalized,entries,hp,scale]
theorem top (n : ℕ) (hn : 0 < n) (hr : 0 < r) : scale n r r = n := by
  rw [scale,div_self (by positivity : (r:ℝ) ≠ 0),one_mul,Real.exp_log (by positivity)]
theorem error (p : ℕ → ℝ) (n r i : ℕ) :
    |normalized p n r i - p i| ≤ (1/2)/scale n r i := by
  rw [normalized,div_sub' (by exact (pos _ _ _).ne'),abs_div,abs_of_pos (pos _ _ _),abs_sub_comm]
  apply div_le_div_of_nonneg_right _ (pos n r i).le
  simpa only [entries,mul_comm] using abs_sub_round (p i * scale n r i)
theorem grows (hr : 0 < r) (hi : 0 < i) :
    Tendsto (fun n => scale n r i) atTop atTop :=
  Real.tendsto_exp_atTop.comp ((Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity : (0:ℝ) < (i:ℝ)/r))
theorem converges (hr : 0 < r) (hp : p 0 = 1) (i : ℕ) :
    Tendsto (fun n => normalized p n r i) atTop (𝓝 (p i)) := by
  by_cases v : i = 0
  · subst i
    simp only [(zero _ _ hp).2,hp]
    exact tendsto_const_nhds
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun n => error p n r i)
      (tendsto_const_nhds.div_atTop (grows hr (Nat.pos_of_ne_zero v)))
theorem negligible (hi : i < r) :
    Tendsto (fun n : ℕ => scale n r i / n) atTop (𝓝 0) := by
  have v : (0:ℝ) < r := by exact_mod_cast Nat.zero_lt_of_lt hi
  have l : (i:ℝ)/r < 1 := (div_lt_one v).mpr (by exact_mod_cast hi)
  have t : Tendsto (fun n : ℕ => exp ((1-(i:ℝ)/r)*log n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (sub_pos.mpr l))
  apply t.inv_tendsto_atTop.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Pi.inv_apply,← exp_neg,show -((1-(i:ℝ)/r)*log n) = (i:ℝ)/r*log n-log n by ring,
    Real.exp_sub,Real.exp_log (by positivity : (0:ℝ) < n)]
  rfl
theorem fraction (hr : 0 < r) (hp : p 0 = 1) (i : ℕ) (hi : i ≤ r) :
    Tendsto (fun n : ℕ => |(entries p n r i : ℝ)| / n)
      atTop (𝓝 (if i = r then |p r| else 0)) := by
  rcases hi.eq_or_lt with e|e
  · subst i
    rw [ite_eq_left rfl]
    apply (converges hr hp r).abs.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [normalized,top n hn hr,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ n)]
  · rw [ite_eq_right e.ne]
    have t := (converges hr hp i).abs.mul (negligible e)
    rw [mul_zero] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [normalized,abs_div,abs_of_pos (pos n r i)]
    have h := pos n r i
    field_simp
theorem volume {m : ℕ} (c : Fin m → ℤ) (k : ℕ) (side : Bool) :
    (Late.blocks k side (List.ofFn c)).sum ≤
      ∑ i : Fin m, (c i).natAbs * (k+2*i.val) := by
  induction m generalizing k with
  | zero => simp [Late.blocks]
  | succ m ih =>
    rw [List.ofFn_succ,Late.blocks,List.sum_append,List.sum_replicate,smul_eq_mul,Fin.sum_univ_succ]
    apply Nat.add_le_add
    · simp only [Fin.val_zero,mul_zero,add_zero]
      apply Nat.mul_le_mul_right
      split <;> omega
    · convert ih (fun i => c i.succ) (k+2) using 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.val_succ]
      ring
def total (p : ℕ → ℝ) (n r : ℕ) :=
  ∑ i : Fin (r+1), (entries p n r i.val).natAbs * (4+2*i.val)
theorem cost (hr : 0 < r) (hp : p 0 = 1) :
    Tendsto (fun n : ℕ => (total p n r:ℝ) / n) atTop (𝓝 ((4+2*(r:ℝ))*|p r|)) := by
  let f (i : Fin (r+1)) (n : ℕ) := (4+2*(i.val:ℝ))*(|(entries p n r i.val:ℝ)|/n)
  let v (i : Fin (r+1)) := (4+2*(i.val:ℝ)) * (if i.val = r then |p r| else 0)
  have t (i : Fin (r+1)) (_ : i ∈ univ) : Tendsto (f i) atTop (𝓝 (v i)) :=
    (fraction hr hp _ (Nat.lt_succ_iff.mp i.isLt)).const_mul _
  have u := tendsto_finsetSum univ t
  have z : ∑ i, v i = (4+2*(r:ℝ))*|p r| := by
    rw [Finset.sum_eq_single (Fin.last r)]
    · simp [v]
    · intro i _ ne
      have e : i.val ≠ r := fun h => ne (Fin.ext h)
      simp [v,e]
    · simp
  rw [z] at u
  apply u.congr'
  filter_upwards with n
  rw [total,Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  have e (a : ℤ) : (a.natAbs:ℝ) = |(a:ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  unfold f
  rw [Nat.cast_mul,e]
  push_cast
  ring
theorem room (hr : 0 < r) (hp : p 0 = 1)
    (budget : (4+2*(r:ℝ))*|p r| < 1) :
    ∀ᶠ n : ℕ in atTop, total p n r + (4+2*(r+1)) ≤ n := by
  let c := 4+2*(r+1)
  have l := (cost hr hp).add ((tendsto_const_nhds (x := (c:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at l
  filter_upwards [l.eventually (gt_mem_nhds budget),eventually_gt_atTop 0] with n h hn
  have q : (total p n r:ℝ)/n + c/(n:ℝ) < 1 := h
  rw [← add_div,div_lt_one (by positivity : (0:ℝ) < n)] at q
  exact_mod_cast q.le
theorem realize (hr : 0 < r) (hp : p 0 = 1)
    (budget : (4+2*(r:ℝ))*|p r| < 1) :
    ∀ᶠ n : ℕ in atTop, Even n → ∃ g h, Late.valid n g ∧ Late.valid n h ∧
      ∀ i ≤ r, Late.delta g h (4+2*i) = entries p n r i := by
  filter_upwards [room hr hp budget] with n h
  intro even
  let c (i : Fin (r+1)) := entries p n r i.val
  have ok (b : Bool) : (Late.blocks 4 b (List.ofFn c)).sum + 4 + 2*(List.ofFn c).length ≤ n := by
    rw [List.length_ofFn,add_assoc]
    exact le_trans (Nat.add_le_add_right (volume c 4 b) _) h
  obtain ⟨g,h,v,w,d⟩ := Late.realize n _ (Nat.even_iff.mp even) ok
  refine ⟨g,h,v,w,?_⟩
  intro i hi
  rw [d i (by simp;omega)]
  rw [List.getElem_ofFn]
end
end Coupon.RoundCounts
namespace Coupon.FactorProduct
open Polynomial Finset Filter Real
open scoped Topology Classical
noncomputable section
variable {r : ℕ}
def factor (x : ℝ) : ℝ[X] := 1-C (exp x)*X
def product (x : Fin r → ℝ) := ∏ i, factor (x i)
theorem degree (x : ℝ) : (factor x).natDegree = 1 := by
  have e := natDegree_C_mul_X _ (exp_ne_zero x)
  rw [factor,natDegree_sub_eq_right_of_natDegree_lt (by rw [e,natDegree_one];omega),e]
theorem full (x : Fin r → ℝ) : (product x).natDegree = r := by
  have u (i : Fin r) (_ : i ∈ univ) : factor (x i) ≠ 0 := by
    intro e
    have h := degree (x i)
    rw [e,natDegree_zero] at h
    omega
  rw [product,natDegree_prod _ _ u]
  simp [degree]
theorem leading (x : Fin r → ℝ) :
    |(product x).coeff r| = ∏ i, exp (x i) := by
  have e := coeff_prod_of_natDegree_le (univ : Finset (Fin r)) (fun i => factor (x i)) 1
    (fun i _ => (degree _).le)
  simp only [card_univ,Fintype.card_fin,mul_one] at e
  rw [product,e,abs_prod]
  apply prod_congr rfl
  intro i _
  have z : (1 : ℝ[X]).coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by simp)
  rw [factor,Polynomial.coeff_sub,z,coeff_C_mul_X]
  simp [abs_of_pos (exp_pos _)]
theorem identity (x : Fin r → ℝ) (w : ℝ) :
    RolleZeros.poly r (product x).coeff w = ∏ i, (1-exp (x i)*w) := by
  have e := congrArg (eval w) (as_sum_range_C_mul_X_pow (product x))
  rw [full x] at e
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] at e
  rw [RolleZeros.poly,← e]
  simp [product,factor,eval_prod]
theorem constant (x : Fin r → ℝ) : (product x).coeff 0 = 1 := by
  simp [product,coeff_zero_eq_eval_zero,eval_prod,factor]
theorem graphs (hr : 0 < r) (x : Fin r → ℝ) (budget : ∑ i, x i < -log (4+2*(r:ℝ))) :
    ∀ᶠ n : ℕ in atTop, Even n → ∃ g h, Late.valid n g ∧ Late.valid n h ∧
      Late.delta g h 4 = 1 ∧
      (∀ j < 4, g.count j = h.count j) ∧
      ∀ i ≤ r, Late.delta g h (4+2*i) = RoundCounts.entries (product x).coeff n r i := by
  have b := RootOrder.leading_budget x budget
  rw [← leading] at b
  filter_upwards [RoundCounts.realize hr (constant x) b] with n q
  intro e
  obtain ⟨g,h,u,v,d⟩ := q e
  refine ⟨g,h,u,v,?_,?_,d⟩
  · simpa using (d 0 (Nat.zero_le _)).trans (RoundCounts.zero n r (constant x)).1
  · intro j hj
    rw [List.count_eq_zero_of_not_mem (show j ∉ g from fun e => hj.not_ge (u.2 j e).1),
      List.count_eq_zero_of_not_mem (show j ∉ h from fun e => hj.not_ge (v.2 j e).1)]
end
end Coupon.FactorProduct
namespace Coupon.StrictSigns
open Set Real Filter FactorProduct
open scoped Topology Classical
noncomputable section
variable {r : ℕ}
def value (x : Fin r → ℝ) (t : ℝ) := RolleZeros.poly r (product x).coeff (exp (-t))
def other (x : Fin r → ℝ) (i : Fin r) (t : ℝ) :=
  ∏ j ∈ Finset.univ.erase i, (1-exp (x j)*exp (-t))
theorem remove (x : Fin r → ℝ) (i : Fin r) (t : ℝ) :
    value x t = (1-exp (x i-t))*other x i t := by
  rw [value,identity,other,exp_sub,div_eq_mul_inv,← Real.exp_neg]
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
theorem nonzero (x : Fin r → ℝ) (hx : StrictMono x) (i : Fin r) :
    other x i (x i) ≠ 0 := by
  unfold other
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw [← exp_add,← sub_eq_add_neg,sub_ne_zero]
  exact fun e => (Finset.mem_erase.mp hj).1 (hx.injective (sub_eq_zero.mp
    (Real.exp_injective (e.symm.trans Real.exp_zero.symm))))
theorem persist (x : Fin r → ℝ) (hx : StrictMono x) (i : Fin r) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), value x (x i-δ) * value x (x i+δ) < 0 := by
  have c : Continuous (other x i) := by unfold other; fun_prop
  have l : Tendsto (fun δ => other x i (x i-δ)*other x i (x i+δ)) (𝓝[>] (0:ℝ))
      (𝓝 (other x i (x i)*other x i (x i))) := by
    have u : Tendsto (fun δ : ℝ => x i-δ) (𝓝[>] 0) (𝓝 (x i)) := by
      simpa using (tendsto_const_nhds (x := x i)).sub
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
    have v : Tendsto (fun δ : ℝ => x i+δ) (𝓝[>] 0) (𝓝 (x i)) := by
      simpa using (tendsto_const_nhds (x := x i)).add
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
    exact (c.continuousAt.tendsto.comp u).mul (c.continuousAt.tendsto.comp v)
  have p := mul_self_pos.mpr (nonzero x hx i)
  filter_upwards [l.eventually (lt_mem_nhds p),self_mem_nhdsWithin] with δ h hd
  have q : 0 < δ := hd
  rw [remove x i,remove x i,mul_mul_mul_comm]
  apply mul_neg_of_neg_of_pos _ h
  apply mul_neg_of_neg_of_pos
  · exact sub_neg.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  · exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
theorem simultaneous (x : Fin r → ℝ) (hx : StrictMono x) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ (∀ i, value x (x i-δ) * value x (x i+δ) < 0) ∧
      ∀ i j, i < j → x i+δ < x j-δ := by
  have gaps : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i j, i < j → x i+δ < x j-δ := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i < j
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (show 0 < (x j-x i)/2 by linarith [hx h]))] with δ d
      intro _
      linarith
    · exact Eventually.of_forall fun _ e => (h e).elim
  have all := eventually_all.mpr (persist x hx)
  have p : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have u : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < ε :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds he)
  exact (p.and (u.and (all.and gaps))).exists
end
end Coupon.StrictSigns
namespace Coupon.Endpoint
open Filter Real WindowGrid ScaleLimits DrawGrid
open scoped Topology Classical
noncomputable section
variable {r : ℕ}
theorem rounded (hr : 0 < r) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, x ≤ center r n (start r n x) ∧
      center r n (start r n x) < x + 2/(n:ℝ) := by
  filter_upwards [threshold hr x, Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop |>.eventually (eventually_ge_atTop ((-x)*(r:ℝ)))] with n hn l
  have p : (0:ℝ) < n := by exact_mod_cast hn.1
  change -x*(r:ℝ) ≤ log n at l
  have e : 0 ≤ x + log n / r := by
    have v := (le_div_iff₀ (by positivity : (0:ℝ) < r)).mpr l
    linarith
  have h := Nat.ceil_lt_add_one (show 0 ≤ (x+log n/r)*n/2 from by positivity)
  refine ⟨(cutoff hn.1 _ _ _).mp le_rfl,?_⟩
  rw [center,start,sub_lt_iff_lt_add,div_lt_iff₀ p]
  rw [add_mul (x+2/(n:ℝ)),add_mul x (2/(n:ℝ)),div_mul_cancel₀ _ p.ne']
  linarith
theorem centered (hr : 0 < r) (x : ℝ) :
    Tendsto (fun n => center r n (start r n x)) atTop (𝓝 x) := by
  have z := (tendsto_const_nhds (x := x)).add
    ((tendsto_const_nhds (x := (2:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at z
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
    ((rounded hr x).mono fun _ h => h.1) ((rounded hr x).mono fun _ h => h.2.le)
theorem below (hr : 0 < r) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, (start r n x:ℝ)/n ≤ log n := by
  have l : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(centered hr x).eventually (gt_mem_nhds (show x < x+1 by linarith)),
    l.eventually (eventually_ge_atTop (x+1)), l.eventually (eventually_ge_atTop 0)] with n h u v
  have q : log n / r ≤ log n := div_le_self v (by exact_mod_cast hr)
  rw [center,mul_div_assoc] at h
  linarith
theorem parameter (hr : 0 < r) (x : ℝ) :
    Tendsto (fun n => coord r n 4 (start r n x)) atTop (𝓝 (exp (-x))) := by
  have n : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have v : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp n
  have a := (centered hr x).neg
  have b := a.sub (v.const_mul (4*4))
  rw [mul_zero,sub_zero] at b
  have h : ∀ᶠ n : ℕ in atTop,
      -center r n (start r n x) - 4*4*(log n/n) ≤ log (coord r n 4 (start r n x)) ∧
      log (coord r n 4 (start r n x)) ≤ -center r n (start r n x) := by
    filter_upwards [eventually_ge_atTop 8,below hr x] with n hn h
    exact ScaleLimits.scale (by omega) (by norm_num) (by exact_mod_cast hn) _ le_rfl h
  have t := tendsto_of_tendsto_of_tendsto_of_le_of_le' b a
    (h.mono fun _ q => q.1) (h.mono fun _ q => q.2)
  simpa only [coord,Real.log_exp] using t.rexp
theorem increasing (hr : 0 < r) {x y : ℝ} (h : x < y) :
    ∀ᶠ n in atTop, start r n x < start r n y := by
  filter_upwards [eventually_gt_atTop 0,(centered hr x).eventually (gt_mem_nhds h)] with n p v
  exact lt_of_not_ge (fun u => v.not_ge ((cutoff p _ _ _).mp u))
theorem approach (hr : 0 < r) (x : Fin r → ℝ) (t : ℝ) (ε : RolleZeros.Frame)
    (z : ∀ i ≤ r, Tendsto (fun n => ε i n (coord r n 4 (start r n t))) atTop (𝓝 0)) :
    Tendsto (fun n => model r ε n (RoundCounts.normalized (FactorProduct.product x).coeff n r)
      (coord r n 4 (start r n t))) atTop (𝓝 (StrictSigns.value x t)) := by
  unfold model StrictSigns.value RolleZeros.poly
  apply tendsto_finsetSum
  intro i hi
  have a := RoundCounts.converges hr (FactorProduct.constant x) i
  have b := (parameter hr t).pow i
  have c := (z i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).const_add 1
  simpa only [add_zero,mul_one] using (a.mul b).mul c
theorem transfer (hr : 0 < r) (x : Fin r → ℝ) (a b : ℝ)
    (neg : StrictSigns.value x a * StrictSigns.value x b < 0)
    (ε : RolleZeros.Frame)
    (za : ∀ i ≤ r, Tendsto (fun n => ε i n (coord r n 4 (start r n a))) atTop (𝓝 0))
    (zb : ∀ i ≤ r, Tendsto (fun n => ε i n (coord r n 4 (start r n b))) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ → ℝ,
      (∀ t ∈ ({a,b} : Set ℝ), ∃ v : ℝ, 0 < v ∧
        model r ε n (RoundCounts.normalized (FactorProduct.product x).coeff n r)
          (coord r n 4 (start r n t)) = v*s (start r n t)) →
      s (start r n a) * s (start r n b) < 0 := by
  have q := ((approach hr x a ε za).mul (approach hr x b ε zb)).eventually (gt_mem_nhds neg)
  filter_upwards [q] with n h
  intro s u
  obtain ⟨v,hv,e⟩ := u a (by simp)
  obtain ⟨w,hw,f⟩ := u b (by simp)
  rw [e,f,mul_mul_mul_comm] at h
  exact neg_of_mul_neg_right h (mul_pos hv hw).le
end
end Coupon.Endpoint
namespace Coupon.Attainment
open Filter Real WindowGrid ScaleLimits DrawGrid StrictSigns Endpoint
open scoped Topology Classical
noncomputable section
variable {r : ℕ}
theorem at_grid (hr : 0 < r) (x : Fin r → ℝ) (hx : StrictMono x)
    (s : ℕ → ℕ → ℝ) (signs : ∀ a b : ℝ, value x a * value x b < 0 →
      ∀ᶠ n in atTop, Even n → s n (start r n a)*s n (start r n b) < 0)
    (bound : ∀ t : ℝ, ∀ᶠ n in atTop, Even n →
      ∃ S : Finset ℕ, S.card ≤ r ∧ ∀ b, b ∈ S ↔ t ≤ center r n b ∧ Reversal (s n) b)
    {η : ℝ} (p : 0 < η) :
    ∀ᶠ n in atTop, Even n → ∃ d : Fin r → ℕ, LastDraw.Last (s n) d ∧
      ∀ i, |center r n (d i) - x i| < η := by
  obtain ⟨δ,q,v,neg,gap⟩ := simultaneous x hx p
  let a := x ⟨0,hr⟩ - η
  let l (n : ℕ) (i : Fin r) := start r n (x i - δ)
  let u (n : ℕ) (i : Fin r) := start r n (x i + δ)
  have lo : ∀ᶠ n in atTop, ∀ i, start r n a < l n i := by
    apply eventually_all.mpr
    intro i
    apply increasing hr
    have h := hx.monotone (show (⟨0,hr⟩ : Fin r) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
    unfold a
    linarith
  have hi : ∀ᶠ n in atTop, ∀ i, center r n (u n i) < x i + η :=
    eventually_all.mpr fun i => (centered hr _).eventually (gt_mem_nhds (by linarith))
  have lt : ∀ᶠ n in atTop, ∀ i, l n i < u n i :=
    eventually_all.mpr fun i => increasing hr (by linarith)
  have dis : ∀ᶠ n in atTop, ∀ i j, i < j → u n i ≤ l n j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i < j
    · exact (increasing hr (gap i j h)).mono fun n e _ => e.le
    · exact Eventually.of_forall fun n e => (h e).elim
  have sg : ∀ᶠ n in atTop, ∀ i, Even n → s n (l n i) * s n (u n i) < 0 :=
    eventually_all.mpr fun i => signs _ _ (neg i)
  filter_upwards [eventually_gt_atTop 0,bound a,lo,hi,lt,dis,sg] with n hn b z y w e g
  intro even
  obtain ⟨S,c,mem⟩ := b even
  have exactS (d : ℕ) : d ∈ S ↔ start r n a ≤ d ∧ Reversal (s n) d := by
    rw [mem,cutoff hn]
  obtain ⟨d,hd,br⟩ := LastDraw.intervals (l n) (u n) (fun i => (z i).le) w e
    (fun i => g i even) ⟨S,c,exactS⟩
  refine ⟨d,hd,?_⟩
  intro i
  have lb := (cutoff hn _ _ (x i-δ)).mp (br i).1.le
  have ub : center r n (d i) ≤ center r n (u n i) := by
    unfold center
    apply sub_le_sub _ le_rfl
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (br i).2) (by positivity)
  rw [abs_lt]
  constructor <;> linarith [y i]
theorem endpoint_signs (hr : 0 < r) (x : Fin r → ℝ) (s : ℕ → ℕ → ℝ)
    (ε : RolleZeros.Frame)
    (err : ∀ t : ℝ, ∀ i ≤ r, Tendsto (fun n => ε i n (coord r n 4 (start r n t))) atTop (𝓝 0))
    (rel : ∀ t : ℝ, ∀ᶠ n in atTop, Even n → ∃ v : ℝ, 0 < v ∧
      model r ε n (RoundCounts.normalized (FactorProduct.product x).coeff n r)
        (coord r n 4 (start r n t)) = v*s n (start r n t)) :
    ∀ a b : ℝ, value x a * value x b < 0 →
      ∀ᶠ n in atTop, Even n → s n (start r n a)*s n (start r n b) < 0 := by
  intro a b h
  filter_upwards [transfer hr x a b h ε (err a) (err b),rel a,rel b] with n t u v
  intro en
  apply t
  intro w hw
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
  rcases hw with rfl|rfl
  · exact u en
  · exact v en
end
end Coupon.Attainment
namespace Coupon.TwoRoots
open Filter Real FactorProduct RoundCounts
open scoped Topology Classical
noncomputable section
def x (i : Fin 2) := if i = 0 then -log 8 else -log 2
def p := (product x).coeff
def size (m : ℕ) := (8*m)^2
theorem order : StrictMono x := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have e : i = 0 := Fin.ext (by omega)
  rw [e]
  change -log 8 < -log 2
  exact neg_lt_neg (Real.log_lt_log (by norm_num) (by norm_num))
theorem budget : (∑ i, x i) < -log (4+2*(↑(2:ℕ):ℝ)) := by
  rw [Fin.sum_univ_two]
  change -log 8 + -log 2 < _
  norm_num
  linarith [Real.log_pos (show (1:ℝ) < 2 by norm_num)]
theorem factors (w : ℝ) :
    RolleZeros.poly 2 p w = (1-w/8)*(1-w/2) := by
  rw [p,identity,Fin.prod_univ_two]
  change (1-exp (-log 8)*w)*(1-exp (-log 2)*w) = _
  rw [exp_neg,exp_log (by norm_num : (0:ℝ) < 8),exp_neg,exp_log (by norm_num : (0:ℝ) < 2)]
  ring
theorem coefficients : p 0 = 1 ∧ p 1 = -5/8 ∧ p 2 = 1/16 := by
  have a : p 0 = 1 := constant x
  have f := factors 1
  have g := factors (-1)
  norm_num [RolleZeros.poly,Finset.sum_range_succ,a] at f g
  exact ⟨a,by linarith,by linarith⟩
theorem growth : Tendsto size atTop atTop := by
  have t : Tendsto (fun m : ℕ => 8*m) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop n).mono fun m h => by omega
  exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp t
theorem integers (m : ℕ) (hm : 0 < m) :
    entries p (size m) 2 0 = 1 ∧ entries p (size m) 2 1 = -5*(m:ℤ) ∧
      entries p (size m) 2 2 = 4*(m:ℤ)^2 := by
  have z : 0 < size m := by unfold size; positivity
  have s : scale (size m) 2 1 = 8*(m:ℝ) := by
    rw [scale,show ((1:ℕ):ℝ) / (2:ℕ) * log (size m) = log (size m)/2 by norm_num;ring,
      Real.exp_half,Real.exp_log (by positivity : (0:ℝ) < size m),size]
    push_cast
    rw [Real.sqrt_sq (by positivity)]
  refine ⟨(zero _ _ coefficients.1).1,?_,?_⟩
  · rw [entries,coefficients.2.1,s,show -5/8*(8*(m:ℝ)) = ((-5*(m:ℤ):ℤ):ℝ) by push_cast;ring]
    rw [round_intCast]
  · rw [entries,coefficients.2.2,top _ z (by decide)]
    have q : (1:ℝ)/16*size m = ((4*(m:ℤ)^2:ℤ):ℝ) := by unfold size;push_cast;ring
    rw [q,round_intCast]
theorem specification :
    ∀ᶠ m in atTop, ∃ g h, Late.valid (size m) g ∧ Late.valid (size m) h ∧
      Late.delta g h 4 = 1 ∧ Late.delta g h 6 = -5*(m:ℤ) ∧ Late.delta g h 8 = 4*(m:ℤ)^2 := by
  filter_upwards [growth.eventually (graphs (by decide) x budget),eventually_gt_atTop 0] with m f hm
  have e : Even (size m) := by
    rw [Nat.even_iff,size]
    simp [Nat.pow_mod,Nat.mul_mod]
  obtain ⟨g,h,u,v,a,_,d⟩ := f e
  obtain ⟨_,b,c⟩ := integers m hm
  exact ⟨g,h,u,v,a,(d 1 (by decide)).trans b,(d 2 (by decide)).trans c⟩
theorem square_form (m : ℕ) :
    Real.sqrt (size m) = 8*(m:ℝ) ∧
    ((-5*(m:ℤ):ℤ):ℝ) = -5*Real.sqrt (size m)/8 ∧
    ((4*(m:ℤ)^2:ℤ):ℝ) = (size m:ℝ)/16 := by
  unfold size
  push_cast
  rw [Real.sqrt_sq (by positivity)]
  exact ⟨rfl,by ring,by ring⟩
theorem scale_limit {d : ℕ → ℕ} {x : ℝ}
    (h : Tendsto (fun m => WindowGrid.center 2 (size m) (d m)) atTop (𝓝 x)) :
    Tendsto (fun m => (d m:ℝ)/((size m:ℝ)*log (size m)/4)) atTop (𝓝 1) := by
  have v : Tendsto (fun m => log (size m)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp growth)
  have t := (h.div_atTop v).const_mul 2 |>.const_add 1
  rw [mul_zero,add_zero] at t
  apply t.congr'
  filter_upwards [growth.eventually (eventually_gt_atTop 0),
    v.eventually (eventually_gt_atTop 0)] with m p q
  unfold WindowGrid.center
  push_cast
  field_simp
  ring
end
end Coupon.TwoRoots
namespace Coupon.Families
open Filter Real WindowGrid ScaleLimits LastDraw DrawGrid
open scoped Topology Classical
noncomputable section
abbrev Law := List ℕ → ℕ → ℝ
def diff (P : Law) (g h : List ℕ) (d : ℕ) := P g d - P h d
def fits (r n : ℕ) (x : Fin r → ℝ) (g h : List ℕ) :=
  Late.valid n g ∧ Late.valid n h ∧ Late.delta g h 4 = 1 ∧
    (∀ j < 4, g.count j = h.count j) ∧
    ∀ i ≤ r, Late.delta g h (4+2*i) = RoundCounts.entries (FactorProduct.product x).coeff n r i
def attainable (P : Law) (r n : ℕ) (x : Fin r → ℝ) :=
  ∃ g h, Late.valid n g ∧ Late.valid n h ∧ ∃ d : Fin r → ℕ,
    Last (diff P g h) d ∧ ∀ i, x i = center r n (d i)
def count (P : Law) (r : ℕ) :=
  ∀ t : ℝ, ∀ᶠ n : ℕ in atTop, ∀ g h, Late.valid n g → Late.valid n h →
    ∃ S : Finset ℕ, S.card ≤ r ∧ ∀ d, d ∈ S ↔ t ≤ center r n d ∧ Reversal (diff P g h) d
def basis (P : Law) (r : ℕ) :=
  ∀ (x : Fin r → ℝ) (g h : ℕ → List ℕ),
    (∀ᶠ n : ℕ in atTop, Even n → fits r n x (g n) (h n)) →
    ∃ ε : RolleZeros.Frame,
      (∀ t : ℝ, ∀ i ≤ r, Tendsto (fun n => ε i n (coord r n 4 (start r n t))) atTop (𝓝 0)) ∧
      (∀ t : ℝ, ∀ᶠ n in atTop, Even n → ∃ v : ℝ, 0 < v ∧
        model r ε n (RoundCounts.normalized (FactorProduct.product x).coeff n r)
          (coord r n 4 (start r n t)) = v*diff P (g n) (h n) (start r n t))
variable {r : ℕ} {P : Law}
theorem sequence (hr : 0 < r) (x : Fin r → ℝ) (hx : ∑ i, x i < -log (4+2*(r:ℝ))) :
    ∃ g h : ℕ → List ℕ, ∀ᶠ n in atTop, Even n → fits r n x (g n) (h n) := by
  have pick (n : ℕ) : ∃ g h, (∃ G H, fits r n x G H) → fits r n x g h := by
    by_cases e : ∃ G H, fits r n x G H
    · obtain ⟨g,h,u⟩ := e
      exact ⟨g,h,fun _ => u⟩
    · exact ⟨[],[],fun t => (e t).elim⟩
  choose g h v using pick
  exact ⟨g,h,(FactorProduct.graphs hr x hx).mono fun n t en => v n (t en)⟩
def coordinates (P : Law) (r n : ℕ) (g h : List ℕ) (y : Fin r → ℝ) :=
  ∃ d : Fin r → ℕ, Last (diff P g h) d ∧ ∀ i, y i = center r n (d i)
theorem given (hr : 0 < r) (c : count P r) (b : basis P r)
    (x : Fin r → ℝ) (hx : StrictMono x) (g h : ℕ → List ℕ)
    (m : ∀ᶠ n in atTop, Even n → fits r n x (g n) (h n)) :
    Diagonal.Approaches (fun n => coordinates P r n (g n) (h n)) x := by
  obtain ⟨ε,z,u⟩ := b x g h m
  let s := fun n => diff P (g n) (h n)
  have e := Attainment.endpoint_signs hr x s ε z u
  have co (t : ℝ) : ∀ᶠ n in atTop, Even n →
      ∃ S : Finset ℕ, S.card ≤ r ∧ ∀ d, d ∈ S ↔ t ≤ center r n d ∧ Reversal (s n) d := by
    filter_upwards [m,c t] with n v w
    intro en
    exact w _ _ (v en).1 (v en).2.1
  intro δ p
  filter_upwards [Attainment.at_grid hr x hx s e co p] with n t
  intro en
  obtain ⟨d,f,l⟩ := t en
  exact ⟨fun i => center r n (d i),⟨d,f,fun _ => rfl⟩,l⟩
theorem strict (hr : 0 < r) (c : count P r) (b : basis P r)
    (x : Fin r → ℝ) (hx : StrictMono x) (budget : ∑ i, x i < -log (4+2*(r:ℝ))) :
    Diagonal.Approaches (attainable P r) x := by
  obtain ⟨g,h,m⟩ := sequence hr x budget
  intro δ p
  filter_upwards [m,given hr c b x hx g h m δ p] with n u t
  intro en
  obtain ⟨y,d,e⟩ := t en
  exact ⟨y,⟨g n,h n,(u en).1,(u en).2.1,d⟩,e⟩
theorem boundary (hr : 0 < r) (c : count P r) (b : basis P r)
    (x : Fin r → ℝ) (hx : Monotone x) (budget : ∑ i, x i ≤ -log (4+2*(r:ℝ))) :
    ∃ y : ℕ → Fin r → ℝ, (∀ᶠ n in atTop, Even n → attainable P r n (y n)) ∧
      ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (x i)) :=
  Diagonal.whole (Diagonal.closure _ hr x hx budget (strict hr c b))
end
end Coupon.Families
namespace Coupon.PairLimit
open Real Filter Families TwoRoots WindowGrid LastDraw
open scoped Topology Classical
noncomputable section
theorem even_size (m : ℕ) : Even (size m) := by
  rw [Nat.even_iff,size]
  simp [Nat.pow_mod,Nat.mul_mod]
theorem pair (P : Law) (c : count P 2) (b : basis P 2) :
    ∃ (g h : ℕ → List ℕ) (d : ℕ → Fin 2 → ℕ),
      (∀ᶠ m in atTop, Late.valid (size m) (g m) ∧ Late.valid (size m) (h m) ∧
        Late.delta (g m) (h m) 4 = 1 ∧ Late.delta (g m) (h m) 6 = -5*(m:ℤ) ∧
        Late.delta (g m) (h m) 8 = 4*(m:ℤ)^2 ∧ Last (diff P (g m) (h m)) (d m)) ∧
      (∀ i, Tendsto (fun m => center 2 (size m) (d m i)) atTop (𝓝 (x i))) ∧
      ∀ i, Tendsto (fun m => (d m i:ℝ)/((size m:ℝ)*log (size m)/4)) atTop (𝓝 1) := by
  obtain ⟨g,h,v⟩ := sequence (by decide) x budget
  obtain ⟨y,u,t⟩ := Diagonal.whole (given (by decide) c b x order g h v)
  have pick (n : ℕ) : ∃ D : Fin 2 → ℕ, coordinates P 2 n (g n) (h n) (y n) →
      Last (diff P (g n) (h n)) D ∧ ∀ i, y n i = center 2 n (D i) := by
    by_cases e : coordinates P 2 n (g n) (h n) (y n)
    · obtain ⟨D,q⟩ := e
      exact ⟨D,fun _ => q⟩
    · exact ⟨fun _ => 0,fun h => (e h).elim⟩
  choose d hd using pick
  have lim (i : Fin 2) :
      Tendsto (fun m => center 2 (size m) (d (size m) i)) atTop (𝓝 (x i)) := by
    apply ((t i).comp growth).congr'
    filter_upwards [growth.eventually u] with m h
    exact (hd _ (h (even_size _))).2 i
  refine ⟨g ∘ size,h ∘ size,d ∘ size,?_,lim,fun i => scale_limit (lim i)⟩
  filter_upwards [growth.eventually v,growth.eventually u,eventually_gt_atTop 0] with m a e p
  obtain ⟨ag,ah,v4,_,dlt⟩ := a (even_size _)
  obtain ⟨_,b6,b8⟩ := integers m p
  exact ⟨ag,ah,v4,(dlt 1 (by decide)).trans b6,(dlt 2 (by decide)).trans b8,
    (hd _ (e (even_size _))).1⟩
end
end Coupon.PairLimit
namespace Coupon.Latest
open Families Filter Real WindowGrid LastDraw
open scoped Topology Classical
noncomputable section
variable {r : ℕ} {P : Law}
def witness (P : Law) (n : ℕ) (D : Fin r → ℕ) :=
  ∃ g h, Late.valid n g ∧ Late.valid n h ∧ Last (diff P g h) D
def locations (P : Law) (hr : 0 < r) (n : ℕ) :=
  {d | ∃ D : Fin r → ℕ, witness P n D ∧ d = D ⟨0,hr⟩}
def latest (P : Law) (hr : 0 < r) (n : ℕ) := sSup (locations P hr n)
def endpoint (r : ℕ) := -log (4+2*(r:ℝ)) / r
def tight (P : Law) (hr : 0 < r) :=
  ∀ (a : ℝ) (N : ℕ → ℕ) (D : ℕ → Fin r → ℕ), Tendsto N atTop atTop →
    (∀ m, witness P (N m) (D m)) →
    (∀ m, a ≤ center r (N m) (D m ⟨0,hr⟩)) →
    ∃ (φ : ℕ → ℕ) (x : Fin r → ℝ), StrictMono φ ∧ Monotone x ∧
      (∑ i, x i) ≤ -log (4+2*(r:ℝ)) ∧
      ∀ i, Tendsto (fun m => center r (N (φ m)) (D (φ m) i)) atTop (𝓝 (x i))
theorem upper (hr : 0 < r) (h : tight P hr) {a : ℝ} (ha : endpoint r < a) :
    ∀ᶠ n in atTop, ∀ d ∈ locations P hr n, center r n d < a := by
  by_contra bad
  have unb : ∀ m, ∃ n ≥ m, ∃ D : Fin r → ℕ, witness P n D ∧
      a ≤ center r n (D ⟨0,hr⟩) := by
    intro m
    by_contra no
    apply bad
    filter_upwards [eventually_ge_atTop m] with n l
    rintro d ⟨D,v,rfl⟩
    exact lt_of_not_ge (fun e => no ⟨n,l,D,v,e⟩)
  choose N high D data using unb
  have growth : Tendsto N atTop atTop :=
    tendsto_atTop.2 fun m => (eventually_ge_atTop m).mono fun n l => l.trans (high n)
  obtain ⟨φ,x,_,v,b,t⟩ := h a N D growth (fun m => (data m).1) (fun m => (data m).2)
  have e : a ≤ x ⟨0,hr⟩ := ge_of_tendsto (t _) (Eventually.of_forall fun m => (data (φ m)).2)
  exact ha.not_ge (e.trans (BoundaryLimit.first hr v b))
theorem bounded (hr : 0 < r) (h : tight P hr) :
    ∀ᶠ n in atTop, BddAbove (locations P hr n) := by
  filter_upwards [upper hr h (by linarith : endpoint r < endpoint r+1),
    eventually_gt_atTop 0] with n v p
  refine ⟨start r n (endpoint r+1),?_⟩
  intro d hd
  exact (lt_of_not_ge (fun l => (v d hd).not_ge ((cutoff p _ _ _).mp l))).le
theorem lower (hr : 0 < r) (c : count P r) (b : basis P r) {a : ℝ} (ha : a < endpoint r) :
    ∀ᶠ n : ℕ in atTop, Even n → ∃ d ∈ locations P hr n, a < center r n d := by
  let x : Fin r → ℝ := fun _ => endpoint r
  have e : Monotone x ∧ ∑ i, x i = -log (4+2*(r:ℝ)) := BoundaryLimit.equality hr
  obtain ⟨y,v,t⟩ := Families.boundary hr c b x e.1 e.2.le
  filter_upwards [v,(t ⟨0,hr⟩).eventually (lt_mem_nhds ha)] with n w l
  intro even
  obtain ⟨g,h,vg,vh,D,u,eq⟩ := w even
  exact ⟨D ⟨0,hr⟩,⟨D,⟨g,h,vg,vh,u⟩,rfl⟩,by rw [← eq]; exact l⟩
theorem maximum (hr : 0 < r) (h : tight P hr) (c : count P r) (b : basis P r) :
    ∀ᶠ n in atTop, Even n → IsGreatest (locations P hr n) (latest P hr n) := by
  filter_upwards [bounded hr h,lower hr c b (by linarith : endpoint r-1 < endpoint r)] with n bd e
  intro even
  obtain ⟨d,v,_⟩ := e even
  exact ⟨Nat.sSup_mem ⟨d,v⟩ bd,fun _ t => le_csSup bd t⟩
def evens := (atTop : Filter ℕ) ⊓ 𝓟 {n | Even n}
theorem limit (hr : 0 < r) (h : tight P hr) (c : count P r) (b : basis P r) :
    Tendsto (fun n => center r n (latest P hr n)) evens (𝓝 (endpoint r)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    apply eventually_inf_principal.mpr
    filter_upwards [maximum hr h c b,lower hr c b ha] with n mx l
    intro even
    obtain ⟨d,v,u⟩ := l even
    apply u.trans_le
    unfold center
    apply sub_le_sub _ le_rfl
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (mx even).2 v) (by positivity)
  · intro a ha
    apply eventually_inf_principal.mpr
    filter_upwards [maximum hr h c b,upper hr h ha] with n mx up
    intro even
    exact up _ (mx even).1
theorem formula (hr : 0 < r) (h : tight P hr) (c : count P r) (b : basis P r) :
    ∃ e : ℕ → ℝ, Tendsto e evens (𝓝 0) ∧ ∀ᶠ n in atTop, Even n →
      (latest P hr n : ℝ) = (n:ℝ)/(2*r) * (log n - log (4+2*(r:ℝ)) + e n) := by
  let e := fun n => (r:ℝ) * (center r n (latest P hr n)-endpoint r)
  have t := ((limit hr h c b).sub_const (endpoint r)).const_mul (r:ℝ)
  rw [sub_self,mul_zero] at t
  refine ⟨e,t,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro _
  unfold e center endpoint
  field_simp
  ring
theorem necessary (hr : 0 < r) (h : tight P hr) (N : ℕ → ℕ) (growth : Tendsto N atTop atTop)
    (x : Fin r → ℝ) (y : ℕ → Fin r → ℝ)
    (cv : ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (x i)))
    (mem : ∀ᶠ n in atTop, attainable P r (N n) (y n)) :
    Monotone x ∧ (∑ i, x i) ≤ -log (4+2*(r:ℝ)) := by
  let a := x ⟨0,hr⟩-1
  obtain ⟨m,hm⟩ := eventually_atTop.1 (mem.and ((cv ⟨0,hr⟩).eventually
    (lt_mem_nhds (show a < x ⟨0,hr⟩ by unfold a; linarith))))
  have pick (j : ℕ) : ∃ d : Fin r → ℕ, witness P (N (m+j)) d ∧
      a ≤ center r (N (m+j)) (d ⟨0,hr⟩) ∧ ∀ i, y (m+j) i = center r (N (m+j)) (d i) := by
    obtain ⟨⟨g,h,u,v,d,e,q⟩,l⟩ := hm (m+j) (by omega)
    exact ⟨d,⟨g,h,u,v,e⟩,by rw [← q];exact l.le,q⟩
  choose D data using pick
  have sh : Tendsto (fun j => m+j) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun j l => by omega
  obtain ⟨φ,z,inc,s,u,t⟩ := h a (fun j => N (m+j)) D (growth.comp sh)
    (fun j => (data j).1) (fun j => (data j).2.1)
  have eq : x = z := by
    funext i
    apply tendsto_nhds_unique (((cv i).comp sh).comp inc.tendsto_atTop)
    exact (t i).congr' (Eventually.of_forall fun j => ((data (φ j)).2.2 i).symm)
  exact eq.symm ▸ And.intro s u
end
end Coupon.Latest
namespace Coupon.Sequential
open Filter Real WindowGrid ScaleLimits DrawGrid RolleZeros LastDraw Families
open scoped Topology Classical
noncomputable section
def First (n k : ℕ) (g h : List ℕ) :=
  Late.valid n g ∧ Late.valid n h ∧ 4 ≤ k ∧ 2*k ≤ n ∧
    (∀ j < k, g.count j = h.count j) ∧ h.count k < g.count k
def coeff (r n k : ℕ) (g h : List ℕ) (i : ℕ) : ℝ :=
  (Late.delta g h (k+2*i) : ℝ) / RoundCounts.scale n r i
def Band (P : Law) (r : ℕ) :=
  ∀ (a : ℝ) (N K : ℕ → ℕ) (g h : ℕ → List ℕ), Tendsto N atTop atTop →
    (∀ m, First (N m) (K m) (g m) (h m)) →
    ∃ (I : Domains) (ε : Frame) (U : ℕ → ℕ) (B : ℝ),
      (∀ m, (I m).OrdConnected) ∧ (∀ m, ∀ y ∈ I m, 0 < y) ∧
      (∀ m, ∀ y ∈ I m, y ≤ B) ∧ (∀ i ≤ r, Small I r (ε i)) ∧
      (∀ t : ℝ, ∀ᶠ m in atTop, start r (N m) t ≤ U m) ∧
      ∀ᶠ m in atTop, (U m:ℝ)/N m ≤ log (N m) ∧
        (∀ d, U m ≤ d → 0 < diff P (g m) (h m) d) ∧
        ∀ d ∈ Set.Icc (start r (N m) a) (U m), coord r (N m) (K m) d ∈ I m ∧
          ∃ t : ℝ, 0 < t ∧ model r ε m (coeff r (N m) (K m) (g m) (h m))
            (coord r (N m) (K m) d) = t*diff P (g m) (h m) d
variable {r n k : ℕ} {P : Law} {g h : List ℕ}
theorem bounds (hr : 0 < r) (v : First n k g h) :
    1 ≤ |coeff r n k g h 0| ∧ ((k:ℝ)+2*r)*|coeff r n k g h r| ≤ 1 := by
  obtain ⟨ag,ah,lo,hi,_,gt⟩ := v
  have p : 0 < n := by omega
  have q : (1:ℤ) ≤ Late.delta g h k := by unfold Late.delta;omega
  have q' : (1:ℝ) ≤ (Late.delta g h k:ℝ) := by exact_mod_cast q
  constructor
  · simpa [coeff,RoundCounts.scale] using q'.trans (le_abs_self _)
  · let d := Late.delta g h (k+2*r)
    have e : (d.natAbs:ℝ) = |(d:ℝ)| := by
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    have z : (d.natAbs:ℝ)*((k:ℝ)+2*r) ≤ n := by
      exact_mod_cast Late.delta_volume g h (k+2*r) n ag.1 ah.1
    rw [e,mul_comm] at z
    rw [coeff,RoundCounts.top _ p hr,abs_div,abs_of_pos (by positivity : (0:ℝ) < n),
      ← mul_div_assoc,div_le_one (by positivity : (0:ℝ) < n)]
    exact z
theorem prepare (hr : 0 < r) (band : Band P r) (a : ℝ)
    (N K : ℕ → ℕ) (g h : ℕ → List ℕ) (growth : Tendsto N atTop atTop)
    (v : ∀ m, First (N m) (K m) (g m) (h m)) :
    ∃ (I : Domains) (ε : Frame) (U : ℕ → ℕ) (B : ℝ),
      (∀ m, (I m).OrdConnected) ∧ (∀ m, ∀ y ∈ I m, 0 < y) ∧
      (∀ m, ∀ y ∈ I m, y ≤ B) ∧ (∀ i ≤ r, Small I r (ε i)) ∧
      ∀ᶠ m in atTop, 0 < N m ∧ start r (N m) (a-1) + (r+1) ≤ start r (N m) a ∧
        (U m:ℝ)/N m ≤ log (N m) ∧ (∀ d, U m ≤ d → 0 < diff P (g m) (h m) d) ∧
        Models (diff P (g m) (h m)) (I m) (model r ε m (coeff r (N m) (K m) (g m) (h m)))
          (coord r (N m) (K m)) (start r (N m) (a-1)) (U m) ∧
        AtMost (I m) (model r ε m (coeff r (N m) (K m) (g m) (h m))) r := by
  obtain ⟨I,ε,U,B,hc,hp,hb,sm,_,q⟩ := band (a-1) N K g h growth v
  refine ⟨I,ε,U,B,hc,hp,hb,sm,?_⟩
  filter_upwards [q,growth.eventually (threshold hr a),analytic hr hc hp sm] with m hq hn h
  obtain ⟨cont,z⟩ := h _ (abs_pos.mp (lt_of_lt_of_le zero_lt_one (bounds hr (v m)).1))
  have k : 2*(K m:ℝ) ≤ N m := by exact_mod_cast (v m).2.2.2.1
  exact ⟨hn.1,hn.2,hq.1,hq.2.1,
    ⟨hc m,cont,(ScaleLimits.anti hn.1 (by positivity) k r).strictAntiOn _,hq.2.2⟩,z⟩
def Oriented (P : Law) :=
  ∀ (n : ℕ) (g h : List ℕ), Late.valid n g → Late.valid n h →
    (∀ i, diff P g h i = 0) ∨
      ∃ G H k, First n k G H ∧ ∀ d, Reversal (diff P g h) d ↔ Reversal (diff P G H) d
theorem uniform (hr : 0 < r) (band : Band P r) (o : Oriented P) : Families.count P r := by
  intro a
  by_contra bad
  have pick (m : ℕ) : ∃ n ≥ m, ∃ G H k, First n k G H ∧
      ¬∃ S : Finset ℕ, S.card ≤ r ∧
        ∀ d, d ∈ S ↔ a ≤ center r n d ∧ Reversal (diff P G H) d := by
    by_contra no
    apply bad
    filter_upwards [eventually_ge_atTop m] with n l
    intro g h vg vh
    rcases o n g h vg vh with z|⟨G,H,k,u,v⟩
    · refine ⟨∅,by simp,?_⟩
      intro d
      simp [Reversal,Crossing,z]
    · simp_rw [v]
      exact by_contra fun e => no ⟨n,l,G,H,k,u,e⟩
  choose N grow G H K f using pick
  have tend : Tendsto N atTop atTop :=
    tendsto_atTop.2 fun m => (eventually_ge_atTop m).mono fun n l => l.trans (grow n)
  obtain ⟨_,_,_,_,_,_,_,_,e⟩ := prepare hr band a N K G H tend (fun m => (f m).1)
  obtain ⟨m,p,l,_,t,z,v⟩ := e.exists
  obtain ⟨S,c,h⟩ := at_most_tail z v t _ l
  exact (f m).2 ⟨S,c,fun d => by rw [h,cutoff p]⟩
theorem orient_witness (hr : 0 < r) (o : Oriented P) {D : Fin r → ℕ}
    (d : Latest.witness P n D) :
    ∃ G H k, First n k G H ∧ Last (diff P G H) D := by
  obtain ⟨g,h,u,v,q⟩ := d
  rcases o n g h u v with z|⟨G,H,k,t,e⟩
  · obtain ⟨a,f⟩ := q.2.1 ⟨0,hr⟩
    exact ((ends f).1 (z a)).elim
  · refine ⟨G,H,k,t,?_⟩
    simp only [Last,← e]
    exact q
theorem tightness (hr : 0 < r) (band : Band P r) (o : Oriented P) : Latest.tight P hr := by
  intro a N D growth wit lo
  choose G H K u using fun m => orient_witness hr o (wit m)
  have v (m : ℕ) := (u m).1
  let A := fun m => coeff r (N m) (K m) (G m) (H m)
  let w := fun m => coord r (N m) (K m)
  obtain ⟨I,ε,U,B,hc,hp,bd,sm,ok⟩ := prepare hr band a N K G H growth v
  have select (m : ℕ) (cond : 0 < N m ∧ start r (N m) (a-1) + (r+1) ≤ start r (N m) a ∧
      (U m:ℝ)/N m ≤ log (N m) ∧ (∀ d, U m ≤ d → 0 < diff P (G m) (H m) d) ∧
      Models (diff P (G m) (H m)) (I m) (model r ε m (A m)) (w m)
        (start r (N m) (a-1)) (U m) ∧ AtMost (I m) (model r ε m (A m)) r) :
      ∃ y, Roots (I m) (model r ε m (A m)) r y ∧
        ∀ i : Fin r, (D m i:ℝ)/N m ≤ log (N m) ∧
          ∃ j < D m i, D m i ≤ j+(r+1) ∧ w m (D m i) < y i.rev.val ∧ y i.rev.val < w m j := by
    obtain ⟨p,l,b,t,modl,z⟩ := cond
    let x := fun i : ℕ => if hi : i < r then D m (Fin.rev ⟨i,hi⟩) else 0
    have e (i : Fin r) : x i.val = D m i.rev := by simp [x,i.isLt]
    have mem (i : ℕ) (hi : i < r) :
        start r (N m) (a-1) + (r+1) ≤ x i ∧ Reversal (diff P (G m) (H m)) (x i) := by
      rw [e ⟨i,hi⟩]
      have q := (cutoff p _ _ _).mpr (lo m)
      have d := (u m).2.1.monotone (show (⟨0,hr⟩ : Fin r) ≤ (⟨i,hi⟩ : Fin r).rev
        from Fin.mk_le_mk.mpr (Nat.zero_le _))
      exact ⟨l.trans (q.trans d),(u m).2.2.1 _⟩
    have dec (i : ℕ) (hi : i+1 < r) : x (i+1) < x i := by
      rw [e ⟨i+1,hi⟩,e ⟨i,by omega⟩]
      exact (u m).2.1 (Fin.rev_lt_rev.mpr (Fin.mk_lt_mk.mpr (by omega)))
    obtain ⟨y,h,q⟩ := from_end modl z t r x mem dec
    refine ⟨y,h,?_⟩
    intro i
    obtain ⟨j,c,d,f⟩ := q i.rev.val i.rev.isLt
    have high := (in_band modl z t (mem _ i.rev.isLt).1 c).2.1
    rw [e i.rev,Fin.rev_rev] at c d f high
    exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast high : (D m i:ℝ) ≤ U m)
      (by positivity)).trans b,j,c.1,d,f⟩
  let good := fun (m : ℕ) (y : ℕ → ℝ) => Roots (I m) (model r ε m (A m)) r y ∧
    ∀ i : Fin r, (D m i:ℝ)/N m ≤ log (N m) ∧
      ∃ j < D m i, D m i ≤ j+(r+1) ∧ w m (D m i) < y i.rev.val ∧ y i.rev.val < w m j
  have pick (m : ℕ) : ∃ y, (∃ z, good m z) → good m y := by
    by_cases h : ∃ z, good m z
    · obtain ⟨y,v⟩ := h
      exact ⟨y,fun _ => v⟩
    · exact ⟨fun _ => 0,fun v => (h v).elim⟩
  choose y hy using pick
  have ev : ∀ᶠ m in atTop, good m (y m) := ok.mono fun m q => hy m (select m q)
  obtain ⟨φ,x,_,inc,m,d,l,_⟩ := BoundaryLimit.coordinates (k := fun n => (K n:ℝ)) (A := A)
    (u := y) D growth hc hp bd sm (fun n => (bounds hr (v n)).1)
    (fun n => by exact_mod_cast (v n).2.2.1) (fun n => (bounds hr (v n)).2)
    (ev.mono fun _ h => h.1)
    (ev.mono fun n h => ⟨by exact_mod_cast (v n).2.2.2.1,(u n).2.1,h.2⟩)
  exact ⟨φ,x,inc,m,d,l⟩
end
end Coupon.Sequential
namespace Coupon.BandLimit
open Filter Real RolleZeros Sequential Families WindowGrid ScaleLimits RoundCounts
open scoped Topology Classical
noncomputable section
variable {P : Law} {r : ℕ} {x : Fin r → ℝ} {g h : ℕ → List ℕ}
def row (P : Law) (x : Fin r → ℝ) (g h : ℕ → List ℕ) (q n : ℕ)
    (E : ℕ → ℝ → ℝ) :=
  ∀ t : ℝ, -(q:ℝ) ≤ t → t ≤ q →
    (∀ i ≤ r, |E i (coord r n 4 (start r n t))| ≤ 1 / ((q:ℝ)+1)) ∧
      (Even n → ∃ v : ℝ, 0 < v ∧
        model r (fun i _ => E i) n (normalized (FactorProduct.product x).coeff n r)
          (coord r n 4 (start r n t)) = v*diff P (g n) (h n) (start r n t))
theorem monotone (r n : ℕ) : Monotone (start r n) := by
  intro a b le
  exact Nat.ceil_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add_left le _) (by positivity)) (by norm_num))
theorem approx {I : Domains} {ε : Frame} (small : ∀ i ≤ r, Small I r (ε i))
    (q : ℕ) :
    ∀ᶠ m in atTop, ∀ y ∈ I m, ∀ i ≤ r, |ε i m y| ≤ 1 / ((q:ℝ)+1) := by
  have e : ∀ᶠ m in atTop, ∀ i ∈ Finset.range (r+1), ∀ y ∈ I m,
      |ε i m y| ≤ 1 / ((q:ℝ)+1) := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have l : Limit I 0 (ε i) := (small i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).1 0
      (Nat.zero_le _)
    have z := l.abs.eventually (gt_mem_nhds
      (show |(0:ℝ)| < 1 / ((q:ℝ)+1) by rw [abs_zero];positivity))
    exact (along_iff I (fun t => |ε i t.1 t.2| ≤ 1 / ((q:ℝ)+1))).mp (z.mono fun _ h => h.le)
  exact e.mono fun m h y hy i hi => h i (Finset.mem_range.mpr (by omega)) y hy
theorem regular (band : Band P r)
    (fit : ∀ᶠ n in atTop, Even n → fits r n x (g n) (h n)) (q : ℕ) :
    ∀ᶠ n in atTop, ∃ E, row P x g h q n E := by
  by_contra bad
  have pick (m : ℕ) : ∃ n ≥ m, 8 ≤ n ∧ Even n ∧ fits r n x (g n) (h n) ∧
      ¬∃ E, row P x g h q n E := by
    by_contra no
    apply bad
    filter_upwards [fit,eventually_ge_atTop 8,eventually_ge_atTop m] with n u v w
    by_cases even : Even n
    · exact by_contra fun e => no ⟨n,w,v,even,u even,e⟩
    · refine ⟨fun _ _ => 0,?_⟩
      intro t _ _
      exact ⟨fun _ _ => by rw [abs_zero];positivity,fun e => (even e).elim⟩
  choose N grow d using pick
  have gn : Tendsto N atTop atTop :=
    tendsto_atTop.2 fun m => (eventually_ge_atTop m).mono fun n l => l.trans (grow n)
  have v (m : ℕ) : First (N m) 4 (g (N m)) (h (N m)) := by
    obtain ⟨e,_,⟨a,b,f,u,_⟩,_⟩ := d m
    unfold Late.delta at f
    exact ⟨a,b,le_rfl,e,u,by omega⟩
  obtain ⟨I,ε,U,_,_,_,_,sm,hi,ev⟩ := band (-(q:ℝ)) N (fun _ => 4) (g ∘ N) (h ∘ N) gn v
  obtain ⟨m,⟨_,_,grid⟩,high,est⟩ := (ev.and ((hi q).and (approx sm q))).exists
  apply (d m).2.2.2
  refine ⟨fun i => ε i m,?_⟩
  intro t l u
  obtain ⟨hj,b,a,hb⟩ := grid (start r (N m) t)
    ⟨monotone _ _ l, (monotone _ _ u).trans high⟩
  norm_num only [Nat.cast_ofNat] at hj hb
  refine ⟨est _ hj,fun _ => ⟨b,a,?_⟩⟩
  refine Eq.trans ?_ hb
  unfold model
  apply Finset.sum_congr rfl
  intro i hi
  rw [Sequential.coeff,Function.comp_apply,Function.comp_apply,
    (d m).2.2.1.2.2.2.2 i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rfl
theorem fixed (band : Band P r) : Families.basis P r := by
  intro x g h fit
  choose u hu using fun q => eventually_atTop.1 (regular band fit q)
  obtain ⟨f,lim,ok⟩ := Diagonal.choose_level u
  have pick (n : ℕ) : ∃ E, u (f n) ≤ n → row P x g h (f n) n E := by
    by_cases e : u (f n) ≤ n
    · obtain ⟨E,v⟩ := hu (f n) n e
      exact ⟨E,fun _ => v⟩
    · exact ⟨fun _ _ => 0,fun z => (e z).elim⟩
  choose E v using pick
  have step (t : ℝ) : ∀ᶠ n in atTop,
      (∀ i ≤ r, |E n i (coord r n 4 (start r n t))| ≤ 1 / ((f n:ℝ)+1)) ∧
      (Even n → ∃ a : ℝ, 0 < a ∧
        model r (fun i n => E n i) n (normalized (FactorProduct.product x).coeff n r)
          (coord r n 4 (start r n t)) = a*diff P (g n) (h n) (start r n t)) := by
    have l : Tendsto (fun n => (f n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp lim
    filter_upwards [ok,l.eventually (eventually_ge_atTop |t|)] with n a b
    exact v n a t (abs_le.mp b).1 (abs_le.mp b).2
  refine ⟨fun i n => E n i,?_,fun t => (step t).mono fun _ h => h.2⟩
  intro t i hi
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero,Real.norm_eq_abs]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    ((step t).mono fun _ h => h.1 i hi) (tendsto_one_div_add_atTop_nhds_zero_nat.comp lim)
theorem conclusions (hr : 0 < r) (o : Oriented P) (band : Band P r) :
    Families.count P r ∧
    (∀ᶠ n in atTop, Even n → IsGreatest (Latest.locations P hr n) (Latest.latest P hr n)) ∧
    (∃ e : ℕ → ℝ, Tendsto e Latest.evens (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, Even n →
      (Latest.latest P hr n : ℝ) = (n:ℝ)/(2*r) * (log n-log (4+2*(r:ℝ))+e n)) ∧
    (∀ (N : ℕ → ℕ), Tendsto N atTop atTop → ∀ (x : Fin r → ℝ) (y : ℕ → Fin r → ℝ),
      (∀ i, Tendsto (fun n => y n i) atTop (𝓝 (x i))) →
      (∀ᶠ n in atTop, attainable P r (N n) (y n)) →
      Monotone x ∧ (∑ i, x i) ≤ -log (4+2*(r:ℝ))) ∧
    ∀ x : Fin r → ℝ, Monotone x → (∑ i, x i) ≤ -log (4+2*(r:ℝ)) →
      ∃ y : ℕ → Fin r → ℝ, (∀ᶠ n in atTop, Even n → attainable P r n (y n)) ∧
        ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (x i)) := by
  have c := Sequential.uniform hr band o
  have b := fixed band
  have t := tightness hr band o
  exact ⟨c,Latest.maximum hr t c b,Latest.formula hr t c b,Latest.necessary hr t,
    Families.boundary hr c b⟩
end
end Coupon.BandLimit
namespace Coupon.GraphBand
open Real Filter Sequential Families RolleZeros ProbabilityBridge Unions WindowGrid ScaleLimits
open scoped Topology Classical
noncomputable section
theorem valid {g : List ℕ} {n : ℕ} (v : Late.valid n g) : admissible g :=
  fun i hi => ⟨(v.2 i hi).2,(v.2 i hi).1⟩
theorem first {g h : List ℕ} {n k : ℕ} (a : Late.valid n g) (b : Late.valid n h)
    (low : ∀ j < k, g.count j = h.count j) (lt : h.count k < g.count k) :
    First n k g h := by
  obtain ⟨pa,pb⟩ := TailFinish.cancel g h
  have ea := pa.sum_eq
  have eb := pb.sum_eq
  rw [List.sum_append] at ea eb
  have e : (h.diff g).sum = (g.diff h).sum := by linarith [a.1,b.1]
  have hl := TailFinish.lower g h k (valid a) low
  have hr := TailFinish.lower h g k (valid b) fun i l => (low i l).symm
  have hk := (a.2 k (List.count_pos_iff.mp (by omega))).1
  have cl : 0 < (g.diff h).count k := by rw [List.count_diff];omega
  have cr : (h.diff g).count k = 0 := by rw [List.count_diff];omega
  have sk := TailFinish.size _ _ k e (by omega) hl hr cl cr
  exact ⟨a,b,hk,by have := a.1; omega,low,lt⟩
theorem orient : Oriented probability := by
  intro n g h u v
  by_cases e : ∀ i, g.count i = h.count i
  · exact .inl fun d => sub_eq_zero.mpr (TailFinish.equal (valid u) (valid v) e d)
  push Not at e
  let k := Nat.find e
  have ne : g.count k ≠ h.count k := Nat.find_spec e
  have l : ∀ i < k, g.count i = h.count i := fun i hi => not_not.mp (Nat.find_min e hi)
  rcases lt_or_gt_of_ne ne with lt|lt
  · refine .inr ⟨h,g,k,first v u (fun i hi => (l i hi).symm) lt,?_⟩
    have eq : diff probability h g = fun d => -diff probability g h d := by
      funext d
      simp [diff]
    intro d
    rw [eq,LastDraw.negated]
  · exact .inr ⟨g,h,k,first u v l lt,fun _ => Iff.rfl⟩
def last (n : ℕ) := ⌊(n:ℝ)*log n⌋₊
theorem overlap : ∀ᶠ n : ℕ in atTop, TailWindow.start n 20 ≤ last n ∧
    (last n:ℝ)/n ≤ log n := by
  have ln : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ln.eventually (eventually_ge_atTop 22),eventually_gt_atTop 0] with n h p
  have np : (1:ℝ) ≤ n := by exact_mod_cast p
  have q : 0 ≤ log n := by linarith
  rw [last,TailWindow.start,Nat.ceil_le,div_le_iff₀ (by positivity : (0:ℝ) < n)]
  constructor
  · nlinarith [Nat.lt_floor_add_one ((n:ℝ)*log n),
      mul_nonneg (show (0:ℝ) ≤ n by positivity) (show 0 ≤ log n-22 by linarith)]
  · rw [mul_comm (log n)]
    exact Nat.floor_le (by positivity)
def Interpolation (r : ℕ) :=
  ∀ (a : ℝ) (N K : ℕ → ℕ) (g h : ℕ → List ℕ), Tendsto N atTop atTop →
    (∀ m, First (N m) (K m) (g m) (h m)) →
    ∃ (I : Domains) (ε : Frame) (B : ℝ),
      (∀ m, (I m).OrdConnected) ∧ (∀ m, ∀ y ∈ I m, 0 < y) ∧
      (∀ m, ∀ y ∈ I m, y ≤ B) ∧ (∀ i ≤ r, Small I r (ε i)) ∧
      ∀ᶠ m in atTop, ∀ d ∈ Set.Icc (start r (N m) a) (last (N m)),
        coord r (N m) (K m) d ∈ I m ∧ ∃ t : ℝ, 0 < t ∧
        model r ε m (Sequential.coeff r (N m) (K m) (g m) (h m))
          (coord r (N m) (K m) d) = t*diff probability (g m) (h m) d
theorem transfer {r : ℕ} (hr : 0 < r) (input : Interpolation r) : Band probability r := by
  intro a N K g h growth v
  obtain ⟨I,ε,B,u,p,b,s,t⟩ := input a N K g h growth v
  refine ⟨I,ε,last ∘ N,B,u,p,b,s,?_,?_⟩
  · intro x
    filter_upwards [growth.eventually (Endpoint.below hr x),
      growth.eventually (eventually_gt_atTop 0)] with m l pos
    apply Nat.le_floor
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : (0:ℝ) < N m)).mp l
  · filter_upwards [growth.eventually overlap,growth.eventually TailFinish.finish,t] with m le win e
    obtain ⟨ag,ah,_,_,l,k⟩ := v m
    refine ⟨le.2,?_,e⟩
    intro d hd
    exact sub_pos.mpr (win _ _ _ _ (valid ag) (valid ah) ag.1 ah.1 l k (le.1.trans hd))
theorem final_positions {r : ℕ} (hr : 0 < r) (input : Interpolation r) :
    Families.count probability r ∧
    (∀ᶠ n in atTop, Even n → IsGreatest (Latest.locations probability hr n) (Latest.latest probability hr n)) ∧
    (∃ e : ℕ → ℝ, Tendsto e Latest.evens (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, Even n →
      (Latest.latest probability hr n : ℝ) = (n:ℝ)/(2*r) * (log n-log (4+2*(r:ℝ))+e n)) ∧
    (∀ (N : ℕ → ℕ), Tendsto N atTop atTop → ∀ (x : Fin r → ℝ) (y : ℕ → Fin r → ℝ),
      (∀ i, Tendsto (fun n => y n i) atTop (𝓝 (x i))) →
      (∀ᶠ n in atTop, attainable probability r (N n) (y n)) →
      Monotone x ∧ (∑ i, x i) ≤ -log (4+2*(r:ℝ))) ∧
    ∀ x : Fin r → ℝ, Monotone x → (∑ i, x i) ≤ -log (4+2*(r:ℝ)) →
      ∃ y : ℕ → Fin r → ℝ, (∀ᶠ n in atTop, Even n → attainable probability r n (y n)) ∧
        ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (x i)) :=
  BandLimit.conclusions hr orient (transfer hr input)
theorem square_positions (input : Interpolation 2) :
    ∃ (g h : ℕ → List ℕ) (d : ℕ → Fin 2 → ℕ),
      (∀ᶠ m in atTop, Late.valid (TwoRoots.size m) (g m) ∧ Late.valid (TwoRoots.size m) (h m) ∧
        Late.delta (g m) (h m) 4 = 1 ∧ Late.delta (g m) (h m) 6 = -5*(m:ℤ) ∧
        Late.delta (g m) (h m) 8 = 4*(m:ℤ)^2 ∧ LastDraw.Last (diff probability (g m) (h m)) (d m)) ∧
      (∀ i, Tendsto (fun m => center 2 (TwoRoots.size m) (d m i)) atTop (𝓝 (TwoRoots.x i))) ∧
      ∀ i, Tendsto (fun m => (d m i:ℝ)/((TwoRoots.size m:ℝ)*log (TwoRoots.size m)/4)) atTop (𝓝 1) :=
  PairLimit.pair probability (Sequential.uniform (by decide) (transfer (by decide) input) orient)
    (BandLimit.fixed (transfer (by decide) input))
end
end Coupon.GraphBand
namespace Coupon.AfterCrossing
open Filter Real Set WindowGrid DrawGrid RolleZeros LastDraw Families Sequential ProbabilityBridge
open scoped Topology Classical
noncomputable section
variable {s : ℕ → ℝ} {a b d L U : ℕ} {J : Set ℝ} {f : ℝ → ℝ} {w : ℕ → ℝ}
theorem late_root (m : Models s J f w L U) (tail : ∀ i, U ≤ i → 0 < s i)
    (l : L ≤ d) (neg : s d ≤ 0) : ∃ y ∈ J, f y = 0 ∧ y ≤ w d := by
  have u : d < U := lt_of_not_ge fun k => (tail d k).not_ge neg
  have md : d ∈ Icc L U := ⟨l,u.le⟩
  have mu : U ∈ Icc L U := ⟨l.trans u.le,le_rfl⟩
  obtain ⟨hd,t,pt,ed⟩ := m.2.2.2 d md
  obtain ⟨hu,v,pv,eu⟩ := m.2.2.2 U mu
  have sub := m.1.out hu hd
  have hi : 0 ≤ f (w U) := by rw [eu];exact (mul_pos pv (tail U le_rfl)).le
  have lo : f (w d) ≤ 0 := by rw [ed];exact mul_nonpos_of_nonneg_of_nonpos pt.le neg
  obtain ⟨y,hy,ey⟩ := intermediate_value_Icc' (m.2.2.1 md mu u).le
    (m.2.1.mono sub) (show (0:ℝ) ∈ Icc (f (w d)) (f (w U)) from ⟨lo,hi⟩)
  exact ⟨y,sub hy,ey,hy.2⟩
theorem strict (m : Models s J f w L U) (bound : AtMost J f 1)
    (tail : ∀ i, U ≤ i → 0 < s i) (low : L+2 ≤ b) (h : Reversal s b) :
    ∀ d, b ≤ d → 0 < s d := by
  obtain ⟨a,c⟩ := h
  obtain ⟨ha,hb,_⟩ := in_band m bound tail low c
  obtain ⟨y,hy,ey,lt,_⟩ := root m ha hb c
  intro d bd
  by_contra! bad
  obtain ⟨x,hx,ex,xl⟩ := late_root m tail (by omega) bad
  have du : d < U := lt_of_not_ge fun k => (tail d k).not_ge bad
  have le := m.2.2.1.antitoneOn (show b ∈ Icc L U from ⟨by omega,hb⟩)
    (show d ∈ Icc L U from ⟨by omega,du.le⟩) bd
  apply bound (fun i => if i = 0 then x else y)
  constructor
  · intro i _
    simp only
    split
    · exact ⟨hx,ex⟩
    · exact ⟨hy,ey⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact (xl.trans le).trans_lt lt
theorem uniform {P : Law} (band : Band P 1) (z : ℝ) :
    ∀ᶠ n in atTop, ∀ (g h : List ℕ) (k b : ℕ), First n k g h →
      z ≤ center 1 n b → Reversal (diff P g h) b → ∀ d, b ≤ d → 0 < diff P g h d := by
  by_contra bad
  have pick (i : ℕ) : ∃ n ≥ i, ∃ g h k b, First n k g h ∧
      z ≤ center 1 n b ∧ Reversal (diff P g h) b ∧ ∃ d ≥ b, diff P g h d ≤ 0 := by
    by_contra! u
    exact bad ((eventually_ge_atTop i).mono fun n hn => u n hn)
  choose N grow G H K B h using pick
  have tend : Tendsto N atTop atTop :=
    tendsto_atTop.2 fun m => (eventually_ge_atTop m).mono fun n l => l.trans (grow n)
  obtain ⟨_,_,_,_,_,_,_,_,e⟩ := prepare (by decide) band z N K G H tend (fun m => (h m).1)
  obtain ⟨m,p,l,_,t,w,v⟩ := e.exists
  obtain ⟨_,c,r,d,u,q⟩ := h m
  have low := l.trans ((cutoff p _ _ _).mpr c)
  exact (strict w v t low r d u).not_ge q
theorem direction (input : GraphBand.Interpolation 1) (z : ℝ) :
    ∀ᶠ n in atTop, ∀ (g h : List ℕ) (k b : ℕ), Late.valid n g → Late.valid n h →
      (∀ j < k, g.count j = h.count j) → h.count k < g.count k →
      z ≤ center 1 n b → Reversal (diff probability g h) b →
      ∀ d, b ≤ d → probability h d < probability g d := by
  filter_upwards [uniform (GraphBand.transfer (by decide) input) z] with n u
  intro g h k b vg vh l p hb r d t
  exact sub_pos.mp (u g h k b (GraphBand.first vg vh l p) hb r d t)
end
end Coupon.AfterCrossing
namespace Coupon.SpecialRanks
open Filter Real Families ProbabilityBridge Latest
open scoped Topology Classical
noncomputable section
theorem one (input : GraphBand.Interpolation 1) :
    (∀ᶠ n in atTop, Even n → IsGreatest (locations probability (show 0 < 1 by decide) n)
      (latest probability (show 0 < 1 by decide) n)) ∧
    (∃ e : ℕ → ℝ, Tendsto e evens (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, Even n →
      (latest probability (show 0 < 1 by decide) n : ℝ) =
        (n:ℝ)/2 * (log n - log 6 + e n)) := by
  obtain ⟨_,a,⟨e,t,q⟩,_⟩ := GraphBand.final_positions (by decide) input
  refine ⟨a,e,t,?_⟩
  filter_upwards [q] with n h
  intro ev
  convert h ev using 1
  norm_num
theorem two (input : GraphBand.Interpolation 2) :
    (∀ᶠ n in atTop, Even n → IsGreatest (locations probability (show 0 < 2 by decide) n)
      (latest probability (show 0 < 2 by decide) n)) ∧
    (∃ e : ℕ → ℝ, Tendsto e evens (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, Even n →
      (latest probability (show 0 < 2 by decide) n : ℝ) =
        (n:ℝ)/4 * (log n - log 8 + e n)) := by
  obtain ⟨_,a,⟨e,t,q⟩,_⟩ := GraphBand.final_positions (by decide) input
  refine ⟨a,e,t,?_⟩
  filter_upwards [q] with n h
  intro ev
  convert h ev using 1
  norm_num
end
end Coupon.SpecialRanks
namespace Coupon.SplitBand
open Filter Real DrawGrid WindowGrid ScaleLimits RolleZeros Families Sequential ProbabilityBridge
open scoped Topology Classical
noncomputable section
def swapRow {α : Type} (p : ℕ → Prop) (u v : ℕ → α) (i : ℕ) := if p i then u i else v i
theorem derivatives (p : ℕ → Prop) (u v : Field) (j n : ℕ) :
    (eulerD^[j]) (swapRow p u v) n = swapRow p ((eulerD^[j]) u) ((eulerD^[j]) v) n := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    funext x
    by_cases e : p n <;> simp only [eulerD,ih] <;> simp [swapRow,e,eulerD]
theorem small (p : ℕ → Prop) {I J : Domains} {r : ℕ} {u v : Field}
    (h : Small I r u) (k : Small J r v) :
    Small (swapRow p I J) r (swapRow p u v) := by
  constructor
  · intro j l
    apply tendsto_def.mpr
    intro S hs
    have left := (along_iff I _).mp (tendsto_def.mp (h.1 j l) S hs)
    have right := (along_iff J _).mp (tendsto_def.mp (k.1 j l) S hs)
    apply (along_iff _ _).mpr
    filter_upwards [left,right] with n a b
    intro x hx
    rw [derivatives]
    by_cases e : p n
    · simp only [swapRow,e,ite_true] at hx ⊢
      exact a x hx
    · simp only [swapRow,e,ite_false] at hx ⊢
      exact b x hx
  · intro j l
    apply (along_iff _ _).mpr
    filter_upwards [(along_iff I _).mp (h.2 j l),(along_iff J _).mp (k.2 j l)] with n a b
    intro x hx
    rw [derivatives]
    by_cases e : p n
    · simp only [swapRow,e,ite_true] at hx ⊢
      exact a x hx
    · simp only [swapRow,e,ite_false] at hx ⊢
      exact b x hx
def Fits (r : ℕ) (a : ℝ) (I : Domains) (ε : Frame)
    (m n k : ℕ) (g h : List ℕ) :=
  ∀ d ∈ Set.Icc (start r n a) (GraphBand.last n),
    coord r n k d ∈ I m ∧ ∃ t : ℝ, 0 < t ∧
      model r ε m (Sequential.coeff r n k g h) (coord r n k d) = t*diff probability g h d
def Piece (r : ℕ) (a : ℝ) (N K : ℕ → ℕ) (g h : ℕ → List ℕ) (p : ℕ → Prop) :=
  ∃ (I : Domains) (ε : Frame) (B : ℝ),
    (∀ m, (I m).OrdConnected) ∧ (∀ m, ∀ y ∈ I m, 0 < y) ∧
    (∀ m, ∀ y ∈ I m, y ≤ B) ∧ (∀ i ≤ r, Small I r (ε i)) ∧
    ∀ᶠ m in atTop, p m → Fits r a I ε m (N m) (K m) (g m) (h m)
def Branch (r : ℕ) (P : ℕ → Prop) :=
  ∀ (a : ℝ) (N K : ℕ → ℕ) (g h : ℕ → List ℕ), Tendsto N atTop atTop →
    (∀ m, First (N m) (K m) (g m) (h m)) → (∀ m, P (K m)) →
    Piece r a N K g h (fun _ => True)
variable {r : ℕ} {a : ℝ} {N K : ℕ → ℕ} {g h : ℕ → List ℕ} {p : ℕ → Prop}
theorem select {P : ℕ → Prop} (b : Branch r P) (t : Tendsto N atTop atTop)
    (v : ∀ m, First (N m) (K m) (g m) (h m)) (u : ∀ m, p m → P (K m))
    (q : ∀ m, ∃ j ≥ m, p j) :
    Piece r a N K g h p := by
  choose f hf using q
  let w := fun m => if p m then m else f m
  have ge (m : ℕ) : m ≤ w m := by
    unfold w
    split
    · exact le_rfl
    · exact (hf m).1
  have ok (m : ℕ) : p (w m) := by
    unfold w
    split
    · assumption
    · exact (hf m).2
  have tend : Tendsto w atTop atTop :=
    tendsto_atTop.2 fun i => (eventually_ge_atTop i).mono fun m l => l.trans (ge m)
  obtain ⟨I,ε,B,c,pos,bnd,s,e⟩ := b a (N ∘ w) (K ∘ w) (g ∘ w) (h ∘ w) (t.comp tend)
    (fun m => v (w m)) (fun m => u (w m) (ok m))
  refine ⟨I,ε,B,c,pos,bnd,s,?_⟩
  filter_upwards [e] with m em
  intro hm
  simpa only [Function.comp_apply,w,hm,ite_true] using em trivial
theorem glue (x : Piece r a N K g h p) (y : Piece r a N K g h (fun m => ¬ p m)) :
    Piece r a N K g h (fun _ => True) := by
  obtain ⟨I,ε,U,c,pi,hb,s,e⟩ := x
  obtain ⟨J,η,V,d,pj,kb,t,z⟩ := y
  refine ⟨swapRow p I J,fun i => swapRow p (ε i) (η i),max U V,?_,?_,?_,
    fun i l => small p (s i l) (t i l),?_⟩
  · intro m
    unfold swapRow
    split
    · exact c m
    · exact d m
  · intro m v
    unfold swapRow
    split
    · exact pi m v
    · exact pj m v
  · intro m v
    unfold swapRow
    split
    · exact fun l => (hb m v l).trans (le_max_left _ _)
    · exact fun l => (kb m v l).trans (le_max_right _ _)
  · filter_upwards [e,z] with m hm hn
    intro _
    by_cases b : p m
    · simpa only [Fits,model,swapRow,b,ite_true] using hm b
    · simpa only [Fits,model,swapRow,b,ite_false] using hn b
theorem eventually_all (x : Piece r a N K g h p) (y : ∀ᶠ m in atTop, p m) :
    Piece r a N K g h (fun _ => True) := by
  obtain ⟨I,ε,B,c,l,u,s,e⟩ := x
  refine ⟨I,ε,B,c,l,u,s,?_⟩
  filter_upwards [y,e] with m hm em
  exact fun _ => em hm
theorem combine (short : Branch r (fun k => k < 4*r+4))
    (long : Branch r (fun k => 4*r+4 ≤ k)) : GraphBand.Interpolation r := by
  intro a N K g h t v
  let q := fun m => K m < 4*r+4
  have left : (∀ m, ∃ j ≥ m, q j) → Piece r a N K g h q :=
    select short t v (fun _ z => z)
  have right : (∀ m, ∃ j ≥ m, ¬ q j) → Piece r a N K g h (fun m => ¬ q m) :=
    select long t v (fun _ z => le_of_not_gt z)
  have both : Piece r a N K g h (fun _ => True) := by
    by_cases x : ∀ m, ∃ j ≥ m, q j
    · by_cases y : ∀ m, ∃ j ≥ m, ¬ q j
      · exact glue (left x) (right y)
      push Not at y
      exact eventually_all (left x) (eventually_atTop.2 y)
    push Not at x
    obtain ⟨i,e⟩ := x
    exact eventually_all (right fun m => ⟨max i m,le_max_right _ _,e _ (le_max_left _ _)⟩)
      (eventually_atTop.2 ⟨i,e⟩)
  obtain ⟨I,ε,B,c,l,u,s,e⟩ := both
  exact ⟨I,ε,B,c,l,u,s,e.mono fun _ f => f trivial⟩
end
end Coupon.SplitBand
namespace Coupon.EulerArc
open Filter Real Metric RolleZeros
open scoped Topology Classical
noncomputable section
def arg (c t x : ℝ) := (c - log x) / t
def restrict (C T : ℕ → ℝ) (F : ℕ → ℂ → ℂ) : Field :=
  fun n x => (F n (arg (C n) (T n) x)).re
variable {C T : ℕ → ℝ} {F : ℕ → ℂ → ℂ} {n : ℕ} {x : ℝ}
theorem arg_deriv (c t : ℝ) (p : 0 < x) :
    HasDerivAt (arg c t) (-x⁻¹/t) x := by
  exact ((hasDerivAt_log p.ne').const_sub c).div_const t
theorem analytic {f : ℂ → ℂ} {z : ℂ} (a : AnalyticAt ℂ f z) (j : ℕ) :
    AnalyticAt ℂ (iteratedDeriv j f) z := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero]
  | succ j ih => rw [iteratedDeriv_succ];exact ih.deriv
theorem step (p : 0 < x) (a : AnalyticAt ℂ (F n) (arg (C n) (T n) x)) (j : ℕ) :
    HasDerivAt (fun y => (-1/T n)^j * (iteratedDeriv j (F n) (arg (C n) (T n) y)).re)
      ((-1/T n)^(j+1) * (iteratedDeriv (j+1) (F n) (arg (C n) (T n) x)).re / x) x := by
  have h := (analytic a j).differentiableAt.hasDerivAt.real_of_complex
    (z := arg (C n) (T n) x)
  rw [iteratedDeriv_succ]
  convert (h.comp x (arg_deriv (C n) (T n) p)).const_mul ((-1/T n)^j) using 1
  · rfl
  · rw [pow_succ]
    ring
theorem identity (j : ℕ) (p : 0 < x)
    (a : AnalyticAt ℂ (F n) (arg (C n) (T n) x)) :
    (eulerD^[j]) (restrict C T F) n x =
      (-1/T n)^j * (iteratedDeriv j (F n) (arg (C n) (T n) x)).re := by
  induction j generalizing x with
  | zero => simp [restrict]
  | succ j ih =>
    have c := Complex.continuous_ofReal.continuousAt.comp
      (arg_deriv (C n) (T n) p).continuousAt
    have d := (step p a j).congr_of_eventuallyEq (f₁ := (eulerD^[j]) (restrict C T F) n)
      (by
        filter_upwards [c.eventually a.eventually_analyticAt, lt_mem_nhds p] with y e u
        exact ih u e)
    rw [Function.iterate_succ_apply',eulerD,d.deriv]
    field_simp
theorem smooth (j : ℕ) (p : 0 < x)
    (a : AnalyticAt ℂ (F n) (arg (C n) (T n) x)) :
    DifferentiableAt ℝ ((eulerD^[j]) (restrict C T F) n) x := by
  have c := Complex.continuous_ofReal.continuousAt.comp
    (arg_deriv (C n) (T n) p).continuousAt
  apply HasDerivAt.differentiableAt ((step p a j).congr_of_eventuallyEq _)
  filter_upwards [c.eventually a.eventually_analyticAt, lt_mem_nhds p] with y e u
  exact identity j u e
theorem estimate (j : ℕ) {δ M : ℝ} (d : 0 < δ) (p : 0 < x) (t : 1 ≤ T n)
    (a : DifferentiableOn ℂ (F n) (ball (arg (C n) (T n) x : ℂ) (2*δ)))
    (b : ∀ z ∈ ball (arg (C n) (T n) x : ℂ) (2*δ), ‖F n z‖ ≤ M) :
    |(eulerD^[j]) (restrict C T F) n x| ≤ (j.factorial:ℝ)*M/δ^j := by
  have inc := closedBall_subset_ball (x := (arg (C n) (T n) x : ℂ))
    (show δ < 2*δ by linarith)
  have an := a.analyticOnNhd isOpen_ball _ (mem_ball_self (by positivity))
  have u : |(-1:ℝ)/T n| ≤ 1 := by
    rw [abs_div, abs_neg, abs_one, abs_of_pos (zero_lt_one.trans_le t), div_le_iff₀
      (zero_lt_one.trans_le t), one_mul]
    exact t
  rw [identity j p an,abs_mul,abs_pow]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) u)).trans
    ((Complex.abs_re_le_norm _).trans ?_)
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j d
    (a.diffContOnCl_ball inc) (fun z hz => b z (inc (sphere_subset_closedBall hz)))
def Control (I : Domains) (C T : ℕ → ℝ) (F : ℕ → ℂ → ℂ) :=
  ∃ (δ : ℝ) (M : ℕ → ℝ), 0 < δ ∧ Tendsto M atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ x ∈ I n,
      DifferentiableOn ℂ (F n) (ball (arg (C n) (T n) x : ℂ) (2*δ)) ∧
      ∀ z ∈ ball (arg (C n) (T n) x : ℂ) (2*δ), ‖F n z‖ ≤ M n
theorem small {I : Domains} (r : ℕ) (p : ∀ n, ∀ x ∈ I n, 0 < x)
    (t : ∀ n, 1 ≤ T n) (a : Control I C T F) : Small I r (restrict C T F) := by
  obtain ⟨δ,M,d,l,u⟩ := a
  constructor
  · intro j _
    have v : Tendsto (fun n => (j.factorial:ℝ)*M n/δ^j) atTop (𝓝 0) := by
      simpa using (l.const_mul (j.factorial:ℝ)).div_const (δ^j)
    apply Metric.tendsto_nhds.mpr
    intro ε e
    apply (along_iff I _).mpr
    filter_upwards [u,v.eventually (gt_mem_nhds e)] with n h hn
    intro x hx
    rw [Real.dist_eq,sub_zero]
    exact (estimate j d (p n x hx) (t n) (h x hx).1 (h x hx).2).trans_lt hn
  · intro j _
    apply (along_iff I _).mpr
    filter_upwards [u] with n h
    intro x hx
    exact smooth j (p n x hx) ((h x hx).1.analyticOnNhd isOpen_ball _ (mem_ball_self (by positivity)))
end
end Coupon.EulerArc
namespace Coupon.ArcBranch
open Filter Real Set EulerArc WindowGrid ScaleLimits RolleZeros Families ProbabilityBridge Sequential
open scoped Topology Classical
noncomputable section
def band (c u a : ℝ) := Icc ((a+c)/2) u
def domain (c t u a : ℝ) := Icc (exp (c-t*u)) (exp (c-t*((a+c)/2)))
variable {c t x a u : ℝ} {n k r d : ℕ} {g h : List ℕ}
theorem positive (hx : x ∈ domain c t u a) : 0 < x := (exp_pos _).trans_le hx.1
theorem inverse (pt : 0 < t) (hx : x ∈ domain c t u a) : arg c t x ∈ band c u a := by
  have lo := (Real.le_log_iff_exp_le (positive hx)).2 hx.1
  have hi := (Real.log_le_iff_le_exp (positive hx)).2 hx.2
  constructor
  · rw [arg,le_div_iff₀ pt]
    linarith
  · rw [arg,div_le_iff₀ pt]
    linarith
theorem upper (pc : 0 ≤ c) (lo : 2 ≤ t) (hi : t ≤ 4) (hx : x ∈ domain c t u a) :
    x ≤ exp (2*|a|) := by
  apply hx.2.trans
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) pc,
    mul_nonneg (sub_nonneg.mpr hi) (abs_nonneg a),
    mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ a+|a| by linarith [neg_le_abs a])]
theorem grid (p : 0 < n) (hd : d ∈ Icc (start r n a) (GraphBand.last n)) :
    (d:ℝ)/n ∈ band (log n/r) (log n) a := by
  have l := (cutoff p _ _ _).mp hd.1
  unfold WindowGrid.center at l
  have z : 1 ≤ (n:ℝ) := by exact_mod_cast p
  have u : (d:ℝ) ≤ n*log n := (Nat.cast_le.mpr hd.2).trans
    (Nat.floor_le (mul_nonneg (by positivity) (log_nonneg z)))
  constructor
  · rw [mul_div_assoc] at l
    linarith
  · rw [div_le_iff₀ (by positivity : (0:ℝ) < n),mul_comm]
    exact u
theorem parameter (v : First n k g h) :
    2 ≤ 2*tau n k ∧ 2*tau n k ≤ 4 := by
  have u := v.2.2.2.1
  have y := v.2.2.1
  obtain ⟨l,b⟩ := ratio (by omega : 0 < n) (show (0:ℝ) ≤ k by positivity) (by exact_mod_cast u)
  constructor <;> linarith
theorem point (v : First n k g h) (hd : d ∈ Icc (start r n a) (GraphBand.last n)) :
    coord r n k d ∈ domain (log n/r) (2*tau n k) (log n) a ∧
    arg (log n/r) (2*tau n k) (coord r n k d) = (d:ℝ)/n := by
  obtain ⟨l,b⟩ := parameter v
  have t : 0 < 2*tau n k := by linarith
  have z := v.2.2.1
  have w := v.2.2.2.1
  obtain ⟨u,y⟩ := grid (by omega : 0 < n) hd
  unfold coord
  constructor
  · exact ⟨Real.exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left y t.le) _),
      Real.exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left u t.le) _)⟩
  · rw [arg,Real.log_exp,sub_sub_cancel, mul_div_cancel_left₀ _ t.ne']
theorem scale (i : ℕ) (r n k d : ℕ) (g h : List ℕ) :
    Sequential.coeff r n k g h i * (coord r n k d)^i =
      (Late.delta g h (k+2*i):ℝ) * exp (-(i:ℝ)*(2*tau n k)*((d:ℝ)/n)) := by
  rw [Sequential.coeff,RoundCounts.scale,coord,← Real.exp_natCast_mul,div_mul_eq_mul_div,
    mul_div_assoc,← Real.exp_sub]
  congr 2
  ring
abbrev Errors := ℕ → ℕ → ℂ → ℂ
def value (F : Errors) (m r n k : ℕ) (g h : List ℕ) (α : ℝ) :=
  ∑ i ∈ Finset.range (r+1), (Late.delta g h (k+2*i):ℝ) * exp (-(i:ℝ)*(2*tau n k)*α) *
    (1+(F i m α).re)
def error (N K : ℕ → ℕ) (r : ℕ) (F : Errors) : Frame :=
  fun i => EulerArc.restrict (fun m => log (N m)/r) (fun m => 2*tau (N m) (K m)) (F i)
theorem model_value {m : ℕ} {N K : ℕ → ℕ} (F : Errors)
    (v : First (N m) (K m) g h) (hd : d ∈ Icc (start r (N m) a) (GraphBand.last (N m))) :
    model r (error N K r F) m (Sequential.coeff r (N m) (K m) g h)
        (coord r (N m) (K m) d) =
      value F m r (N m) (K m) g h ((d:ℝ)/N m) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [scale,error,EulerArc.restrict,(point v hd).2]
def Tube (r : ℕ) (a : ℝ) (N : ℕ → ℕ) (f : ℕ → ℂ → ℂ) :=
  ∃ (δ : ℝ) (M : ℕ → ℝ), 0 < δ ∧ Tendsto M atTop (𝓝 0) ∧
    ∀ᶠ m in atTop, ∀ y ∈ band (log (N m)/r) (log (N m)) a,
      DifferentiableOn ℂ (f m) (Metric.ball (y:ℂ) (2*δ)) ∧
      ∀ z ∈ Metric.ball (y:ℂ) (2*δ), ‖f m z‖ ≤ M m
def Data (r : ℕ) (P : ℕ → Prop) :=
  ∀ (a : ℝ) (N K : ℕ → ℕ) (G H : ℕ → List ℕ), Tendsto N atTop atTop →
    (∀ m, First (N m) (K m) (G m) (H m)) → (∀ m, P (K m)) →
    ∃ F : Errors, (∀ i ≤ r, Tube r a N (F i)) ∧
    ∀ᶠ m in atTop, ∀ d ∈ Icc (start r (N m) a) (GraphBand.last (N m)),
      ∃ t : ℝ, 0 < t ∧ value F m r (N m) (K m) (G m) (H m) ((d:ℝ)/N m) =
        t*diff probability (G m) (H m) d
theorem branch {P : ℕ → Prop} (input : Data r P) : SplitBand.Branch r P := by
  intro a N K G H grow v cond
  obtain ⟨F,z,fit⟩ := input a N K G H grow v cond
  let I := fun m => domain (log (N m)/r) (2*tau (N m) (K m)) (log (N m)) a
  have pos : ∀ m, ∀ y ∈ I m, 0 < y := fun _ _ h => positive h
  refine ⟨I,error N K r F, exp (2*|a|),fun m => ordConnected_Icc,pos,?_,?_,?_⟩
  · intro m x hx
    have b := (v m).2.2.1
    have t := (v m).2.2.2.1
    have p : 1 ≤ (N m:ℝ) := by exact_mod_cast (show 1 ≤ N m by omega)
    exact upper (div_nonneg (log_nonneg p) (by positivity))
      (parameter (v m)).1 (parameter (v m)).2 hx
  · intro i hi
    refine EulerArc.small r pos (fun m => le_trans (by norm_num : (1:ℝ) ≤ 2)
      (parameter (v m)).1) ?_
    obtain ⟨δ,M,hd,l,u⟩ := z i hi
    refine ⟨δ,M,hd,l,?_⟩
    filter_upwards [u] with m hm
    intro x hx
    exact hm _ (inverse (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (parameter (v m)).1) hx)
  · filter_upwards [fit] with m hm
    intro _ d hd
    refine ⟨(point (v m) hd).1,?_⟩
    rw [model_value F (v m) hd]
    exact hm d hd
theorem interpolation (short : Data r (fun k => k < 4*r+4))
    (long : Data r (fun k => 4*r+4 ≤ k)) : GraphBand.Interpolation r :=
  SplitBand.combine (branch short) (branch long)
end
end Coupon.ArcBranch
