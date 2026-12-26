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
namespace Coupon.RootOrder
open Real Filter Topology
theorem region {r : ℕ} (x : Fin r → ℝ) (a b k : ℝ)
    (ha : 1 ≤ |a|) (hk : 4 ≤ k) (hb : (k + 2*r)*|b| ≤ 1)
    (roots : |b| * (∏ i, exp (-x i)) = |a|) :
    ∑ i, x i ≤ -log (4 + 2*(r:ℝ)) := by sorry
theorem first_bound {r : ℕ} (hr : 0 < r) (x : Fin r → ℝ) (sorted : Monotone x)
    (hx : ∑ i, x i ≤ -log (4 + 2*(r:ℝ))) :
    x ⟨0,hr⟩ ≤ -log (4+2*(r:ℝ)) / (r:ℝ) := by sorry
theorem diagonal {r : ℕ} (hr : 0 < r) :
    (∑ _i : Fin r, -log (4+2*(r:ℝ)) / (r:ℝ)) = -log (4+2*(r:ℝ)) := by sorry
def inside {r : ℕ} (x : Fin r → ℝ) (δ : ℝ) (i : Fin r) :=
  x i - δ * ((r:ℝ) - i.val)
theorem inside_order {r : ℕ} (x : Fin r → ℝ) (sorted : Monotone x)
    (δ : ℝ) (hδ : 0 < δ) : StrictMono (inside x δ) := by sorry
theorem inside_budget {r : ℕ} (hr : 0 < r) (x : Fin r → ℝ)
    (hx : ∑ i, x i ≤ -log (4 + 2*(r:ℝ))) (δ : ℝ) (hδ : 0 < δ) :
    ∑ i, inside x δ i < -log (4+2*(r:ℝ)) := by sorry
theorem inside_limit {r : ℕ} (x : Fin r → ℝ) (i : Fin r) :
    Tendsto (fun δ : ℝ => inside x δ i) (𝓝[>] 0) (𝓝 (x i)) := by sorry
theorem leading_budget {r : ℕ} (x : Fin r → ℝ)
    (hx : ∑ i, x i < -log (4 + 2*(r:ℝ))) :
    (4+2*(r:ℝ)) * (∏ i, exp (x i)) < 1 := by sorry
theorem root_iff {r : ℕ} (x : Fin r → ℝ) (w : ℝ) :
    (∏ i, (1 - exp (x i) * w)) = 0 ↔ ∃ i, w = exp (-x i) := by sorry
theorem diagonal_inside {r : ℕ} (hr : 0 < r) :
    let x : Fin r → ℝ := fun _ => -log (4+2*(r:ℝ)) / (r:ℝ)
    (∀ δ > 0, StrictMono (inside x δ) ∧ (4+2*(r:ℝ)) * (∏ i, exp (inside x δ i)) < 1)
    ∧ (∀ i, Tendsto (fun δ : ℝ => inside x δ i) (𝓝[>] 0) (𝓝 (x i))) := by sorry
theorem after_normalization {r : ℕ} {a b : ℝ} (u v k m : ℕ → ℝ)
    (lower : ∀ n, 1 ≤ |u n|) (upper : ∀ n, (k n + 2*r)*|v n| ≤ 1)
    (short : ∀ n, 4 ≤ k n) (pos : ∀ n, 0 < m n)
    (lim₀ : Tendsto (fun n => u n / m n) atTop (𝓝 a))
    (lim₁ : Tendsto (fun n => v n / m n) atTop (𝓝 b)) :
    (4+2*(r:ℝ))*|b| ≤ |a| := by sorry
theorem normalized_region {r : ℕ} (x : Fin r → ℝ) (a b : ℝ) (hb : b ≠ 0)
    (bound : (4+2*(r:ℝ))*|b| ≤ |a|)
    (roots : |b| * (∏ i, exp (-x i)) = |a|) :
    ∑ i, x i ≤ -log (4 + 2*(r:ℝ)) := by sorry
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
    (∀ᶠ t in along I, p t) ↔ ∀ᶠ n in atTop, ∀ x ∈ I n, p (n,x) := by sorry
def Limit (I : Domains) (c : ℝ) (h : Field) :=
  Tendsto (fun t : ℕ × ℝ => h t.1 t.2) (along I) (𝓝 c)
def Euler (I : Domains) (h k : Field) :=
  ∀ᶠ t in along I, HasDerivAt (h t.1) (k t.1 t.2 / t.2) t.2
def Jet (I : Domains) : ℕ → ℝ → Field → Prop
  | 0, c, h => Limit I c h
  | m+1, c, h => Limit I c h ∧ ∃ k, Euler I h k ∧ Jet I m 0 k
variable {I : Domains} {m : ℕ} {c d : ℝ} {h g : Field}
theorem jet_limit (u : Jet I m c h) : Limit I c h := by sorry
theorem jet_trim (u : Jet I (m+1) c h) : Jet I m c h := by sorry
theorem jet_const (I : Domains) (m : ℕ) (c : ℝ) :
    Jet I m c (fun _ _ => c) := by sorry
theorem jet_add (u : Jet I m c h) (v : Jet I m d g) :
    Jet I m (c+d) (fun n x => h n x + g n x) := by sorry
theorem jet_mul (u : Jet I m c h) (v : Jet I m d g) :
    Jet I m (c*d) (fun n x => h n x * g n x) := by sorry
theorem jet_div (u : Jet I m c h) (v : Jet I m d g) (hd : d ≠ 0) :
    Jet I m (c/d) (fun n x => h n x / g n x) := by sorry
def Good (I : Domains) (r : ℕ) (H : Frame) :=
  ∀ j ≤ r, Jet I r 1 (H j)
noncomputable def mix (r : ℕ) (H : Frame) (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range (r+1), c j * x^j * H j n x
noncomputable def next (a : ℕ → ℝ) (j : ℕ) := ((j+1 : ℕ) : ℝ) * a (j+1)
noncomputable def normalized (r : ℕ) (H : Frame) (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  (∑ j ∈ Finset.range (r+1), c (j+1) * x^(j+1) * (H (j+1) n x / H 0 n x)) + c 0
theorem normalized_zero {r n : ℕ} {H : Frame} {a : ℕ → ℝ} {x : ℝ}
    (hne : H 0 n x ≠ 0) (hz : mix (r+1) H a n x = 0) :
    normalized r H a n x = 0 := by sorry
theorem term_derivative {x : ℝ} (hx : 0 < x) (j : ℕ) (c k : ℝ) (f : ℝ → ℝ)
    (hf : HasDerivAt f (k/x) x) :
    HasDerivAt (fun y => c * y^(j+1) * f y)
      (((j+1 : ℕ) : ℝ) * c * x^j * (f x + k / ((j+1 : ℕ) : ℝ))) x := by sorry
theorem descent {r : ℕ} {H : Frame} (hp : ∀ n, ∀ x ∈ I n, 0 < x)
    (u : Good I (r+1) H) :
    ∃ G : Frame, Good I r G ∧
      ∀ᶠ n in atTop, ∀ x ∈ I n, H 0 n x ≠ 0 ∧ ∀ a : ℕ → ℝ,
        HasDerivAt (normalized r H a n) (mix r G (next a) n x) x := by sorry
def Roots (J : Set ℝ) (f : ℝ → ℝ) (p : ℕ) (x : ℕ → ℝ) : Prop :=
  (∀ i < p, x i ∈ J ∧ f (x i) = 0) ∧ ∀ i, i+1 < p → x i < x (i+1)
def Between (p : ℕ) (x y : ℕ → ℝ) := ∀ i < p, y i ∈ Ioo (x i) (x (i+1))
theorem rolle_step {p : ℕ} {J : Set ℝ} {f F g : ℝ → ℝ} {x : ℕ → ℝ}
    (hc : J.OrdConnected) (hx : Roots J f (p+1) x)
    (hz : ∀ t ∈ J, f t = 0 → F t = 0)
    (hd : ∀ t ∈ J, HasDerivAt F (g t) t) :
    ∃ y, Roots J g p y ∧ Between p x y := by sorry
theorem mix_step {r p n : ℕ} {H G : Frame} {x : ℕ → ℝ} {a : ℕ → ℝ}
    (hc : (I n).OrdConnected) (hx : Roots (I n) (mix (r+1) H a n) (p+1) x)
    (hd : ∀ t ∈ I n, H 0 n t ≠ 0 ∧ ∀ b : ℕ → ℝ,
      HasDerivAt (normalized r H b n) (mix r G (next b) n t) t) :
    ∃ y, Roots (I n) (mix r G (next a) n) p y ∧ Between p x y := by sorry
theorem zero_bound {r : ℕ} {H : Frame} (hc : ∀ n, (I n).OrdConnected)
    (hp : ∀ n, ∀ x ∈ I n, 0 < x) (u : Good I r H) :
    ∀ᶠ n in atTop, ∀ a x, Roots (I n) (mix r H a n) (r+2) x → ∀ i ≤ r, a i = 0 := by sorry
def Cluster (I : Domains) (F : Field) (p : ℕ) (z : ℝ) :=
  ∃ x : ℕ → ℕ → ℝ, (∀ᶠ n in atTop, Roots (I n) (F n) p (x n)) ∧
    ∀ i < p, Tendsto (fun n => x n i) atTop (𝓝 z)
noncomputable def poly (r : ℕ) (c : ℕ → ℝ) (x : ℝ) :=
  ∑ j ∈ Finset.range (r+1), c j * x^j
theorem poly_deriv (r : ℕ) (a : ℕ → ℝ) :
    deriv (poly (r+1) a) = poly r (next a) := by sorry
theorem sample_limit {z : ℝ} {F : Field} (h : Limit I z F) {x : ℕ → ℝ}
    (hx : ∀ᶠ n in atTop, x n ∈ I n) : Tendsto (fun n => F n (x n)) atTop (𝓝 z) := by sorry
theorem cluster_root {r p : ℕ} {H : Frame} {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ} {z : ℝ}
    (u : Good I r H) (ha : ∀ i ≤ r, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (cl : Cluster I (fun n => mix r H (a n) n) (p+1) z) : poly r b z = 0 := by sorry
theorem cluster_step {r p : ℕ} {H : Frame} {a : ℕ → ℕ → ℝ} {z : ℝ}
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ x ∈ I n, 0 < x)
    (u : Good I (r+1) H) (cl : Cluster I (fun n => mix (r+1) H (a n) n) (p+1) z) :
    ∃ G, Good I r G ∧ Cluster I (fun n => mix r G (next (a n)) n) p z := by sorry
theorem iterated_zero (j : ℕ) :
    (deriv^[j]) (fun _ : ℝ => (0 : ℝ)) = (fun _ : ℝ => (0 : ℝ)) := by sorry
theorem cluster_multiplicity {r p : ℕ} {H : Frame} {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ} {z : ℝ}
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ x ∈ I n, 0 < x)
    (u : Good I r H) (ha : ∀ i ≤ r, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (cl : Cluster I (fun n => mix r H (a n) n) p z) :
    ∀ j < p, ((deriv^[j]) (poly r b)) z = 0 := by sorry
noncomputable def eulerD (f : Field) : Field := fun n x => x * deriv (f n) x
def Small (I : Domains) (r : ℕ) (f : Field) :=
  (∀ j ≤ r, Limit I 0 ((eulerD^[j]) f)) ∧
  (∀ j < r, ∀ᶠ t in along I, DifferentiableAt ℝ (((eulerD^[j]) f) t.1) t.2)
theorem jet_of_small (hp : ∀ n, ∀ x ∈ I n, 0 < x) (u : Small I m h) :
    Jet I m 0 h := by sorry
theorem good_errors {r : ℕ} {ε : Frame} (hp : ∀ n, ∀ x ∈ I n, 0 < x)
    (small : ∀ i ≤ r, Small I r (ε i)) :
    Good I r (fun i n x => 1 + ε i n x) := by sorry
theorem perturbed_monomials {r : ℕ} {ε : Frame}
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ x ∈ I n, 0 < x)
    (small : ∀ i ≤ r, Small I r (ε i)) :
    (∀ᶠ n in atTop, ∀ (a x : ℕ → ℝ), Roots (I n)
      (fun y => ∑ i ∈ Finset.range (r+1), a i * y^i * (1 + ε i n y)) (r+2) x →
        ∀ i ≤ r, a i = 0) ∧
    (∀ (p : ℕ) (z : ℝ) (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ),
      (∀ i ≤ r, Tendsto (fun n => a n i) atTop (𝓝 (b i))) →
      Cluster I (fun n y => ∑ i ∈ Finset.range (r+1), a n i * y^i * (1 + ε i n y)) p z →
      ∀ j < p, ((deriv^[j]) (poly r b)) z = 0) := by sorry
end Coupon.RolleZeros
namespace Coupon.Scores
open Finset Real Filter LogSwitch
variable {σ : Type} [Fintype σ] [Nonempty σ]
theorem round_coeff (p : Polynomial ℝ) (r : ℕ) (hr : p.natDegree ≤ r) (x : ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (D : ℝ) :
    |(∑ i ∈ range (r+1), (⌊D * p.coeff i⌋ : ℝ) * x^i) - D * p.eval x| ≤ (r:ℝ)+1 := by sorry
omit [Nonempty σ] in
theorem integer_scores (f : σ → ℝ → ℝ)
    (hf : ∀ s, ContinuousOn (f s) (Set.Icc 0 1)) :
    ∃ (a : σ → ℕ → ℤ) (r : ℕ), ∀ s l : σ, ∀ x ∈ Set.Icc (0:ℝ) 1,
      f l x + 1 ≤ f s x → 1 ≤ poly a s (r+1) x - poly a l (r+1) x := by sorry
theorem continuous_ranking (f : σ → ℝ → ℝ)
    (hf : ∀ s, ContinuousOn (f s) (Set.Icc 0 1))
    (h : ℕ) (hh : 2 ≤ h) (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) (hv : v < 1) :
    ∃ (G : σ → List ℕ) (m L : ℕ) (δ : ℝ), 0 < δ ∧
    (∀ s, Legal h (G s) ∧ (∀ j ∈ G s, 4 ≤ j) ∧ (G s).sum = m ∧ (G s).length = L) ∧
    ∀ t : ℝ, 0 < t → ∀ s l : σ,
      X (exp t-1) ∈ Set.Icc u v → f l (X (exp t-1)) + 1 ≤ f s (X (exp t-1)) →
      δ ≤ log (coverProduct (exp t-1) (G s) / coverProduct (exp t-1) (G l)) := by sorry
variable {ι : Type} [Fintype ι]
theorem interpolate (a b : ι → ℝ)
    (sep : ∀ i j, i ≠ j → Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j)))
    (z : ι → ℝ) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ i, ∀ x ∈ Set.Icc (a i) (b i), f x = z i := by sorry
theorem interval_scores (a b : ι → ℝ)
    (sep : ∀ i j, i ≠ j → Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j)))
    (z : ι → σ → ℤ) (h : ℕ) (hh : 2 ≤ h) (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) (hv : v < 1)
    (box : ∀ i, Set.Icc (a i) (b i) ⊆ Set.Icc u v) :
    ∃ (G : σ → List ℕ) (m L : ℕ) (δ : ℝ), 0 < δ ∧
    (∀ s, Legal h (G s) ∧ (∀ j ∈ G s, 4 ≤ j) ∧ (G s).sum = m ∧ (G s).length = L) ∧
    ∀ i, ∀ t : ℝ, 0 < t → X (exp t-1) ∈ Set.Icc (a i) (b i) →
    ∀ s l, z i l < z i s →
      δ ≤ log (coverProduct (exp t-1) (G s) / coverProduct (exp t-1) (G l)) := by sorry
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
    Function.Periodic (kernel P d t) (2 * π) := by sorry
theorem kernel_integral (P : ℂ → ℂ) (hP : Differentiable ℂ P) (d : ℕ) {t : ℝ}
    (ht : 0 < t) :
    (∫ θ : ℝ in -π..π, kernel P d t θ) =
      (2 * (π : ℂ) * I / d.factorial) * iteratedDeriv d P 0 := by sorry
theorem kernel_phase (B P : ℂ → ℂ) (d : ℕ) {t : ℝ} (ht : 0 < t)
    (hb : B t ≠ 0) (θ : ℝ) :
    P ((t : ℂ) * Complex.exp ((θ : ℂ) * I)) / B t *
        Complex.exp (-(d : ℂ) * ((θ : ℂ) * I)) =
      ((t : ℂ)^d / (I * B t)) * kernel P d t θ := by sorry
theorem extract (B P : ℂ → ℂ) (hP : Differentiable ℂ P) (n d : ℕ)
    {α t : ℝ} (hd : (n : ℝ) * α = d) (ht : 0 < t) (hb : B t ≠ 0) :
    IB B P n α t = (t : ℂ)^d * coeff P d / B t := by sorry
theorem ratio (B P : ℂ → ℂ) (hB : Differentiable ℂ B) (hP : Differentiable ℂ P)
    (n d : ℕ) {α t : ℝ} (hd : (n : ℝ) * α = d) (ht : 0 < t)
    (hb : B t ≠ 0) (hc : coeff B d ≠ 0) :
    IB B P n α t / IB B B n α t = coeff P d / coeff B d := by sorry
def psi (B : ℂ → ℂ) (z : ℝ) : ℝ := Real.log (B (Real.exp z)).re
def LB (B : ℂ → ℂ) (n : ℕ) (α z : ℝ) : ℝ :=
  psi B z - (n : ℝ) * α * z + Real.log (IB B B n α (Real.exp z)).re
theorem self_integral (B : ℂ → ℂ) (hB : Differentiable ℂ B) (n d : ℕ)
    {α t b c : ℝ} (hd : (n : ℝ) * α = d) (ht : 0 < t)
    (hb : 0 < b) (hc : 0 < c) (eb : B t = b) (ec : coeff B d = c) :
    IB B B n α t = ((t^d * c / b : ℝ) : ℂ) ∧ 0 < (IB B B n α t).re := by sorry
theorem log_identity (B : ℂ → ℂ) (hB : Differentiable ℂ B) (n d : ℕ)
    {α z b c : ℝ} (hd : (n : ℝ) * α = d) (hb : 0 < b) (hc : 0 < c)
    (eb : B (Real.exp z) = b) (ec : coeff B d = c) :
    LB B n α z = Real.log c := by sorry
theorem interpolation (B P : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hP : Differentiable ℂ P) (n d : ℕ) (hn : 0 < n)
    {z b c : ℝ} (hb : 0 < b) (hc : 0 < c) (eb : B (Real.exp z) = b)
    (ec : coeff B d = c) :
    let α : ℝ := (d : ℝ) / n
    let t := Real.exp z
    LB B n α z = Real.log c ∧ IB B P n α t / IB B B n α t = coeff P d / coeff B d := by sorry
theorem coeff_of_self_integral (B : ℂ → ℂ) (hB : Differentiable ℂ B) (n d : ℕ)
    {α t b a : ℝ} (hd : (n : ℝ) * α = d) (ht : 0 < t)
    (hb : 0 < b) (ha : 0 < a) (eb : B t = b) (ea : IB B B n α t = a) :
    coeff B d = ((a*b/t^d : ℝ) : ℂ) ∧ 0 < a*b/t^d := by sorry
theorem interpolation_from_integral (B P : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hP : Differentiable ℂ P) (n d : ℕ) (hn : 0 < n)
    {z b a : ℝ} (hb : 0 < b) (ha : 0 < a) (eb : B (Real.exp z) = b)
    (ea : IB B B n ((d : ℝ)/n) (Real.exp z) = a) :
    let α : ℝ := (d : ℝ) / n
    let t := Real.exp z
    0 < (coeff B d).re ∧ (coeff B d).im = 0 ∧
      LB B n α z = Real.log (coeff B d).re ∧
      IB B P n α t / IB B B n α t = coeff P d / coeff B d := by sorry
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
theorem pos_base (hy : 0 ≤ y) : 0 < mom P 0 y := by sorry
theorem mom_nonneg (j : ℕ) (hy : 0 ≤ y) : 0 ≤ mom P j y := by sorry
theorem mom_deriv (j : ℕ) (hy : 0 < y) :
    HasDerivAt (mom P j) (mom P (j+1) y / y) y := by sorry
theorem variance (hy : 0 < y) :
    0 ≤ mom P 2 y * mom P 0 y - (mom P 1 y)^2 := by sorry
theorem degree_deriv (hy : 0 < y) :
    ∃ D, HasDerivAt (degreeMean P) D y ∧ 0 ≤ D := by sorry
theorem degree_bounds (hy : 0 ≤ y) :
    (P.m:ℝ) ≤ degreeMean P y ∧ degreeMean P y ≤ (P.m:ℝ) + P.r := by sorry
theorem pos_y (ht : 0 < t) : 0 < exp t - 1 := by sorry
theorem packet_bounds (ht : 0 < t) : t ≤ packet t ∧ packet t ≤ exp t := by sorry
theorem packet_deriv (ht : 0 < t) :
    ∃ D, HasDerivAt packet D t ∧ 0 < D := by sorry
theorem mean_deriv (ht : 0 < t) : ∃ D, HasDerivAt (mean P) D t ∧ 0 < D := by sorry
theorem mean_strict : StrictMonoOn (mean P) (Ioi (0:ℝ)) := by sorry
theorem mean_bounds (ht : 0 < t) :
    (P.m:ℝ) * packet t ≤ mean P t ∧ mean P t ≤ ((P.m:ℝ)+P.r) * packet t := by sorry
theorem mean_ge (ht : 0 < t) : t ≤ mean P t := by sorry
theorem degree_zero : degreeMean P 0 = (P.m:ℝ) := by sorry
theorem degree_cont : ContinuousAt (degreeMean P) 0 := by sorry
theorem mean_small {u : ℝ} (hu : (P.m:ℝ) < u) :
    ∃ t, 0 < t ∧ mean P t < u := by sorry
theorem mean_unique {u : ℝ} (hu : (P.m:ℝ) < u) : ∃! t, 0 < t ∧ mean P t = u := by sorry
theorem Q_deriv (hy : 0 < y) :
    HasDerivAt (Q P) (Q P y * degreeMean P y / y) y := by sorry
theorem psi_deriv (z : ℝ) : HasDerivAt (psi P) (mean P (exp z)) z := by sorry
theorem psi_second_pos (z : ℝ) : 0 < deriv (deriv (psi P)) z := by sorry
theorem saddle_unique {u : ℝ} (hu : (P.m:ℝ) < u) : ∃! z, deriv (psi P) z = u := by sorry
end Coupon.SaddleReal
namespace Coupon.LimitPolynomial
open Polynomial Filter Topology Real
noncomputable section
def P (r : ℕ) (b : ℕ → ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range (r+1), C (b i) * X^i
def locations {r : ℕ} (z : Fin r → ℝ) : Multiset ℝ := Finset.univ.val.map z
theorem locations_card {r : ℕ} (z : Fin r → ℝ) : (locations z).card = r := by sorry
theorem coeff_P (r : ℕ) (b : ℕ → ℝ) (i : ℕ) :
    (P r b).coeff i = if i ≤ r then b i else 0 := by sorry
theorem degree_le (r : ℕ) (b : ℕ → ℝ) : (P r b).natDegree ≤ r := by sorry
theorem eval_P (r : ℕ) (b : ℕ → ℝ) :
    (fun x => (P r b).eval x) = RolleZeros.poly r b := by sorry
theorem iter_deriv (p : ℝ[X]) (j : ℕ) :
    ((deriv^[j]) (fun x => p.eval x)) =
      fun x => ((derivative^[j]) p).eval x := by sorry
variable {r : ℕ} {b : ℕ → ℝ} {z : Fin r → ℝ}
def Vanishes (b : ℕ → ℝ) (z : Fin r → ℝ) : Prop :=
  ∀ w : ℝ, ∀ j < (locations z).count w, ((deriv^[j]) (RolleZeros.poly r b)) w = 0
theorem P_ne (nonzero : ∃ i ≤ r, b i ≠ 0) : P r b ≠ 0 := by sorry
theorem roots_le (nonzero : ∃ i ≤ r, b i ≠ 0) (zeros : Vanishes b z) :
    locations z ≤ (P r b).roots := by sorry
theorem full_degree (nonzero : ∃ i ≤ r, b i ≠ 0) (zeros : Vanishes b z) :
    (P r b).natDegree = r ∧ (P r b).roots = locations z := by sorry
theorem factorization (nonzero : ∃ i ≤ r, b i ≠ 0) (zeros : Vanishes b z) :
    b r ≠ 0 ∧ ∀ w : ℝ, RolleZeros.poly r b w = b r * ∏ i, (w - z i) := by sorry
theorem root_product (nonzero : ∃ i ≤ r, b i ≠ 0) (zeros : Vanishes b z) :
    b r ≠ 0 ∧ |b r| * (∏ i, |z i|) = |b 0| := by sorry
theorem no_zero_limit (nonzero : ∃ i ≤ r, b i ≠ 0) (zeros : Vanishes b z)
    (bound : (4+2*(r:ℝ))*|b r| ≤ |b 0|) :
    b 0 ≠ 0 ∧ ∀ i, z i ≠ 0 := by sorry
theorem roots_eq (x : Fin r → ℝ) (nonzero : ∃ i ≤ r, b i ≠ 0)
    (zeros : Vanishes b (fun i => exp (-x i))) :
    b r ≠ 0 ∧ |b r| * (∏ i, exp (-x i)) = |b 0| := by sorry
open RolleZeros
def Clusters (I : Domains) (f : RolleZeros.Field) (z : Fin r → ℝ) :=
  ∀ w : ℝ, 0 < (locations z).count w → Cluster I f ((locations z).count w) w
theorem cluster_vanishes {I : Domains} {ε : Frame} {a : ℕ → ℕ → ℝ}
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ y ∈ I n, 0 < y)
    (small : ∀ i ≤ r, Small I r (ε i))
    (ha : ∀ i ≤ r, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (clusters : Clusters I (fun n => mix r (fun i n y => 1 + ε i n y) (a n) n) z) :
    Vanishes b z := by sorry
theorem cluster_region {I : Domains} {ε : Frame} {a : ℕ → ℕ → ℝ} (x : Fin r → ℝ)
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ y ∈ I n, 0 < y)
    (small : ∀ i ≤ r, Small I r (ε i))
    (ha : ∀ i ≤ r, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (clusters : Clusters I (fun n => mix r (fun i n y => 1 + ε i n y) (a n) n)
      (fun i => exp (-x i)))
    (nonzero : ∃ i ≤ r, b i ≠ 0) (bound : (4+2*(r:ℝ))*|b r| ≤ |b 0|) :
    ∑ i, x i ≤ -log (4+2*(r:ℝ)) := by sorry
theorem roots_strict {J : Set ℝ} {f : ℝ → ℝ} {u : ℕ → ℝ} (h : Roots J f r u) :
    StrictMono (fun i : Fin r => u i.val) := by sorry
theorem extract_clusters {I : Domains} {f : RolleZeros.Field} {u : ℕ → ℕ → ℝ}
    (roots : ∀ᶠ n in atTop, Roots (I n) (f n) r (u n))
    (lim : ∀ i : Fin r, Tendsto (fun n => u n i.val) atTop (𝓝 (z i))) :
    Clusters I f z := by sorry
theorem ordered_region {I : Domains} {ε : Frame} {a u : ℕ → ℕ → ℝ} (x : Fin r → ℝ)
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ y ∈ I n, 0 < y)
    (small : ∀ i ≤ r, Small I r (ε i))
    (ha : ∀ i ≤ r, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (roots : ∀ᶠ n in atTop, Roots (I n)
      (mix r (fun i n y => 1 + ε i n y) (a n) n) r (u n))
    (lim : ∀ i : Fin r, Tendsto (fun n => u n i.val) atTop (𝓝 (exp (-x i))))
    (nonzero : ∃ i ≤ r, b i ≠ 0) (bound : (4+2*(r:ℝ))*|b r| ≤ |b 0|) :
    ∑ i, x i ≤ -log (4+2*(r:ℝ)) := by sorry
theorem normalized_nonzero {a : ℕ → ℕ → ℝ} {M : ℕ → ℝ}
    (pos : ∀ n, 0 < M n)
    (attain : ∀ n, ∃ i ≤ r, |a n i| = M n)
    (lim : ∀ i ≤ r, Tendsto (fun n => a n i / M n) atTop (𝓝 (b i))) :
    ∃ i ≤ r, b i ≠ 0 := by sorry
theorem eventual_bounds {a : ℕ → ℕ → ℝ} {M k : ℕ → ℝ}
    (lead : b r ≠ 0)
    (pos : ∀ n, 1 ≤ M n)
    (short : ∀ n, 4 ≤ k n)
    (upper : ∀ n, (k n + 2*r)*|a n r| ≤ 1)
    (lim : Tendsto (fun n => a n r / M n) atTop (𝓝 (b r))) :
    ∀ᶠ n in atTop, M n ≤ 2 / |b r| ∧ k n ≤ 2 / |b r| := by sorry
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
      ∀ᶠ n in atTop, M n ≤ 2 / |b r| ∧ k n ≤ 2 / |b r| := by sorry
theorem scale_roots {J : Set ℝ} {H : Frame} {a u : ℕ → ℝ} {n : ℕ}
    (s : ℝ) (h : Roots J (mix r H a n) r u) :
    Roots J (mix r H (fun i => a i / s) n) r u := by sorry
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
    ∑ i, x i ≤ -log (4+2*(r:ℝ)) := by sorry
end
end Coupon.LimitPolynomial
