module
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Thickening
@[expose] public section
namespace Coupon.RolleZeros
open Filter Set
open scoped Topology
abbrev Domains := ℕ → Set ℝ
abbrev Field := ℕ → ℝ → ℝ
abbrev Frame := ℕ → Field
def along (I : Domains) : Filter (ℕ × ℝ) :=
  (atTop : Filter ℕ).bind fun n => (𝓟 (I n)).map (Prod.mk n)
def Limit (I : Domains) (c : ℝ) (h : Field) :=
  Tendsto (fun t : ℕ × ℝ => h t.1 t.2) (along I) (𝓝 c)
def Euler (I : Domains) (h k : Field) :=
  ∀ᶠ t in along I, HasDerivAt (h t.1) (k t.1 t.2 / t.2) t.2
def Jet (I : Domains) : ℕ → ℝ → Field → Prop
  | 0, c, h => Limit I c h
  | m+1, c, h => Limit I c h ∧ ∃ k, Euler I h k ∧ Jet I m 0 k
variable {I : Domains} {m : ℕ} {c d : ℝ} {h g : Field}
def Good (I : Domains) (r : ℕ) (H : Frame) :=
  ∀ j ≤ r, Jet I r 1 (H j)
noncomputable def mix (r : ℕ) (H : Frame) (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range (r+1), c j * x^j * H j n x
noncomputable def next (a : ℕ → ℝ) (j : ℕ) := ((j+1 : ℕ) : ℝ) * a (j+1)
noncomputable def normalized (r : ℕ) (H : Frame) (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  (∑ j ∈ Finset.range (r+1), c (j+1) * x^(j+1) * (H (j+1) n x / H 0 n x)) + c 0
def Roots (J : Set ℝ) (f : ℝ → ℝ) (p : ℕ) (x : ℕ → ℝ) : Prop :=
  (∀ i < p, x i ∈ J ∧ f (x i) = 0) ∧ ∀ i, i+1 < p → x i < x (i+1)
def Between (p : ℕ) (x y : ℕ → ℝ) := ∀ i < p, y i ∈ Ioo (x i) (x (i+1))
def Cluster (I : Domains) (F : Field) (p : ℕ) (z : ℝ) :=
  ∃ x : ℕ → ℕ → ℝ, (∀ᶠ n in atTop, Roots (I n) (F n) p (x n)) ∧
    ∀ i < p, Tendsto (fun n => x n i) atTop (𝓝 z)
noncomputable def poly (r : ℕ) (c : ℕ → ℝ) (x : ℝ) :=
  ∑ j ∈ Finset.range (r+1), c j * x^j
noncomputable def eulerD (f : Field) : Field := fun n x => x * deriv (f n) x
def Small (I : Domains) (r : ℕ) (f : Field) :=
  (∀ j ≤ r, Limit I 0 ((eulerD^[j]) f)) ∧
  (∀ j < r, ∀ᶠ t in along I, DifferentiableAt ℝ (((eulerD^[j]) f) t.1) t.2)
end Coupon.RolleZeros
namespace Coupon.DiskZeros
open Metric Set
variable {s M : ℝ} {c : ℂ} {f : ℂ → ℂ}
end Coupon.DiskZeros
namespace Coupon.SharpRolle
open Filter Set RolleZeros
open scoped Topology
noncomputable section
variable {I : Domains}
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
theorem ends (h : Crossing s a b) : s a ≠ 0 ∧ s b ≠ 0 := by sorry
theorem ordered (h : Crossing s a b) (k : Crossing s c d) (lt : b < d) :
    b ≤ c := by sorry
theorem unique (h : Crossing s a b) (k : Crossing s c b) : a = c := by sorry
theorem detect (ab : a < b) (opp : s a * s b < 0) :
    ∃ c d, a ≤ c ∧ Crossing s c d ∧ d ≤ b := by sorry
def Models (s : ℕ → ℝ) (J : Set ℝ) (f : ℝ → ℝ) (w : ℕ → ℝ) (L U : ℕ) :=
  J.OrdConnected ∧ ContinuousOn f J ∧ StrictAntiOn w (Icc L U) ∧
    ∀ i ∈ Icc L U, w i ∈ J ∧ ∃ t : ℝ, 0 < t ∧ f (w i) = t * s i
theorem root (m : Models s J f w L U) (l : L ≤ a) (u : b ≤ U) (h : Crossing s a b) :
    ∃ y ∈ J, f y = 0 ∧ w b < y ∧ y < w a := by sorry
theorem list_roots (m : Models s J f w L U) (p : ℕ) (x : ℕ → ℕ)
    (mem : ∀ i < p, InWindow s L U (x i)) (lt : ∀ i, i+1 < p → x (i+1) < x i) :
    ∃ y, Roots J f p y ∧ ∀ i < p, ∃ a, L ≤ a ∧ Crossing s a (x i) ∧
      w (x i) < y i ∧ y i < w a := by sorry
def AtMost (J : Set ℝ) (f : ℝ → ℝ) (r : ℕ) := ∀ y, ¬ Roots J f (r+1) y
theorem near (m : Models s J f w L U) (bound : AtMost J f r) (u : b ≤ U)
    (low : L + (r+1) ≤ b) (h : Crossing s a b) : b ≤ a + (r+1) := by sorry
theorem in_band (m : Models s J f w L U) (bound : AtMost J f r)
    (tail : ∀ i, U ≤ i → 0 < s i) (low : L + (r+1) ≤ b) (h : Crossing s a b) :
    L ≤ a ∧ b ≤ U ∧ b ≤ a + (r+1) := by sorry
theorem from_end (m : Models s J f w L U) (bound : AtMost J f r)
    (tail : ∀ i, U ≤ i → 0 < s i) (p : ℕ) (x : ℕ → ℕ)
    (mem : ∀ i < p, L + (r+1) ≤ x i ∧ Reversal s (x i))
    (lt : ∀ i, i+1 < p → x (i+1) < x i) :
    ∃ y, Roots J f p y ∧ ∀ i < p, ∃ a, Crossing s a (x i) ∧
      x i ≤ a + (r+1) ∧ w (x i) < y i ∧ y i < w a := by sorry
theorem upper (m : Models s J f w L U) (bound : AtMost J f r)
    (tail : ∀ i, U ≤ i → 0 < s i) (x : ℕ → ℕ)
    (mem : ∀ i < r+1, L + (r+1) ≤ x i ∧ Reversal s (x i))
    (lt : ∀ i, i+1 < r+1 → x (i+1) < x i) : False := by sorry
theorem cardinal (m : Models s J f w L U) (bound : AtMost J f r)
    (tail : ∀ i, U ≤ i → 0 < s i) (S : Finset ℕ)
    (sub : ∀ b ∈ S, L + (r+1) ≤ b ∧ Reversal s b) : S.card ≤ r := by sorry
theorem at_most_tail (m : Models s J f w L U) (bound : AtMost J f r)
    (tail : ∀ i, U ≤ i → 0 < s i) (B : ℕ) (low : L + (r+1) ≤ B) :
    ∃ S : Finset ℕ, S.card ≤ r ∧ ∀ b, b ∈ S ↔ B ≤ b ∧ Reversal s b := by sorry
theorem at_most_window (m : Models s J f w L U) (bound : AtMost J f r) :
    ((Finset.Icc L U).filter (InWindow s L U)).card ≤ r := by sorry
end
end Coupon.DrawGrid
namespace Coupon.CompactDraw
open Set DrawGrid
open scoped Classical
noncomputable section
def reversals (s : ℕ → ℝ) (n : ℕ) (a b : ℝ) :=
  {d : ℕ | ∃ c, Crossing s c d ∧ (c:ℝ)/n ∈ Icc a b ∧ (d:ℝ)/n ∈ Icc a b}
variable {s : ℕ → ℝ} {n : ℕ} {a b : ℝ} {f : ℂ → ℂ}
theorem discrete (hn : 0 < n) (hb : 0 ≤ b) (d : ℕ) :
    d ∈ reversals s n a b ↔ InWindow s ⌈a*n⌉₊ ⌊b*n⌋₊ d := by sorry
theorem finite (hn : 0 < n) (hb : 0 ≤ b) : (reversals s n a b).Finite := by sorry
def Interpolates (s : ℕ → ℝ) (n : ℕ) (a b : ℝ) (f : ℂ → ℂ) :=
  (∀ x ∈ Icc a b, (f (x:ℂ)).im = 0) ∧
    ∀ d : ℕ, (d:ℝ)/n ∈ Icc a b → ∃ t : ℝ, 0 < t ∧ (f ((d:ℂ)/n)).re = t*s d
theorem interval_root (hn : 0 < n) (m : Interpolates s n a b f)
    (cont : ContinuousOn (fun t : ℝ => (f (t:ℂ)).re) (Icc a b))
    {c d : ℕ} (h : Crossing s c d) (l : (c:ℝ)/n ∈ Icc a b) (u : (d:ℝ)/n ∈ Icc a b) :
    ∃ t ∈ Ioo ((c:ℝ)/n) ((d:ℝ)/n), f (t:ℂ) = 0 := by sorry
theorem inject (hn : 0 < n) (m : Interpolates s n a b f)
    (cont : ContinuousOn (fun t : ℝ => (f (t:ℂ)).re) (Icc a b))
    (fin : {x : ℝ | x ∈ Icc a b ∧ f (x:ℂ) = 0}.Finite) :
    (reversals s n a b).ncard ≤ {x : ℝ | x ∈ Icc a b ∧ f (x:ℂ) = 0}.ncard := by sorry
theorem logarithmic (a b C : ℝ) (hC : 0 ≤ C) (U : Set ℂ)
    (ho : IsOpen U) (hu : ∀ t ∈ Icc a b, (t : ℂ) ∈ U) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 2 ≤ n → ∀ (s : ℕ → ℝ) (f : ℂ → ℂ),
      Interpolates s n a b f → DifferentiableOn ℂ f U → (∀ z ∈ U, ‖f z‖ ≤ (n:ℝ)^C) →
      (∃ y ∈ Icc a b, (n:ℝ)^(-C) ≤ ‖f (y : ℂ)‖) →
      ((reversals s n a b).ncard : ℝ) ≤ B * Real.log n := by sorry
end
end Coupon.CompactDraw
namespace Coupon.WindowGrid
open Set DrawGrid RolleZeros Filter Real
open scoped Topology Classical
noncomputable section
def center (r n d : ℕ) := 2*(d:ℝ)/n - log n / r
def start (r n : ℕ) (a : ℝ) := ⌈(a + log n / r)*n/2⌉₊
theorem cutoff {n : ℕ} (hn : 0 < n) (r d : ℕ) (a : ℝ) :
    start r n a ≤ d ↔ a ≤ center r n d := by sorry
theorem enlarged {n r d : ℕ} (hn : 2*(r+1) ≤ n) {a : ℝ} (large : 1 ≤ a + log n / r)
    (h : a ≤ center r n d) :
    start r n (a-1) + (r+1) ≤ d := by sorry
theorem spacing {s : ℕ → ℝ} {n r a b : ℕ} (hn : 0 < n) (h : Crossing s a b) (d : b ≤ a+(r+1)) :
    0 < center r n b - center r n a ∧
      center r n b - center r n a ≤ 2*((r:ℝ)+1)/n := by sorry
def model (r : ℕ) (ε : Frame) (n : ℕ) (A : ℕ → ℝ) (w : ℝ) :=
  ∑ i ∈ Finset.range (r+1), A i * w^i * (1 + ε i n w)
theorem analytic {I : Domains} {r : ℕ} {ε : Frame} (hr : 0 < r)
    (hc : ∀ n, (I n).OrdConnected) (hp : ∀ n, ∀ x ∈ I n, 0 < x)
    (small : ∀ i ≤ r, Small I r (ε i)) :
    ∀ᶠ n in atTop, ∀ A : ℕ → ℝ, A 0 ≠ 0 →
      ContinuousOn (model r ε n A) (I n) ∧ AtMost (I n) (model r ε n A) r := by sorry
theorem threshold {r : ℕ} (hr : 0 < r) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ start r n (a-1) + (r+1) ≤ start r n a := by sorry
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
          center r n (x i)-center r n k ≤ 2*((r:ℝ)+1)/n ∧ w (x i) < y i ∧ y i < w k) := by sorry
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
    Last s x := by sorry
theorem intervals {s : ℕ → ℝ} {r B : ℕ} (l u : Fin r → ℕ)
    (low : ∀ i, B ≤ l i) (pos : ∀ i, l i < u i)
    (dis : ∀ i j, i < j → u i ≤ l j) (neg : ∀ i, s (l i)*s (u i) < 0)
    (bound : ∃ S : Finset ℕ, S.card ≤ r ∧ ∀ b, b ∈ S ↔ B ≤ b ∧ Reversal s b) :
    ∃ x : Fin r → ℕ, Last s x ∧ ∀ i, l i < x i ∧ x i ≤ u i := by sorry
theorem later {s : ℕ → ℝ} {b U : ℕ} (tail : ∀ d, U ≤ d → 0 < s d)
    (h : Reversal s b) (last : ∀ d, b < d → ¬ Reversal s d) : 0 < s b := by sorry
theorem negated {s : ℕ → ℝ} (b : ℕ) : Reversal (fun d => -s d) b ↔ Reversal s b := by sorry
end
end Coupon.LastDraw
