module
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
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
namespace Coupon.RootOrder
open Real Filter Topology
def inside {r : ℕ} (x : Fin r → ℝ) (δ : ℝ) (i : Fin r) :=
  x i - δ * ((r:ℝ) - i.val)
end Coupon.RootOrder
namespace Coupon.LimitPolynomial
open Polynomial Filter Topology Real
noncomputable section
def P (r : ℕ) (b : ℕ → ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range (r+1), C (b i) * X^i
def locations {r : ℕ} (z : Fin r → ℝ) : Multiset ℝ := Finset.univ.val.map z
variable {r : ℕ} {b : ℕ → ℝ} {z : Fin r → ℝ}
def Vanishes (b : ℕ → ℝ) (z : Fin r → ℝ) : Prop :=
  ∀ w : ℝ, ∀ j < (locations z).count w, ((deriv^[j]) (RolleZeros.poly r b)) w = 0
open RolleZeros
def Clusters (I : Domains) (f : RolleZeros.Field) (z : Fin r → ℝ) :=
  ∀ w : ℝ, 0 < (locations z).count w → Cluster I f ((locations z).count w) w
end
end Coupon.LimitPolynomial
namespace Coupon.Late
def delta (g h : List Nat) (j : Nat) : Int := (g.count j : Int) - h.count j
def blocks (k : Nat) (side : Bool) : List Int → List Nat
  | [] => []
  | c :: cs => List.replicate (if side then c.toNat else (-c).toNat) k ++
      blocks (k+2) side cs
def valid (n : Nat) (xs : List Nat) :=
  xs.sum = n ∧ ∀ j ∈ xs, 4 ≤ j ∧ j%2 = 0
def fill (n : Nat) (xs : List Nat) := (n-xs.sum) :: xs
end Coupon.Late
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
def Models (s : ℕ → ℝ) (J : Set ℝ) (f : ℝ → ℝ) (w : ℕ → ℝ) (L U : ℕ) :=
  J.OrdConnected ∧ ContinuousOn f J ∧ StrictAntiOn w (Icc L U) ∧
    ∀ i ∈ Icc L U, w i ∈ J ∧ ∃ t : ℝ, 0 < t ∧ f (w i) = t * s i
def AtMost (J : Set ℝ) (f : ℝ → ℝ) (r : ℕ) := ∀ y, ¬ Roots J f (r+1) y
end
end Coupon.DrawGrid
namespace Coupon.WindowGrid
open Set DrawGrid RolleZeros Filter Real
open scoped Topology Classical
noncomputable section
def center (r n d : ℕ) := 2*(d:ℝ)/n - log n / r
def start (r n : ℕ) (a : ℝ) := ⌈(a + log n / r)*n/2⌉₊
def model (r : ℕ) (ε : Frame) (n : ℕ) (A : ℕ → ℝ) (w : ℝ) :=
  ∑ i ∈ Finset.range (r+1), A i * w^i * (1 + ε i n w)
end
end Coupon.WindowGrid
namespace Coupon.LastDraw
open DrawGrid WindowGrid Finset
open scoped Classical
noncomputable section
def Last (s : ℕ → ℝ) {r : ℕ} (x : Fin r → ℕ) : Prop :=
  StrictMono x ∧ (∀ i, Reversal s (x i)) ∧
    ∀ d, Reversal s d → (∀ i, d < x i) ∨ ∃ i, d = x i
end
end Coupon.LastDraw
namespace Coupon.GridLimits
open Set Finset Real Filter RolleZeros WindowGrid
open scoped Topology Classical
noncomputable section
variable {r : ℕ} {I : Domains} {φ : ℕ → ℕ}
theorem reindex (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun t : ℕ × ℝ => (φ t.1,t.2)) (along (I ∘ φ)) (along I) := by sorry
theorem euler (h : RolleZeros.Field) (φ : ℕ → ℕ) (j : ℕ) :
    (eulerD^[j]) (h ∘ φ) = ((eulerD^[j]) h) ∘ φ := by sorry
theorem restrict {h : RolleZeros.Field} (small : Small I r h) (hφ : Tendsto φ atTop atTop) :
    Small (I ∘ φ) r (h ∘ φ) := by sorry
theorem maximum (a : ℕ → ℝ) (r : ℕ) :
    ∃ M, (∃ i ≤ r, |a i| = M) ∧ ∀ i ≤ r, |a i| ≤ M := by sorry
theorem select (a u : ℕ → ℕ → ℝ) (M : ℕ → ℝ) (B : ℝ)
    (pos : ∀ n, 1 ≤ M n) (high : ∀ n, ∀ i ≤ r, |a n i| ≤ M n)
    (bound : ∀ᶠ n in atTop, ∀ i < r, u n i ∈ Icc 0 B) :
    ∃ (φ : ℕ → ℕ) (b : ℕ → ℝ) (z : Fin r → ℝ), StrictMono φ ∧
      (∀ i ≤ r, Tendsto (fun n => a (φ n) i / M (φ n)) atTop (𝓝 (b i))) ∧
      (∀ i : Fin r, Tendsto (fun n => u (φ n) i.val) atTop (𝓝 (z i))) := by sorry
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
      ∀ᶠ n in atTop, k (φ n) ≤ C ∧ ∀ i ≤ r, |a (φ n) i| ≤ C := by sorry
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
    coord r n k d = (n:ℝ)^((1:ℝ)/r)*exp (-2*tau n k*((d:ℝ)/n)) := by sorry
theorem ratio (hn : 0 < n) (hk : 0 ≤ k) (h : 2*k ≤ n) :
    1 ≤ tau n k ∧ tau n k ≤ 2 := by sorry
theorem anti (hn : 0 < n) (hk : 0 ≤ k) (h : 2*k ≤ n) (r : ℕ) :
    StrictAnti (coord r n k) := by sorry
theorem upper (hn : 0 < n) (hk : 0 ≤ k) (h : 2*k ≤ n)
    {x : ℝ} (low : x ≤ center r n b) : coord r n k b ≤ exp (-x) := by sorry
theorem scale (hn : 0 < n) (hk : 0 ≤ k) (h : 2*k ≤ n) (r : ℕ) {C : ℝ}
    (cap : k ≤ C) (u : (b:ℝ)/n ≤ log n) :
    -center r n b - 4*C*(log n/n) ≤ log (coord r n k b) ∧
      log (coord r n k b) ≤ -center r n b := by sorry
theorem between (hn : 0 < n) (hk : 0 ≤ k) (h : 2*k ≤ n) {C y : ℝ}
    (cap : k ≤ C) (u : (b:ℝ)/n ≤ log n)
    (ab : a < b) (dist : b ≤ a + (r+1))
    (v : coord r n k b < y) (w : y < coord r n k a) :
    -log y - 4*C*(log n/n) ≤ center r n b ∧
      center r n b ≤ -log y + 2*((r:ℝ)+1)/n := by sorry
theorem locate {N D : ℕ → ℕ} {K Y : ℕ → ℝ} {C z : ℝ} (r : ℕ)
    (growth : Tendsto N atTop atTop) (pos : 0 < z) (lim : Tendsto Y atTop (𝓝 z))
    (data : ∀ᶠ m in atTop, 0 ≤ K m ∧ 2*K m ≤ N m ∧ K m ≤ C ∧
      (D m:ℝ)/N m ≤ log (N m) ∧ ∃ a < D m, D m ≤ a+(r+1) ∧
        coord r (N m) (K m) (D m) < Y m ∧ Y m < coord r (N m) (K m) a) :
    Tendsto (fun m => center r (N m) (D m)) atTop (𝓝 (-log z)) := by sorry
theorem region {z : Fin r → ℝ} (pos : ∀ i, 0 < z i)
    (prod : 4 + 2*(r:ℝ) ≤ ∏ i, z i) :
    ∑ i, -log (z i) ≤ -log (4+2*(r:ℝ)) := by sorry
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
      ∀ᶠ n in atTop, k (φ n) ≤ C ∧ ∀ i ≤ r, |A (φ n) i| ≤ C := by sorry
theorem of_limit {D : ℕ → Fin r → ℕ} {x : Fin r → ℝ}
    (cv : ∀ i, Tendsto (fun n => center r (N n) (D n i)) atTop (𝓝 (x i)))
    (sub : ∃ (φ : ℕ → ℕ) (y : Fin r → ℝ) (C : ℝ), StrictMono φ ∧ Monotone y ∧
      (∑ i, y i) ≤ -log (4+2*(r:ℝ)) ∧
      (∀ i, Tendsto (fun n => center r (N (φ n)) (D (φ n) i)) atTop (𝓝 (y i))) ∧
      ∀ᶠ n in atTop, k (φ n) ≤ C ∧ ∀ i ≤ r, |A (φ n) i| ≤ C) :
    Monotone x ∧ (∑ i, x i) ≤ -log (4+2*(r:ℝ)) := by sorry
theorem first {x : Fin r → ℝ} (hr : 0 < r) (m : Monotone x)
    (s : (∑ i, x i) ≤ -log (4+2*(r:ℝ))) :
    x ⟨0,hr⟩ ≤ -log (4+2*(r:ℝ))/r := by sorry
theorem equality (hr : 0 < r) :
    let x : Fin r → ℝ := fun _ => -log (4+2*(r:ℝ))/r
    Monotone x ∧ ∑ i, x i = -log (4+2*(r:ℝ)) := by sorry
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
      Approaches R y) : Approaches R x := by sorry
theorem choose_level (u : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ᶠ n in atTop, u (f n) ≤ n := by sorry
theorem whole {R : ℕ → (Fin r → ℝ) → Prop} {x : Fin r → ℝ} (h : Approaches R x) :
    ∃ y : ℕ → Fin r → ℝ, (∀ᶠ n in atTop, Even n → R n (y n)) ∧
      ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (x i)) := by sorry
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
theorem pos (n r i : ℕ) : 0 < scale n r i := by sorry
theorem rpow (n r i : ℕ) (hn : 0 < n) :
    scale n r i = (n:ℝ)^((i:ℝ)/r) := by sorry
theorem zero (n r : ℕ) (hp : p 0 = 1) :
    entries p n r 0 = 1 ∧ normalized p n r 0 = 1 := by sorry
theorem top (n : ℕ) (hn : 0 < n) (hr : 0 < r) : scale n r r = n := by sorry
theorem error (p : ℕ → ℝ) (n r i : ℕ) :
    |normalized p n r i - p i| ≤ (1/2)/scale n r i := by sorry
theorem grows (hr : 0 < r) (hi : 0 < i) :
    Tendsto (fun n => scale n r i) atTop atTop := by sorry
theorem converges (hr : 0 < r) (hp : p 0 = 1) (i : ℕ) :
    Tendsto (fun n => normalized p n r i) atTop (𝓝 (p i)) := by sorry
theorem negligible (hi : i < r) :
    Tendsto (fun n : ℕ => scale n r i / n) atTop (𝓝 0) := by sorry
theorem fraction (hr : 0 < r) (hp : p 0 = 1) (i : ℕ) (hi : i ≤ r) :
    Tendsto (fun n : ℕ => |(entries p n r i : ℝ)| / n)
      atTop (𝓝 (if i = r then |p r| else 0)) := by sorry
theorem volume {m : ℕ} (c : Fin m → ℤ) (k : ℕ) (side : Bool) :
    (Late.blocks k side (List.ofFn c)).sum ≤
      ∑ i : Fin m, (c i).natAbs * (k+2*i.val) := by sorry
def total (p : ℕ → ℝ) (n r : ℕ) :=
  ∑ i : Fin (r+1), (entries p n r i.val).natAbs * (4+2*i.val)
theorem cost (hr : 0 < r) (hp : p 0 = 1) :
    Tendsto (fun n : ℕ => (total p n r:ℝ) / n) atTop (𝓝 ((4+2*(r:ℝ))*|p r|)) := by sorry
theorem room (hr : 0 < r) (hp : p 0 = 1)
    (budget : (4+2*(r:ℝ))*|p r| < 1) :
    ∀ᶠ n : ℕ in atTop, total p n r + (4+2*(r+1)) ≤ n := by sorry
theorem realize (hr : 0 < r) (hp : p 0 = 1)
    (budget : (4+2*(r:ℝ))*|p r| < 1) :
    ∀ᶠ n : ℕ in atTop, Even n → ∃ g h, Late.valid n g ∧ Late.valid n h ∧
      ∀ i ≤ r, Late.delta g h (4+2*i) = entries p n r i := by sorry
end
end Coupon.RoundCounts
namespace Coupon.FactorProduct
open Polynomial Finset Filter Real
open scoped Topology Classical
noncomputable section
variable {r : ℕ}
def factor (x : ℝ) : ℝ[X] := 1-C (exp x)*X
def product (x : Fin r → ℝ) := ∏ i, factor (x i)
theorem degree (x : ℝ) : (factor x).natDegree = 1 := by sorry
theorem full (x : Fin r → ℝ) : (product x).natDegree = r := by sorry
theorem leading (x : Fin r → ℝ) :
    |(product x).coeff r| = ∏ i, exp (x i) := by sorry
theorem identity (x : Fin r → ℝ) (w : ℝ) :
    RolleZeros.poly r (product x).coeff w = ∏ i, (1-exp (x i)*w) := by sorry
theorem constant (x : Fin r → ℝ) : (product x).coeff 0 = 1 := by sorry
theorem graphs (hr : 0 < r) (x : Fin r → ℝ) (budget : ∑ i, x i < -log (4+2*(r:ℝ))) :
    ∀ᶠ n : ℕ in atTop, Even n → ∃ g h, Late.valid n g ∧ Late.valid n h ∧
      Late.delta g h 4 = 1 ∧
      (∀ j < 4, g.count j = h.count j) ∧
      ∀ i ≤ r, Late.delta g h (4+2*i) = RoundCounts.entries (product x).coeff n r i := by sorry
end
end Coupon.FactorProduct
