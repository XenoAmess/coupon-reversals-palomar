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
end
end Coupon.ScaleLimits
namespace Coupon.BoundaryLimit
open Real Filter RolleZeros GridLimits WindowGrid ScaleLimits DrawGrid
open scoped Topology Classical
noncomputable section
variable {r : ℕ} {I : Domains} {ε : Frame} {A u : ℕ → ℕ → ℝ}
  {N : ℕ → ℕ} {k : ℕ → ℝ} {B : ℝ}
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
def total (p : ℕ → ℝ) (n r : ℕ) :=
  ∑ i : Fin (r+1), (entries p n r i.val).natAbs * (4+2*i.val)
end
end Coupon.RoundCounts
namespace Coupon.FactorProduct
open Polynomial Finset Filter Real
open scoped Topology Classical
noncomputable section
variable {r : ℕ}
def factor (x : ℝ) : ℝ[X] := 1-C (exp x)*X
def product (x : Fin r → ℝ) := ∏ i, factor (x i)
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
    value x t = (1-exp (x i-t))*other x i t := by sorry
theorem nonzero (x : Fin r → ℝ) (hx : StrictMono x) (i : Fin r) :
    other x i (x i) ≠ 0 := by sorry
theorem persist (x : Fin r → ℝ) (hx : StrictMono x) (i : Fin r) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), value x (x i-δ) * value x (x i+δ) < 0 := by sorry
theorem simultaneous (x : Fin r → ℝ) (hx : StrictMono x) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ (∀ i, value x (x i-δ) * value x (x i+δ) < 0) ∧
      ∀ i j, i < j → x i+δ < x j-δ := by sorry
end
end Coupon.StrictSigns
namespace Coupon.Endpoint
open Filter Real WindowGrid ScaleLimits DrawGrid
open scoped Topology Classical
noncomputable section
variable {r : ℕ}
theorem rounded (hr : 0 < r) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, x ≤ center r n (start r n x) ∧
      center r n (start r n x) < x + 2/(n:ℝ) := by sorry
theorem centered (hr : 0 < r) (x : ℝ) :
    Tendsto (fun n => center r n (start r n x)) atTop (𝓝 x) := by sorry
theorem below (hr : 0 < r) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, (start r n x:ℝ)/n ≤ log n := by sorry
theorem parameter (hr : 0 < r) (x : ℝ) :
    Tendsto (fun n => coord r n 4 (start r n x)) atTop (𝓝 (exp (-x))) := by sorry
theorem increasing (hr : 0 < r) {x y : ℝ} (h : x < y) :
    ∀ᶠ n in atTop, start r n x < start r n y := by sorry
theorem approach (hr : 0 < r) (x : Fin r → ℝ) (t : ℝ) (ε : RolleZeros.Frame)
    (z : ∀ i ≤ r, Tendsto (fun n => ε i n (coord r n 4 (start r n t))) atTop (𝓝 0)) :
    Tendsto (fun n => model r ε n (RoundCounts.normalized (FactorProduct.product x).coeff n r)
      (coord r n 4 (start r n t))) atTop (𝓝 (StrictSigns.value x t)) := by sorry
theorem transfer (hr : 0 < r) (x : Fin r → ℝ) (a b : ℝ)
    (neg : StrictSigns.value x a * StrictSigns.value x b < 0)
    (ε : RolleZeros.Frame)
    (za : ∀ i ≤ r, Tendsto (fun n => ε i n (coord r n 4 (start r n a))) atTop (𝓝 0))
    (zb : ∀ i ≤ r, Tendsto (fun n => ε i n (coord r n 4 (start r n b))) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ → ℝ,
      (∀ t ∈ ({a,b} : Set ℝ), ∃ v : ℝ, 0 < v ∧
        model r ε n (RoundCounts.normalized (FactorProduct.product x).coeff n r)
          (coord r n 4 (start r n t)) = v*s (start r n t)) →
      s (start r n a) * s (start r n b) < 0 := by sorry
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
      ∀ i, |center r n (d i) - x i| < η := by sorry
theorem endpoint_signs (hr : 0 < r) (x : Fin r → ℝ) (s : ℕ → ℕ → ℝ)
    (ε : RolleZeros.Frame)
    (err : ∀ t : ℝ, ∀ i ≤ r, Tendsto (fun n => ε i n (coord r n 4 (start r n t))) atTop (𝓝 0))
    (rel : ∀ t : ℝ, ∀ᶠ n in atTop, Even n → ∃ v : ℝ, 0 < v ∧
      model r ε n (RoundCounts.normalized (FactorProduct.product x).coeff n r)
        (coord r n 4 (start r n t)) = v*s n (start r n t)) :
    ∀ a b : ℝ, value x a * value x b < 0 →
      ∀ᶠ n in atTop, Even n → s n (start r n a)*s n (start r n b) < 0 := by sorry
end
end Coupon.Attainment
namespace Coupon.TwoRoots
open Filter Real FactorProduct RoundCounts
open scoped Topology Classical
noncomputable section
def x (i : Fin 2) := if i = 0 then -log 8 else -log 2
def p := (product x).coeff
def size (m : ℕ) := (8*m)^2
theorem order : StrictMono x := by sorry
theorem budget : (∑ i, x i) < -log (4+2*(↑(2:ℕ):ℝ)) := by sorry
theorem factors (w : ℝ) :
    RolleZeros.poly 2 p w = (1-w/8)*(1-w/2) := by sorry
theorem coefficients : p 0 = 1 ∧ p 1 = -5/8 ∧ p 2 = 1/16 := by sorry
theorem growth : Tendsto size atTop atTop := by sorry
theorem integers (m : ℕ) (hm : 0 < m) :
    entries p (size m) 2 0 = 1 ∧ entries p (size m) 2 1 = -5*(m:ℤ) ∧
      entries p (size m) 2 2 = 4*(m:ℤ)^2 := by sorry
theorem specification :
    ∀ᶠ m in atTop, ∃ g h, Late.valid (size m) g ∧ Late.valid (size m) h ∧
      Late.delta g h 4 = 1 ∧ Late.delta g h 6 = -5*(m:ℤ) ∧ Late.delta g h 8 = 4*(m:ℤ)^2 := by sorry
theorem square_form (m : ℕ) :
    Real.sqrt (size m) = 8*(m:ℝ) ∧
    ((-5*(m:ℤ):ℤ):ℝ) = -5*Real.sqrt (size m)/8 ∧
    ((4*(m:ℤ)^2:ℤ):ℝ) = (size m:ℝ)/16 := by sorry
theorem scale_limit {d : ℕ → ℕ} {x : ℝ}
    (h : Tendsto (fun m => WindowGrid.center 2 (size m) (d m)) atTop (𝓝 x)) :
    Tendsto (fun m => (d m:ℝ)/((size m:ℝ)*log (size m)/4)) atTop (𝓝 1) := by sorry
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
    ∃ g h : ℕ → List ℕ, ∀ᶠ n in atTop, Even n → fits r n x (g n) (h n) := by sorry
def coordinates (P : Law) (r n : ℕ) (g h : List ℕ) (y : Fin r → ℝ) :=
  ∃ d : Fin r → ℕ, Last (diff P g h) d ∧ ∀ i, y i = center r n (d i)
theorem given (hr : 0 < r) (c : count P r) (b : basis P r)
    (x : Fin r → ℝ) (hx : StrictMono x) (g h : ℕ → List ℕ)
    (m : ∀ᶠ n in atTop, Even n → fits r n x (g n) (h n)) :
    Diagonal.Approaches (fun n => coordinates P r n (g n) (h n)) x := by sorry
theorem strict (hr : 0 < r) (c : count P r) (b : basis P r)
    (x : Fin r → ℝ) (hx : StrictMono x) (budget : ∑ i, x i < -log (4+2*(r:ℝ))) :
    Diagonal.Approaches (attainable P r) x := by sorry
theorem boundary (hr : 0 < r) (c : count P r) (b : basis P r)
    (x : Fin r → ℝ) (hx : Monotone x) (budget : ∑ i, x i ≤ -log (4+2*(r:ℝ))) :
    ∃ y : ℕ → Fin r → ℝ, (∀ᶠ n in atTop, Even n → attainable P r n (y n)) ∧
      ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (x i)) := by sorry
end
end Coupon.Families
namespace Coupon.PairLimit
open Real Filter Families TwoRoots WindowGrid LastDraw
open scoped Topology Classical
noncomputable section
theorem even_size (m : ℕ) : Even (size m) := by sorry
theorem pair (P : Law) (c : count P 2) (b : basis P 2) :
    ∃ (g h : ℕ → List ℕ) (d : ℕ → Fin 2 → ℕ),
      (∀ᶠ m in atTop, Late.valid (size m) (g m) ∧ Late.valid (size m) (h m) ∧
        Late.delta (g m) (h m) 4 = 1 ∧ Late.delta (g m) (h m) 6 = -5*(m:ℤ) ∧
        Late.delta (g m) (h m) 8 = 4*(m:ℤ)^2 ∧ Last (diff P (g m) (h m)) (d m)) ∧
      (∀ i, Tendsto (fun m => center 2 (size m) (d m i)) atTop (𝓝 (x i))) ∧
      ∀ i, Tendsto (fun m => (d m i:ℝ)/((size m:ℝ)*log (size m)/4)) atTop (𝓝 1) := by sorry
end
end Coupon.PairLimit
