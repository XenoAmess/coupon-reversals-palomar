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
namespace Coupon.DiskZeros
open Metric Set
variable {s M : ℝ} {c : ℂ} {f : ℂ → ℂ}
theorem max_closed {K : Set ℂ} (hc : IsClosed K) (hb : Bornology.IsBounded K)
    (hd : DifferentiableOn ℂ f K) (h : ∀ z ∈ frontier K, ‖f z‖ ≤ M) :
    ∀ z ∈ K, ‖f z‖ ≤ M := by
  intro z hz
  exact Complex.norm_le_of_forall_mem_frontier_norm_le hb
    (DifferentiableOn.diffContOnCl (by rwa [hc.closure_eq])) h (subset_closure hz)
theorem remove_one (hs : 0 < s) {a : ℂ} (ha : dist a c ≤ s) (hz : f a = 0)
    (hd : DifferentiableOn ℂ f (closedBall c (5*s)))
    (hb : ∀ z ∈ closedBall c (5*s), ‖f z‖ ≤ M) :
    DifferentiableOn ℂ (dslope f a) (closedBall c (5*s)) ∧
    ∀ z ∈ closedBall c (5*s), ‖dslope f a z‖ ≤ M / (4*s) := by
  have hmem : a ∈ ball c (5*s) := mem_ball.mpr (by linarith)
  have hD := (Complex.differentiableOn_dslope (closedBall_mem_nhds_of_mem hmem)).mpr hd
  refine ⟨hD, max_closed isClosed_closedBall isBounded_closedBall hD ?_⟩
  intro z h
  have hdist := mem_sphere.mp (frontier_closedBall_subset_sphere h)
  have hz' := hb z (mem_closedBall.mpr hdist.le)
  rw [← sub_smul_dslope_of_zero hz z, norm_smul, ← dist_eq_norm_sub] at hz'
  rw [le_div_iff₀ (by positivity : 0 < 4*s), mul_comm]
  exact (mul_le_mul_of_nonneg_right (by linarith [dist_triangle z a c] : 4*s ≤ dist z a)
    (norm_nonneg _)).trans hz'
theorem disk_decay (hs : 0 < s) (Z : Finset ℂ)
    (hd : DifferentiableOn ℂ f (closedBall c (5*s)))
    (hb : ∀ z ∈ closedBall c (5*s), ‖f z‖ ≤ M)
    (hz : ∀ z ∈ Z, dist z c ≤ s ∧ f z = 0) :
    ∀ z ∈ closedBall c s, ‖f z‖ ≤ M / 2^Z.card := by
  classical
  induction Z using Finset.induction_on generalizing f M with
  | empty =>
    intro z h
    simpa using hb z (mem_closedBall.mpr (by linarith [mem_closedBall.mp h]))
  | @insert a Z ha ih =>
    obtain ⟨hda, hza⟩ := hz a (Finset.mem_insert_self _ _)
    obtain ⟨hD, hM⟩ := remove_one hs hda hza hd hb
    have hr (w : ℂ) (hw : w ∈ Z) : dist w c ≤ s ∧ dslope f a w = 0 := by
      obtain ⟨hdw, hzw⟩ := hz w (Finset.mem_insert_of_mem hw)
      have hne : w ≠ a := fun h => ha (h ▸ hw)
      exact ⟨hdw, by rw [dslope_of_ne _ hne, slope_def_module, hzw, hza, sub_zero, smul_zero]⟩
    intro z h
    have hdist : dist z a ≤ 2*s := by
      linarith [mem_closedBall.mp h, dist_triangle z c a, dist_comm c a]
    rw [← sub_smul_dslope_of_zero hza z, norm_smul, ← dist_eq_norm_sub,
      Finset.card_insert_of_notMem ha]
    calc
      _ ≤ 2*s * (M / (4*s) / 2^Z.card) :=
        mul_le_mul hdist (ih hD hM hr z h) (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ]; field_simp; ring
theorem double_disk (hs : 0 < s) (hm : 0 ≤ M) (q : ℕ)
    (hd : DifferentiableOn ℂ f (closedBall c (5*s)))
    (hb : ∀ z ∈ closedBall c (5*s), ‖f z‖ ≤ M)
    (hi : ∀ z ∈ closedBall c s, ‖f z‖ ≤ M / 2^(2*q)) :
    ∀ z ∈ closedBall c (2*s), ‖f z‖ ≤ M / 2^q := by
  let K := closedBall c (4*s) ∩ (ball c s)ᶜ
  let g := fun z : ℂ => f z / (z-c)^q
  have inner (z : ℂ) (hz : z ∈ K) : s ≤ dist z c :=
    not_lt.mp (fun h => hz.2 (mem_ball.mpr h))
  have sub : K ⊆ closedBall c (5*s) := fun z hz =>
    mem_closedBall.mpr (by linarith [mem_closedBall.mp hz.1])
  have d : DifferentiableOn ℂ g K := by
    apply (hd.mono sub).div ((differentiableOn_id.sub_const c).pow q)
    intro z hz
    have hne : z ≠ c := dist_pos.mp (lt_of_lt_of_le hs (inner z hz))
    exact pow_ne_zero _ (sub_ne_zero.mpr hne)
  have bound : ∀ z ∈ K, ‖g z‖ ≤ M / (4*s)^q := by
    apply max_closed (isClosed_closedBall.inter isOpen_ball.isClosed_compl)
      (isBounded_closedBall.subset inter_subset_left) d
    intro z hz
    simp only [g, norm_div, norm_pow, ← dist_eq_norm_sub]
    rcases frontier_inter_subset _ _ hz with ho | hi'
    · have eq := mem_sphere.mp (frontier_closedBall_subset_sphere ho.1)
      rw [eq]
      exact div_le_div_of_nonneg_right (hb z (mem_closedBall.mpr (by linarith))) (by positivity)
    · have hfr := hi'.2
      rw [frontier_compl] at hfr
      have eq := mem_sphere.mp (frontier_ball_subset_sphere hfr)
      rw [eq, show (4*s)^q = 2^(2*q)*s^q by rw [mul_pow, pow_mul]; norm_num, ← div_div]
      exact div_le_div_of_nonneg_right (hi z (mem_closedBall.mpr eq.le)) (by positivity)
  intro z hz
  by_cases h : dist z c < s
  · exact (hi z (mem_closedBall.mpr h.le)).trans (div_le_div_of_nonneg_left hm
      (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))
  · have h2 := mem_closedBall.mp hz
    have hk : z ∈ K := ⟨mem_closedBall.mpr (by linarith), fun p => h (mem_ball.mp p)⟩
    have hh := bound z hk
    simp only [g, norm_div, norm_pow, ← dist_eq_norm_sub] at hh
    have hpos := hs.trans_le (inner z hk)
    calc
      _ ≤ M / (4*s)^q * dist z c ^ q := (div_le_iff₀ (by positivity)).mp hh
      _ ≤ M / (4*s)^q * (2*s)^q := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ dist_nonneg h2 _) (by positivity)
      _ = _ := by
        rw [show (4*s)^q = 2^q*(2*s)^q by rw [← mul_pow]; ring, ← div_div,
          div_mul_cancel₀ _ (by positivity)]
theorem dist_real (x y : ℝ) : dist (x : ℂ) (y : ℂ) = |x-y| := by
  rw [dist_eq_norm_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
theorem step_center {a b x y : ℝ} {k : ℕ} (hs : 0 < s)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (h : |x-y| ≤ (↑(k+1 : ℕ) : ℝ)*s) :
    ∃ t ∈ Icc a b, |t-x| ≤ s ∧ |t-y| ≤ (k : ℝ)*s := by
  rw [Nat.cast_add, Nat.cast_one, add_mul] at h
  have hk : 0 ≤ (k : ℝ)*s := by positivity
  obtain ⟨ha, hb⟩ := hx
  obtain ⟨hc, hd⟩ := hy
  rw [abs_le] at h
  by_cases h1 : |x-y| ≤ s
  · exact ⟨y, ⟨hc, hd⟩, by rwa [abs_sub_comm], by simpa using hk⟩
  · by_cases hxy : x ≤ y
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at h1
      refine ⟨x+s, ?_, ?_, ?_⟩ <;> simp only [mem_Icc, abs_le] <;> constructor <;> linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (not_le.mp hxy).le)] at h1
      refine ⟨x-s, ?_, ?_, ?_⟩ <;> simp only [mem_Icc, abs_le] <;> constructor <;> linarith
theorem chain {a b x y : ℝ} (k q : ℕ) (hs : 0 < s) (hm : 0 ≤ M)
    (hd : ∀ t ∈ Icc a b, DifferentiableOn ℂ f (closedBall (t : ℂ) (5*s)))
    (hb : ∀ t ∈ Icc a b, ∀ z ∈ closedBall (t : ℂ) (5*s), ‖f z‖ ≤ M)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (h : |x-y| ≤ (k : ℝ)*s)
    (hi : ∀ z ∈ closedBall (x : ℂ) s, ‖f z‖ ≤ M / 2^(2^k*q)) :
    ‖f (y : ℂ)‖ ≤ M / 2^q := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, one_mul] at hi
    apply hi
    rw [mem_closedBall, dist_real, abs_sub_comm]
    simpa using h.trans (by simpa using hs.le : (↑(0 : ℕ) : ℝ)*s ≤ s)
  | succ k ih =>
    obtain ⟨t, ht, ht1, ht2⟩ := step_center hs hx hy h
    rw [pow_succ', mul_assoc] at hi
    apply ih ht ht2
    intro z hz
    apply double_disk hs hm _ (hd x hx) (hb x hx) hi
    rw [mem_closedBall]
    have htri := dist_triangle z (t : ℂ) (x : ℂ)
    rw [dist_real] at htri
    linarith [mem_closedBall.mp hz]
theorem disk_count {a b x y C N : ℝ} (k : ℕ) (hs : 0 < s) (hn : 2 ≤ N)
    (hd : ∀ t ∈ Icc a b, DifferentiableOn ℂ f (closedBall (t : ℂ) (5*s)))
    (hb : ∀ t ∈ Icc a b, ∀ z ∈ closedBall (t : ℂ) (5*s), ‖f z‖ ≤ N^C)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (h : |x-y| ≤ (k : ℝ)*s)
    (hl : N^(-C) ≤ ‖f (y : ℂ)‖) (Z : Finset ℂ)
    (hz : ∀ z ∈ Z, dist z (x : ℂ) ≤ s ∧ f z = 0) :
    (Z.card : ℝ) ≤ (2:ℝ)^k * (2*C + 1) / Real.log 2 * Real.log N := by
  have hn' : 0 < N := by linarith
  let q := Z.card / 2^k
  have hq : 2^k*q ≤ Z.card := Nat.mul_div_le _ _
  have small := disk_decay hs Z (hd x hx) (hb x hx) hz
  have bound : N^(-C) ≤ N^C / (2:ℝ)^q := by
    apply hl.trans
    refine chain k q hs (by positivity) hd hb hx hy h ?_
    exact fun z hh => (small z hh).trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_right₀ (by norm_num) hq))
  have hlog := Real.log_le_log (by positivity) bound
  rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hn',
    Real.log_rpow hn', Real.log_pow] at hlog
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn2 := Real.log_le_log (by norm_num) hn
  have hnq : (q:ℝ)+1 ≤ (2*C + 1) / Real.log 2 * Real.log N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h2]
    linarith
  have hc : Z.card < 2^k * (q+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^k)).mp (Nat.lt_succ_self q)
  have hc' : (Z.card : ℝ) < (2 : ℝ)^k * ((q:ℝ)+1) := by exact_mod_cast hc
  exact hc'.le.trans ((mul_le_mul_of_nonneg_left hnq (by positivity : 0 ≤ (2:ℝ)^k)).trans_eq
    (by ring))
theorem cover_count {a b B : ℝ} (k : ℕ) (hs : 0 < s) (hB : 0 ≤ B)
    (hlen : b-a ≤ (k:ℝ)*s) (Z : Finset ℝ) (hz : ∀ z ∈ Z, z ∈ Icc a b)
    (localBound : ∀ x ∈ Icc a b, ∀ T : Finset ℝ, T ⊆ Z →
      (∀ z ∈ T, |z-x| ≤ s) → (T.card : ℝ) ≤ B) :
    (Z.card : ℝ) ≤ ((k:ℝ)+1) * B := by
  induction k generalizing a Z with
  | zero =>
    by_cases hab : a ≤ b
    · have ha := localBound a ⟨le_rfl, hab⟩ Z (Finset.Subset.refl Z) (by
        intro z h
        obtain ⟨h1,h2⟩ := hz z h
        simp only [Nat.cast_zero, zero_mul] at hlen
        rw [abs_le]
        constructor <;> linarith)
      simpa using ha
    · have e : Z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z h =>
        hab ((hz z h).1.trans (hz z h).2)
      simpa [e] using hB
  | succ k ih =>
    by_cases hab : a ≤ b
    · let L := Z.filter (fun z => z ≤ a+s)
      let R := Z.filter (fun z => ¬z ≤ a+s)
      have hl : (L.card : ℝ) ≤ B := by
        apply localBound a ⟨le_rfl, hab⟩ L (Finset.filter_subset _ _)
        intro z h
        obtain ⟨hz', hle⟩ := Finset.mem_filter.mp h
        rw [abs_le]
        constructor <;> linarith [(hz z hz').1]
      have hr : (R.card : ℝ) ≤ ((k:ℝ)+1) * B := by
        apply ih (a := a+s) _ R
        · intro z h
          obtain ⟨hz', hle⟩ := Finset.mem_filter.mp h
          exact ⟨(not_le.mp hle).le, (hz z hz').2⟩
        · exact fun x hx T ht =>
            localBound x ⟨by linarith [hx.1], hx.2⟩ T (ht.trans (Finset.filter_subset _ _))
        · rw [Nat.cast_succ] at hlen
          linarith
      have hcard : L.card + R.card = Z.card := Finset.card_filter_add_card_filter_not _
      rw [← hcard, Nat.cast_add, Nat.cast_succ]
      linarith
    · have e : Z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z h =>
        hab ((hz z h).1.trans (hz z h).2)
      rw [e, Finset.card_empty, Nat.cast_zero]
      positivity
theorem interval_count {a b y C N : ℝ} (k : ℕ) (hs : 0 < s) (hn : 2 ≤ N)
    (hC : 0 ≤ C) (hlen : b-a ≤ (k:ℝ)*s)
    (hd : ∀ t ∈ Icc a b, DifferentiableOn ℂ f (closedBall (t : ℂ) (5*s)))
    (hb : ∀ t ∈ Icc a b, ∀ z ∈ closedBall (t : ℂ) (5*s), ‖f z‖ ≤ N^C)
    (hy : y ∈ Icc a b) (hl : N^(-C) ≤ ‖f (y : ℂ)‖)
    (Z : Finset ℝ) (hz : ∀ z ∈ Z, z ∈ Icc a b ∧ f (z : ℂ) = 0) :
    (Z.card : ℝ) ≤ ((k:ℝ)+1) * ((2:ℝ)^k * (2*C+1) / Real.log 2) * Real.log N := by
  have hn' : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [mul_assoc]
  apply cover_count k hs (by positivity) hlen Z (fun z h => (hz z h).1)
  intro x hx T ht hr
  have hdist : |x-y| ≤ (k : ℝ)*s := by
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have bound := disk_count k hs hn hd hb hx hy hdist hl (T.image Complex.ofReal)
  rw [Finset.card_image_of_injective _ Complex.ofReal_injective] at bound
  apply bound
  intro z hm
  obtain ⟨t, ht', rfl⟩ := Finset.mem_image.mp hm
  rw [dist_real]
  exact ⟨hr t ht', (hz t (ht ht')).2⟩
theorem logarithmic_zero_bound (a b C : ℝ) (hC : 0 ≤ C) (U : Set ℂ)
    (ho : IsOpen U) (hu : ∀ t ∈ Icc a b, (t : ℂ) ∈ U) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℝ, 2 ≤ N → ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f U → (∀ z ∈ U, ‖f z‖ ≤ N^C) →
      (∃ y ∈ Icc a b, N^(-C) ≤ ‖f (y : ℂ)‖) →
      {x : ℝ | x ∈ Icc a b ∧ f (x : ℂ) = 0}.Finite ∧
      ({x : ℝ | x ∈ Icc a b ∧ f (x : ℂ) = 0}.ncard : ℝ) ≤ B * Real.log N := by
  have hc : IsCompact (Complex.ofReal '' Icc a b) :=
    isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨δ, hδ, ht⟩ := hc.exists_cthickening_subset_open ho
    (by rintro _ ⟨x, hx, rfl⟩; exact hu _ hx)
  let s := δ / 5
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨k, hk⟩ := exists_nat_ge ((b-a)/s)
  have hlen : b-a ≤ (k:ℝ)*s := (div_le_iff₀ hs).mp hk
  have sub (t : ℝ) (h : t ∈ Icc a b) : closedBall (t : ℂ) (5*s) ⊆ U := by
    rw [show 5*s = δ by unfold s; ring]
    exact (closedBall_subset_cthickening (mem_image_of_mem Complex.ofReal h) δ).trans ht
  let B := ((k:ℝ)+1) * ((2:ℝ)^k * (2*C+1) / Real.log 2)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨B, by unfold B; positivity, ?_⟩
  rintro N hn f hd hb ⟨y, hy, hl⟩
  let S := {x : ℝ | x ∈ Icc a b ∧ f (x : ℂ) = 0}
  have bound (T : Finset ℝ) (hT : (T : Set ℝ) ⊆ S) : (T.card : ℝ) ≤ B * Real.log N :=
    interval_count k hs hn hC hlen (fun t h => hd.mono (sub t h))
      (fun t h z hz => hb z (sub t h hz)) hy hl T (fun _ hz => hT hz)
  have hfin : S.Finite := by
    by_contra hi
    obtain ⟨m, hm⟩ := exists_nat_gt (B * Real.log N)
    obtain ⟨T, hT, eq⟩ := Set.Infinite.exists_subset_card_eq hi m
    have h := bound T hT
    rw [eq] at h
    exact (not_le.mpr hm) h
  refine ⟨hfin, ?_⟩
  change (S.ncard : ℝ) ≤ _
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact bound _ (by simp)
end Coupon.DiskZeros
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
namespace Coupon.CompactDraw
open Set DrawGrid
open scoped Classical
noncomputable section
def reversals (s : ℕ → ℝ) (n : ℕ) (a b : ℝ) :=
  {d : ℕ | ∃ c, Crossing s c d ∧ (c:ℝ)/n ∈ Icc a b ∧ (d:ℝ)/n ∈ Icc a b}
variable {s : ℕ → ℝ} {n : ℕ} {a b : ℝ} {f : ℂ → ℂ}
theorem discrete (hn : 0 < n) (hb : 0 ≤ b) (d : ℕ) :
    d ∈ reversals s n a b ↔ InWindow s ⌈a*n⌉₊ ⌊b*n⌋₊ d := by
  have p : (0:ℝ) < n := by positivity
  constructor
  · rintro ⟨c,h,l,u⟩
    exact ⟨c,Nat.ceil_le.mpr ((le_div_iff₀ p).mp l.1),h,Nat.le_floor ((div_le_iff₀ p).mp u.2)⟩
  · rintro ⟨c,l,h,u⟩
    have e := div_le_div_of_nonneg_right (show (c:ℝ) ≤ d by exact_mod_cast h.1.le) p.le
    have q := (le_div_iff₀ p).mpr (Nat.ceil_le.mp l)
    have t := (div_le_iff₀ p).mpr ((Nat.le_floor_iff (mul_nonneg hb p.le)).mp u)
    exact ⟨c,h,⟨q,e.trans t⟩,q.trans e,t⟩
theorem finite (hn : 0 < n) (hb : 0 ≤ b) : (reversals s n a b).Finite := by
  apply (finite_Iic ⌊b*n⌋₊).subset
  intro d hd
  obtain ⟨_,_,_,u⟩ := (discrete hn hb d).mp hd
  exact u
def Interpolates (s : ℕ → ℝ) (n : ℕ) (a b : ℝ) (f : ℂ → ℂ) :=
  (∀ x ∈ Icc a b, (f (x:ℂ)).im = 0) ∧
    ∀ d : ℕ, (d:ℝ)/n ∈ Icc a b → ∃ t : ℝ, 0 < t ∧ (f ((d:ℂ)/n)).re = t*s d
theorem interval_root (hn : 0 < n) (m : Interpolates s n a b f)
    (cont : ContinuousOn (fun t : ℝ => (f (t:ℂ)).re) (Icc a b))
    {c d : ℕ} (h : Crossing s c d) (l : (c:ℝ)/n ∈ Icc a b) (u : (d:ℝ)/n ∈ Icc a b) :
    ∃ t ∈ Ioo ((c:ℝ)/n) ((d:ℝ)/n), f (t:ℂ) = 0 := by
  let F := fun t : ℝ => (f (t:ℂ)).re
  have e (i : ℕ) (v : (i:ℝ)/n ∈ Icc a b) : ∃ t : ℝ, 0 < t ∧ F ((i:ℝ)/n) = t*s i := by
    simpa [F] using m.2 i v
  obtain ⟨t,pt,et⟩ := e c l
  obtain ⟨v,pv,ev⟩ := e d u
  have p : (0:ℝ) < n := by positivity
  have le := div_le_div_of_nonneg_right (show (c:ℝ) ≤ d by exact_mod_cast h.1.le) p.le
  have sub : Icc ((c:ℝ)/n) ((d:ℝ)/n) ⊆ Icc a b := Icc_subset_Icc l.1 u.2
  have neg : F (c/n)*F (d/n) < 0 := by
    rw [et,ev,show t*s c*(v*s d)=(t*v)*(s c*s d) by ring]
    exact mul_neg_of_pos_of_neg (mul_pos pt pv) h.2.1
  have z : (0:ℝ) ∈ F '' Ioo ((c:ℝ)/n) ((d:ℝ)/n) := by
    rcases mul_neg_iff.mp neg with q|q
    · exact intermediate_value_Ioo' le (cont.mono sub) ⟨q.2,q.1⟩
    · exact intermediate_value_Ioo le (cont.mono sub) ⟨q.1,q.2⟩
  obtain ⟨y,hy,eq⟩ := z
  exact ⟨y,hy,Complex.ext eq (m.1 _ (sub (Ioo_subset_Icc_self hy)))⟩
theorem inject (hn : 0 < n) (m : Interpolates s n a b f)
    (cont : ContinuousOn (fun t : ℝ => (f (t:ℂ)).re) (Icc a b))
    (fin : {x : ℝ | x ∈ Icc a b ∧ f (x:ℂ) = 0}.Finite) :
    (reversals s n a b).ncard ≤ {x : ℝ | x ∈ Icc a b ∧ f (x:ℂ) = 0}.ncard := by
  have pick (i : ℕ) : ∃ t : ℝ, i ∈ reversals s n a b → (t ∈ Icc a b ∧ f (t:ℂ) = 0) ∧
      ∃ c, Crossing s c i ∧ t ∈ Ioo ((c:ℝ)/n) ((i:ℝ)/n) := by
    by_cases h : i ∈ reversals s n a b
    · obtain ⟨c,v,l,u⟩ := h
      obtain ⟨t,ht,e⟩ := interval_root hn m cont v l u
      exact ⟨t,fun _ => ⟨⟨⟨l.1.trans ht.1.le,ht.2.le.trans u.2⟩,e⟩,c,v,ht⟩⟩
    · exact ⟨0,fun i => (h i).elim⟩
  choose y hy using pick
  apply Set.ncard_le_ncard_of_injOn y (fun i hi => (hy i hi).1) _ fin
  apply StrictMonoOn.injOn
  intro i hi j hj lt
  obtain ⟨_,vi,_,ti⟩ := (hy i hi).2
  obtain ⟨c,vj,tj,_⟩ := (hy j hj).2
  exact ti.trans_le ((div_le_div_of_nonneg_right
    (show (i:ℝ) ≤ c by exact_mod_cast ordered vi vj lt) (by positivity)).trans tj.le)
theorem logarithmic (a b C : ℝ) (hC : 0 ≤ C) (U : Set ℂ)
    (ho : IsOpen U) (hu : ∀ t ∈ Icc a b, (t : ℂ) ∈ U) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 2 ≤ n → ∀ (s : ℕ → ℝ) (f : ℂ → ℂ),
      Interpolates s n a b f → DifferentiableOn ℂ f U → (∀ z ∈ U, ‖f z‖ ≤ (n:ℝ)^C) →
      (∃ y ∈ Icc a b, (n:ℝ)^(-C) ≤ ‖f (y : ℂ)‖) →
      ((reversals s n a b).ncard : ℝ) ≤ B * Real.log n := by
  obtain ⟨B,hB,z⟩ := DiskZeros.logarithmic_zero_bound a b C hC U ho hu
  refine ⟨B,hB,?_⟩
  intro n hn s f m hf up lo
  obtain ⟨fin,bound⟩ := z n (by exact_mod_cast hn) f hf up lo
  have cont := Complex.continuous_re.comp_continuousOn
    (hf.continuousOn.comp Complex.continuous_ofReal.continuousOn hu)
  exact le_trans (Nat.cast_le.mpr (inject (by omega) m cont fin)) bound
end
end Coupon.CompactDraw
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
