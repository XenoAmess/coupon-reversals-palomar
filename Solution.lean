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
