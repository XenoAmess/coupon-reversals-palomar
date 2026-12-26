module
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section
namespace Coupon.ArcBound
open Real
theorem odd_bound (z : ℂ) :
    ‖Complex.exp z - Complex.exp (-z)‖ ≤ exp ‖z‖ - exp (-‖z‖) := by sorry
theorem uniform_cap (z : ℂ) :
    ‖Complex.exp z-1‖ ≤ (exp ‖z‖-1)*exp ((z.re-‖z‖)/2) := by sorry
theorem cosine_drop (θ : ℝ) (hθ : |θ| ≤ π) :
    (cos θ-1)/2 ≤ -(θ^2/π^2) := by sorry
noncomputable def ray (R θ : ℝ) : ℂ := R * Complex.exp (θ * Complex.I)
theorem drop (R θ : ℝ) (hR : 0 ≤ R) (hθ : |θ| ≤ π) :
    ‖Complex.exp (ray R θ)-1‖ ≤ (exp R-1) * exp (-R*θ^2/π^2) := by sorry
theorem positive_sum (R θ : ℝ) (hR : 0 ≤ R) (hθ : |θ| ≤ π)
    (m : ℕ) (s : Finset ℕ) (p : ℕ → ℝ) (hp : ∀ j ∈ s, 0 ≤ p j)
    (hm : ∀ j ∈ s, m ≤ j) :
    ‖∑ j ∈ s, (p j:ℂ) * (Complex.exp (ray R θ)-1)^j‖ ≤
      (∑ j ∈ s, p j * (exp R-1)^j) * exp (-(m:ℝ)*R*θ^2/π^2) := by sorry
theorem shifted (R A θ φ : ℝ) (hA : 0 ≤ A) (hR : A ≤ R)
    (hθ : |θ|/2 ≤ |φ|) (hφ : |φ| ≤ π)
    (m : ℕ) (s : Finset ℕ) (p : ℕ → ℝ) (hp : ∀ j ∈ s, 0 ≤ p j)
    (hm : ∀ j ∈ s, m ≤ j) :
    ‖∑ j ∈ s, (p j:ℂ) * (Complex.exp (ray R φ)-1)^j‖ ≤
      (∑ j ∈ s, p j * (exp R-1)^j) * exp (-(m:ℝ)*A*θ^2/(4*π^2)) := by sorry
theorem absorption {n A δ β k ε a θ : ℝ} (hn : 0 ≤ n) (hA : 0 < A)
    (hd : 0 < δ) (hb : 0 < β) (ht : δ ≤ A*|θ|)
    (he : ε ≤ β*δ/4) (hk : k*ε^2 ≤ β*δ^2/4) (ha : |a| ≤ ε) :
    -n*β*A*θ^2 + n*a*θ + n*k*ε^2/A ≤ -n*β*A*θ^2/2 := by sorry
theorem phase (m : ℕ) (α : ℂ) (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (2*(m:ℂ)) * α * θ)‖ =
      exp (2*(m:ℝ)*α.im*θ) := by sorry
theorem combine {Z D : ℂ} {P Q u v : ℝ} (hP : 0 ≤ P) (hQ : 0 < Q)
    (hD : D ≠ 0) (hZ : ‖Z‖ ≤ P * exp u) (hd : Q ≤ ‖D‖ * exp v) :
    ‖Z / D‖ ≤ P / Q * exp (u+v) := by sorry
theorem outer_arc {R A θ φ b δ k ε Q : ℝ} {D α : ℂ}
    (hA : 0 < A) (hb : 0 < b) (hR : b*A ≤ R)
    (hθ : |θ|/2 ≤ |φ|) (hφ : |φ| ≤ π)
    (m : ℕ) (s : Finset ℕ) (p : ℕ → ℝ) (hp : ∀ j ∈ s, 0 ≤ p j)
    (hm : ∀ j ∈ s, m ≤ j) (hQ : 0 < Q) (hD : D ≠ 0)
    (hr : Q ≤ ‖D‖ * exp (2*(m:ℝ)*k*ε^2/A))
    (hd : 0 < δ) (ht : δ ≤ A*|θ|) (ha : |α.im| ≤ ε)
    (he : ε ≤ b/(8*π^2)*δ/4) (hk : k*ε^2 ≤ b/(8*π^2)*δ^2/4) :
    ‖(∑ j ∈ s, (p j:ℂ) * (Complex.exp (ray R φ)-1)^j) / D *
      Complex.exp (-Complex.I * (2*(m:ℂ)) * α * θ)‖ ≤
      (∑ j ∈ s, p j * (exp R-1)^j) / Q *
        exp (-(2*(m:ℝ))*(b/(8*π^2))*A*θ^2/2) := by sorry
end Coupon.ArcBound
