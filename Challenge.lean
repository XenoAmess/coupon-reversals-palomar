module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section
namespace Coupon.RelativeError
open Real
noncomputable section
theorem cube (x : ℝ) (hx : 0 ≤ x) : x^3 * Real.exp (-x) ≤ 27 := by sorry
theorem log_bound {n C H : ℝ} (hn : 1 ≤ n) (hC : 0 ≤ C)
    (hH : H ≤ 1+C*Real.log n) :
    H ≤ (1+2*C)*Real.sqrt n := by sorry
theorem tail {n H k L : ℝ} (hn : 0 < n) (hH : 0 < H)
    (hk : 0 < k) (h : H ≤ L*Real.sqrt n) :
    Real.exp (-(k*n/H)) ≤ (27*L^4/k^3)/(n*H) := by sorry
def budget (C b : ℝ) := 27*(1+2*C)^4/b^3
theorem exponential {n H b d C : ℝ} (hn : 1 ≤ n) (hH : 0 < H)
    (hC : 0 ≤ C) (h : H ≤ 1+C*Real.log n) (hb : 0 < b) (hd : 0 < d) :
    Real.exp (-(b*(n*H))*(d/H)^2/2) ≤ budget C (b*d^2/2) / (n*H) := by sorry
def total (C b d v M : ℝ) :=
  budget C (b*d^2/2) + (16*M/v^2/(2*π) + 1/(π*d*v)*budget C (v*d^2/2))
theorem absolute {n H b d C v : ℝ} (hn : 1 ≤ n) (hH : 0 < H)
    (hC : 0 ≤ C) (h : H ≤ 1+C*Real.log n) (hb : 0 < b)
    (hd : 0 < d) (hl : 0 < v) (M : ℝ) :
    let R := n*H
    let D := d/H
    Real.exp (-(b*R)*D^2/2) + ((16*M/(v^2*R))/(2*π) +
      1 / (π*D*v*R) * Real.exp (-(v*R)*D^2/2)) ≤ total C b d v M / R := by sorry
theorem relative {I G : ℂ} {V K R : ℝ} (hR : 0 < R)
    (hK : 0 ≤ K) (hV : 0 < V)
    (hg : G ≠ 0) (hb : ‖G^2‖ ≤ V*R) (he : ‖I - 1/G‖ ≤ K/R) :
    ‖I*G-1‖ ≤ K*√V/√R := by sorry
theorem width {c d b k : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hb : 0 < b) (hk : 0 < k) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ c*d/4 ∧ ε ≤ b*d/4 ∧ k*ε^2 ≤ b*d^2/4 ∧ ε ≤ 1/2 := by sorry
theorem strict {I G : ℂ} {K V n H : ℝ} (hn : 1 ≤ n) (hH : 1 ≤ H)
    (hV : 0 < V) (hg : G ≠ 0) (hb : ‖G^2‖ ≤ V*(n*H))
    (he : ‖I - 1/G‖ ≤ K/(n*H)) (hlarge : (|K| * √V)^2 < n) :
    ‖I*G-1‖ ≤ |K| * √V/√(n*H) ∧ |K| * √V/√(n*H) < 1 := by sorry
theorem contour {I G : ℂ} {n H b d C v M V : ℝ} (hn : 1 ≤ n) (hH : 1 ≤ H)
    (hC : 0 ≤ C) (h : H ≤ 1+C*Real.log n) (hb : 0 < b)
    (hd : 0 < d) (hl : 0 < v) (hV : 0 < V)
    (hg : G ≠ 0) (hG : ‖G^2‖ ≤ V*(n*H))
    (he : ‖I - 1/G‖ ≤ Real.exp (-(b*(n*H))*(d/H)^2/2) +
      ((16*M/(v^2*(n*H)))/(2*π) + 1 / (π*(d/H)*v*(n*H)) *
        Real.exp (-(v*(n*H))*(d/H)^2/2)))
    (hlarge : (|total C b d v M| * √V)^2 < n) :
    ‖I*G-1‖ ≤ |total C b d v M| * √V/√(n*H) ∧
      |total C b d v M| * √V/√(n*H) < 1 := by sorry
end
end Coupon.RelativeError
