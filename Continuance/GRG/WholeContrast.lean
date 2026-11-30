import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # GRG T1 and T8: whole/contrast coordinates and the square balance

Source: condensed construction v0.15, displayed T1, S1 and T8.
The optimization result concerns the displayed elementary balance; its
application to source estimates retains those estimates as separate inputs.
-/

namespace Continuance.GRG

/-- Ordered whole and signed difference, without losing the ordering. -/
noncomputable def sumContrastEquiv : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun pair := (pair.1 + pair.2, pair.1 - pair.2)
  invFun pair := ((pair.1 + pair.2) / 2, (pair.1 - pair.2) / 2)
  left_inv := by intro pair; ext <;> dsimp <;> ring
  right_inv := by intro pair; ext <;> dsimp <;> ring

theorem whole_square (a b : ℝ) :
    (a + b) ^ 2 = 4 * a * b + (a - b) ^ 2 := by ring

theorem ordered_parts_recovered (a b : ℝ) :
    ((a + b + (a - b)) / 2, (a + b - (a - b)) / 2) = (a, b) := by
  exact sumContrastEquiv.left_inv (a, b)

theorem unsigned_residual_loses_order :
    (3 + 1 : ℝ) = 1 + 3 ∧ (3 - 1 : ℝ) ^ 2 = (1 - 3) ^ 2 ∧
      (3 - 1 : ℝ) ≠ 1 - 3 := by norm_num

theorem square_root_balance (x m : ℝ) (hx : 0 ≤ x) (hm : 0 < m) :
    x / m + m - 2 * Real.sqrt x = (m - Real.sqrt x) ^ 2 / m := by
  field_simp
  nlinarith [Real.sq_sqrt hx]

theorem square_root_lower_bound (x m : ℝ) (hx : 0 ≤ x) (hm : 0 < m) :
    2 * Real.sqrt x ≤ x / m + m := by
  have h := div_nonneg (sq_nonneg (m - Real.sqrt x)) hm.le
  rw [← square_root_balance x m hx hm] at h
  linarith

theorem square_root_equality_iff (x m : ℝ) (hx : 0 ≤ x) (hm : 0 < m) :
    x / m + m = 2 * Real.sqrt x ↔ m = Real.sqrt x := by
  have h := square_root_balance x m hx hm
  constructor
  · intro heq
    have hz : (m - Real.sqrt x) ^ 2 = 0 := by
      have hd : (m - Real.sqrt x) ^ 2 / m = 0 := by linarith
      exact (div_eq_zero_iff).mp hd |>.resolve_right (ne_of_gt hm)
    nlinarith [sq_nonneg (m - Real.sqrt x)]
  · intro heq
    subst m
    rw [sub_self, zero_pow (by decide), zero_div] at h
    linarith

/-- A quadratic norm satisfying the parallelogram law supplies its inner product. -/
noncomputable def innerProductFromQuadraticNorm (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (h : ∀ u v : E, ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) :
    InnerProductSpace ℝ E :=
  InnerProductSpace.ofNorm ℝ (by intro u v; simpa only [pow_two] using h u v)

theorem quadratic_polarization {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) :
    inner ℝ u v = (‖u + v‖ ^ 2 - ‖u - v‖ ^ 2) / 4 := by
  simpa only [pow_two, RCLike.re_to_real] using
    (re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four (𝕜 := ℝ) u v)

/-- Hyperplane reflection is the negative of reflection in the normal's line. -/
noncomputable def quadraticReflection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (normal vector : E) : E :=
  -(Submodule.reflection (ℝ ∙ normal) vector)

theorem quadratic_reflection_formula {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (normal vector : E) :
    quadraticReflection normal vector =
      vector - (2 * inner ℝ vector normal / ‖normal‖ ^ 2) • normal := by
  rw [quadraticReflection, Submodule.reflection_singleton_apply, neg_sub]
  congr 1
  simp only [two_smul]
  rw [← add_smul]
  congr 1
  rw [real_inner_comm]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ring

theorem quadratic_reflection_preserves_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (normal vector : E) :
    ‖quadraticReflection normal vector‖ = ‖vector‖ := by
  simp [quadraticReflection]

theorem quadratic_reflection_involution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (normal vector : E) :
    quadraticReflection normal (quadraticReflection normal vector) = vector := by
  simp [quadraticReflection, Submodule.reflection_reflection]

theorem quadratic_reflection_fixes_perpendicular {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (normal vector : E) (h : inner ℝ vector normal = 0) :
    quadraticReflection normal vector = vector := by
  simp [quadratic_reflection_formula, h]

end Continuance.GRG
