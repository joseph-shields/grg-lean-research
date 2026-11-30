import Continuance.SourcePairFiltering.GreenSphereRotationAlgebra
import Mathlib.Tactic
/-!
# PUB04: the actual 01 coordinate rotation in three-dimensional space

The cosine/sine map is proved linear and norm preserving, then promoted to a
linear isometry equivalence. Its velocity is the checked 01 skew field and
its acceleration is the square of that field.
-/

namespace Continuance.SourcePairFiltering

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable def greenRotation01Linear (t : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun x := EuclideanSpace.single 0 (Real.cos t * x 0 - Real.sin t * x 1) +
    EuclideanSpace.single 1 (Real.sin t * x 0 + Real.cos t * x 1) +
    EuclideanSpace.single 2 (x 2)
  map_add' := by
    intro x y
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' := by
    intro c x
    ext i
    fin_cases i <;> simp <;> ring

private theorem green_rotation01_coords (t : ℝ) (x : E3) :
    greenRotation01Linear t x 0 = Real.cos t * x 0 - Real.sin t * x 1 ∧
    greenRotation01Linear t x 1 = Real.sin t * x 0 + Real.cos t * x 1 ∧
    greenRotation01Linear t x 2 = x 2 := by
  simp [greenRotation01Linear]

private theorem green_rotation01_norm (t : ℝ) (x : E3) : ‖greenRotation01Linear t x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  obtain ⟨h0, h1, h2⟩ := green_rotation01_coords t x
  simp [Fin.sum_univ_succ, h0, h1, h2]
  nlinarith [Real.sin_sq_add_cos_sq t]

noncomputable def greenRotation01Isometry (t : ℝ) : E3 →ₗᵢ[ℝ] E3 :=
  { greenRotation01Linear t with norm_map' := green_rotation01_norm t }

/-- Rotation through angle `t` in the 01 coordinate plane, fixing
the third coordinate. -/
noncomputable def greenRotation01 (t : ℝ) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometryEquiv.ofSurjective (greenRotation01Isometry t)
    ((greenRotation01Isometry t).toLinearMap.surjective_of_injective (greenRotation01Isometry t).injective)

/-- The rotation path velocity is exactly the 01 skew field at the
rotated vector. -/
theorem green_rotation01_hasDerivAt (x : E3) (u : ℝ) :
    HasDerivAt (fun t : ℝ => greenRotation01 t x) (greenSkew01 (greenRotation01 u x)) u := by
  have h0 := ((Real.hasDerivAt_cos u).mul_const (x 0)).sub
    ((Real.hasDerivAt_sin u).mul_const (x 1))
  have h1 := ((Real.hasDerivAt_sin u).mul_const (x 0)).add
    ((Real.hasDerivAt_cos u).mul_const (x 1))
  have hv := ((h0.smul_const greenBasis0).add
    (h1.smul_const greenBasis1)).add
      (hasDerivAt_const u ((x 2) • greenBasis2))
  convert hv using 1
  · funext t
    ext i
    fin_cases i <;> simp [greenRotation01, greenRotation01Isometry, greenRotation01Linear,
      greenBasis0, greenBasis1, greenBasis2]
  · ext i
    fin_cases i <;> simp [greenRotation01, greenRotation01Isometry, greenRotation01Linear,
      greenSkew01, greenBasis0, greenBasis1] <;> ring

private theorem green_rotation01_skew_commute (t : ℝ) (x : E3) :
    greenRotation01 t (greenSkew01 x) = greenSkew01 (greenRotation01 t x) := by
  ext i
  fin_cases i <;> simp [greenRotation01, greenRotation01Isometry, greenRotation01Linear, greenSkew01] <;> ring

/-- The path acceleration is the square of the 01 skew field. -/
theorem green_rotation01_accel_hasDerivAt (x : E3) (u : ℝ) :
    HasDerivAt (fun t : ℝ => greenSkew01 (greenRotation01 t x))
      (greenSkew01 (greenSkew01 (greenRotation01 u x))) u := by
  have hfun : (fun t : ℝ => greenSkew01 (greenRotation01 t x)) =
      (fun t : ℝ => greenRotation01 t (greenSkew01 x)) := by
    funext t; exact (green_rotation01_skew_commute t x).symm
  rw [hfun, ← green_rotation01_skew_commute]
  exact green_rotation01_hasDerivAt (greenSkew01 x) u

/-- The coordinate rotation begins at the identity. -/
theorem green_rotation01_zero (x : E3) : greenRotation01 0 x = x := by
  ext i
  fin_cases i <;> simp [greenRotation01, greenRotation01Isometry, greenRotation01Linear]

private noncomputable def greenSkew01Linear : E3 →ₗ[ℝ] E3 where
  toFun := greenSkew01
  map_add' := by
    intro x y
    ext i
    fin_cases i
    all_goals simp [greenSkew01]
    all_goals ring
  map_smul' := by
    intro c x
    ext i
    fin_cases i
    all_goals simp [greenSkew01]

/-- The concrete skew velocity field is continuous. -/
theorem green_skew01_continuous : Continuous greenSkew01 := by
  change Continuous (greenSkew01Linear : E3 → E3)
  exact greenSkew01Linear.continuous_of_finiteDimensional

/-- The 01 skew velocity never exceeds the input norm. -/
theorem green_skew01_norm_le (x : E3) : ‖greenSkew01 x‖ ≤ ‖x‖ := by
  have hleft : ‖greenSkew01 x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [greenSkew01, Fin.sum_univ_succ]
    ring
  have hright : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_succ]
    ring
  nlinarith [sq_nonneg (x 2), norm_nonneg (greenSkew01 x), norm_nonneg x]

/-- The rotation velocity is continuous across unit-sphere directions. -/
theorem green_rotation01_velocity_continuous (t : ℝ) :
    Continuous (fun n : Metric.sphere (0 : E3) 1 =>
      greenSkew01 (greenRotation01 t n.1)) :=
  green_skew01_continuous.comp
    ((greenRotation01 t).continuous.comp continuous_subtype_val)

/-- The rotation acceleration is continuous across unit-sphere directions. -/
theorem green_rotation01_accel_continuous (t : ℝ) :
    Continuous (fun n : Metric.sphere (0 : E3) 1 =>
      greenSkew01 (greenSkew01 (greenRotation01 t n.1))) :=
  green_skew01_continuous.comp (green_rotation01_velocity_continuous t)

/-- The 01 velocity and acceleration have unit norm bounds on the physical sphere. -/
theorem green_rotation01_velocity_accel_bound (t : ℝ)
    (n : Metric.sphere (0 : E3) 1) :
    ‖greenSkew01 (greenRotation01 t n.1)‖ ≤ 1 ∧
      ‖greenSkew01 (greenSkew01 (greenRotation01 t n.1))‖ ≤ 1 := by
  have hunit : ‖greenRotation01 t n.1‖ = 1 := by
    rw [(greenRotation01 t).norm_map]
    exact mem_sphere_zero_iff_norm.mp n.2
  constructor
  · exact (green_skew01_norm_le _).trans_eq hunit
  · exact (green_skew01_norm_le _).trans
      ((green_skew01_norm_le _).trans_eq hunit)

end Continuance.SourcePairFiltering
