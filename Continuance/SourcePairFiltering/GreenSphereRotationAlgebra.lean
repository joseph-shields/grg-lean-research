import Continuance.SourcePairFiltering.GreenSpherePathDerivative
import Mathlib.Tactic

open InnerProductSpace Laplacian

/-!
# PUB04: coordinate rotation generator algebra in three dimensions

Three skew fields correspond to rotations in the 01, 02 and 12 coordinate
planes. Their squared actions and Hessian contractions give the algebraic
part of the angular Laplacian identity. The analytic construction of their
rotation paths is a separate proof step.
-/

namespace Continuance.SourcePairFiltering

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Velocity field for rotation in the 01 coordinate plane. -/
noncomputable def greenSkew01 (x : E3) : E3 :=
  EuclideanSpace.single 0 (-x 1) + EuclideanSpace.single 1 (x 0)

/-- Velocity field for rotation in the 02 coordinate plane. -/
noncomputable def greenSkew02 (x : E3) : E3 :=
  EuclideanSpace.single 0 (-x 2) + EuclideanSpace.single 2 (x 0)

/-- Velocity field for rotation in the 12 coordinate plane. -/
noncomputable def greenSkew12 (x : E3) : E3 :=
  EuclideanSpace.single 1 (-x 2) + EuclideanSpace.single 2 (x 1)

/-- The three coordinate rotation accelerations sum to minus twice the
position vector. -/
theorem green_skew_acceleration_sum (x : E3) :
    greenSkew01 (greenSkew01 x) + greenSkew02 (greenSkew02 x) +
      greenSkew12 (greenSkew12 x) = (-2 : ℝ) • x := by
  ext i
  fin_cases i <;> simp [greenSkew01, greenSkew02, greenSkew12] <;> ring

/-- First standard coordinate vector. -/
noncomputable def greenBasis0 : E3 := EuclideanSpace.single 0 1

/-- Second standard coordinate vector. -/
noncomputable def greenBasis1 : E3 := EuclideanSpace.single 1 1

/-- Third standard coordinate vector. -/
noncomputable def greenBasis2 : E3 := EuclideanSpace.single 2 1

private noncomputable def vec (a b c : ℝ) : E3 :=
  a • greenBasis0 + b • greenBasis1 + c • greenBasis2

private theorem vec_eq (x : E3) : vec (x 0) (x 1) (x 2) = x := by
  ext i
  fin_cases i <;> simp [vec, greenBasis0, greenBasis1, greenBasis2]

private theorem skew_vec (a b c : ℝ) :
    greenSkew01 (vec a b c) = vec (-b) a 0 ∧
    greenSkew02 (vec a b c) = vec (-c) 0 a ∧
    greenSkew12 (vec a b c) = vec 0 (-c) b := by
  constructor
  · ext i; fin_cases i <;> simp [greenSkew01, vec, greenBasis0, greenBasis1, greenBasis2]
  constructor
  · ext i; fin_cases i <;> simp [greenSkew02, vec, greenBasis0, greenBasis1, greenBasis2]
  · ext i; fin_cases i <;> simp [greenSkew12, vec, greenBasis0, greenBasis1, greenBasis2]

private theorem hess_vec (H : E3 →L[ℝ] E3 →L[ℝ] ℝ) (a b c : ℝ) :
    H (vec (-b) a 0) (vec (-b) a 0) +
      H (vec (-c) 0 a) (vec (-c) 0 a) +
      H (vec 0 (-c) b) (vec 0 (-c) b) +
      H (vec a b c) (vec a b c) =
      (a ^ 2 + b ^ 2 + c ^ 2) *
        (H greenBasis0 greenBasis0 + H greenBasis1 greenBasis1 + H greenBasis2 greenBasis2) := by
  simp [vec, map_add, map_smul, smul_eq_mul]
  ring

private theorem coords_sq (x : E3) : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_succ]
  ring

/-- For any real bilinear form, the three tangential quadratic terms plus
the radial quadratic term equal the squared radius times the trace. No
symmetry assumption is needed because opposite mixed terms cancel. -/
theorem green_skew_hessian_identity (H : E3 →L[ℝ] E3 →L[ℝ] ℝ) (x : E3) :
    H (greenSkew01 x) (greenSkew01 x) + H (greenSkew02 x) (greenSkew02 x) +
      H (greenSkew12 x) (greenSkew12 x) + H x x =
      ‖x‖ ^ 2 *
        (H greenBasis0 greenBasis0 + H greenBasis1 greenBasis1 + H greenBasis2 greenBasis2) := by
  have hv := hess_vec H (x 0) (x 1) (x 2)
  obtain ⟨h01, h02, h12⟩ := skew_vec (x 0) (x 1) (x 2)
  rw [← h01, ← h02, ← h12, vec_eq x, coords_sq] at hv
  exact hv

/-- The trace in these three concrete coordinate vectors is Mathlib's
standard Euclidean Laplacian of the actual spatial test. -/
theorem green_hessian_trace_eq_laplacian
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤) (x : E3) :
    greenSpatialHessian φ x greenBasis0 greenBasis0 +
      greenSpatialHessian φ x greenBasis1 greenBasis1 +
      greenSpatialHessian φ x greenBasis2 greenBasis2 = greenTestLaplacian φ x := by
  rw [green_test_laplacian_apply,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (φ : E3 → ℝ) (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [greenSpatialHessian, greenBasis0, greenBasis1, greenBasis2,
    Fin.sum_univ_succ, EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]
  ring

/-- The coordinate rotation Hessian identity now uses the actual spatial
test Laplacian, ready for the sphere-variation theorem. -/
theorem green_skew_laplacian_identity
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤) (x : E3) :
    greenSpatialHessian φ x (greenSkew01 x) (greenSkew01 x) +
      greenSpatialHessian φ x (greenSkew02 x) (greenSkew02 x) +
      greenSpatialHessian φ x (greenSkew12 x) (greenSkew12 x) +
      greenSpatialHessian φ x x x = ‖x‖ ^ 2 * greenTestLaplacian φ x := by
  simpa only [green_hessian_trace_eq_laplacian] using
    green_skew_hessian_identity (greenSpatialHessian φ x) x

end Continuance.SourcePairFiltering
