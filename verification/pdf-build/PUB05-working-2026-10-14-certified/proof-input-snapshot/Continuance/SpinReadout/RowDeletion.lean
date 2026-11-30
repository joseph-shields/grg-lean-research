import Continuance.SpinReadout.ScalarLowerBound
import Mathlib.Data.Fin.Tuple.Basic

/-!
# PUB05: deleting any one of the fifteen scalar measurement rows

The remaining fourteen-row map is onto: fill the omitted mean with zero,
then apply the checked source inverse. Hence its rank is exactly fourteen
and its kernel is one-dimensional. The rows retain their source labels via
`Fin.succAbove`; the physical schedule and physical noninjectivity are bound
to this same map.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder

def sourceDeletedMeasurementMatrix (i : Fin 15) : Matrix (Fin 14) (Fin 15) ℝ :=
  sourceMeasurementR.submatrix i.succAbove id

noncomputable def sourceDeletedMeasurementMap (i : Fin 15) :
    (Fin 15 → ℝ) →ₗ[ℝ] (Fin 14 → ℝ) :=
  Matrix.toLin' (sourceDeletedMeasurementMatrix i)

theorem source_deleted_measurement_apply (i : Fin 15) (v : Fin 15 → ℝ) :
    sourceDeletedMeasurementMap i v =
      (sourceMeasurementR.mulVec v) ∘ i.succAbove := rfl

theorem source_deleted_measurement_right_inverse (i : Fin 15) (z : Fin 14 → ℝ) :
    sourceDeletedMeasurementMap i (sourceInverseR.mulVec (Fin.insertNth i 0 z)) = z := by
  rw [source_deleted_measurement_apply, Matrix.mulVec_mulVec,
    (mul_eq_one_comm).mpr source_inverse_real_left, Matrix.one_mulVec]
  exact Fin.insertNth_comp_succAbove i 0 z

theorem source_deleted_measurement_surjective (i : Fin 15) :
    Function.Surjective (sourceDeletedMeasurementMap i) := by
  intro z
  exact ⟨sourceInverseR.mulVec (Fin.insertNth i 0 z),
    source_deleted_measurement_right_inverse i z⟩

theorem source_row_deletion_rank_fourteen (i : Fin 15) :
    Module.finrank ℝ (LinearMap.range (sourceDeletedMeasurementMap i)) = 14 := by
  rw [LinearMap.range_eq_top.mpr (source_deleted_measurement_surjective i)]
  simp

theorem source_row_deletion_kernel_one (i : Fin 15) :
    Module.finrank ℝ (LinearMap.ker (sourceDeletedMeasurementMap i)) = 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (sourceDeletedMeasurementMap i)
  rw [source_row_deletion_rank_fourteen, Module.finrank_fin_fun] at h
  omega

theorem source_deleted_physical_schedule (i : Fin 15) (ρ : PairOperator)
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    (physicalSourceSchedule ρ) ∘ i.succAbove =
      sourceDeletedMeasurementMap i (sourceStateCoordinates
        (firstBlochOf ρ, secondBlochOf ρ, correlationBlochOf ρ)) := by
  rw [physical_source_schedule_eq ρ hρ htr, source_schedule_matrix,
    source_deleted_measurement_apply]

theorem source_row_deletion_physical_noninjective (i : Fin 15) :
    ∃ ρ₀ ρ₁ : PairOperator,
      ρ₀.PosSemidef ∧ ρ₁.PosSemidef ∧
      Matrix.trace ρ₀ = 1 ∧ Matrix.trace ρ₁ = 1 ∧ ρ₀ ≠ ρ₁ ∧
      (physicalSourceSchedule ρ₀) ∘ i.succAbove =
        (physicalSourceSchedule ρ₁) ∘ i.succAbove := by
  obtain ⟨ρ₀, ρ₁, hp₀, hp₁, ht₀, ht₁, hne, hmeans⟩ :=
    fewer_than_fifteen_linear_means_noninjective 14 (by omega)
      (sourceDeletedMeasurementMap i)
  exact ⟨ρ₀, ρ₁, hp₀, hp₁, ht₀, ht₁, hne, by
    simpa only [source_deleted_physical_schedule i ρ₀ hp₀ ht₀,
      source_deleted_physical_schedule i ρ₁ hp₁ ht₁] using hmeans⟩

end Continuance.SpinReadout
