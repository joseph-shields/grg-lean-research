import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Matrix.Mul

/-!
# Conserved relative-motion pairing

PUB03 Lemma 3.1. `position` and `velocity` are the Jacobi motion and its
first derivative. Their entrywise derivatives state the Jacobi equation
on a convex interval, including endpoints where only within-interval
derivatives are needed.
-/

namespace Continuance.TidalReconstruction

open Matrix

variable {dimension : ℕ}

/-- The skew position-velocity pairing in the manuscript's sign convention. -/
def relativeMotionPairing (position velocity : Matrix (Fin dimension) (Fin dimension) ℝ) :
    Matrix (Fin dimension) (Fin dimension) ℝ :=
  position.transpose * velocity - velocity.transpose * position

/-- The record is skew-symmetric for every position and velocity matrix. -/
theorem relative_motion_pairing_skew
    (position velocity : Matrix (Fin dimension) (Fin dimension) ℝ) :
    (relativeMotionPairing position velocity).transpose =
      -relativeMotionPairing position velocity := by
  simp [relativeMotionPairing, transpose_sub, transpose_mul]

/-- The Jacobi acceleration makes the skew acceleration pairing zero. -/
theorem jacobi_skew_acceleration_zero
    (position tide : Matrix (Fin dimension) (Fin dimension) ℝ)
    (symmetric : tide.transpose = tide) :
    position.transpose * (-(tide * position)) -
      (-(tide * position)).transpose * position = 0 := by
  rw [transpose_neg, transpose_mul, symmetric]
  simp only [mul_neg, neg_mul, sub_eq_add_neg, neg_neg]
  simp [Matrix.mul_assoc]

/-- Each entry of the pairing is a finite sum of labelled vector products. -/
theorem relative_motion_pairing_entry
    (position velocity : Matrix (Fin dimension) (Fin dimension) ℝ)
    (row column : Fin dimension) :
    relativeMotionPairing position velocity row column =
      ∑ index : Fin dimension,
        (position index row * velocity index column -
          velocity index row * position index column) := by
  simp [relativeMotionPairing, Matrix.sub_apply, Matrix.mul_apply,
    Finset.sum_sub_distrib]

/-- Differentiating the pairing before assuming a symmetric tide. This
identity also supplies the converse bridge from a constant record to a
symmetric position-acceleration pairing. -/
theorem relative_motion_pairing_entry_derivative_at
    (interval : Set ℝ)
    (position velocity : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (acceleration : Matrix (Fin dimension) (Fin dimension) ℝ)
    (time : ℝ) (row column : Fin dimension)
    (position_derivative : ∀ i j,
      HasDerivWithinAt (fun t => position t i j)
        (velocity time i j) interval time)
    (velocity_derivative : ∀ i j,
      HasDerivWithinAt (fun t => velocity t i j)
        (acceleration i j) interval time) :
    HasDerivWithinAt
      (fun t => relativeMotionPairing (position t) (velocity t) row column)
      (((position time).transpose * acceleration -
        acceleration.transpose * position time) row column)
      interval time := by
  have derivative : HasDerivWithinAt
      (fun t => ∑ index : Fin dimension,
        (position t index row * velocity t index column -
          velocity t index row * position t index column))
      (∑ index : Fin dimension,
        ((velocity time index row * velocity time index column +
          position time index row * acceleration index column) -
         (acceleration index row * position time index column +
          velocity time index row * velocity time index column))) interval time := by
    apply HasDerivWithinAt.fun_sum
    intro index _
    exact ((position_derivative index row).mul (velocity_derivative index column)).sub
      ((velocity_derivative index row).mul (position_derivative index column))
  convert derivative using 1
  · funext t
    exact relative_motion_pairing_entry (position t) (velocity t) row column
  · simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro index _
    ring

/-- A locally constant pairing forces the position-acceleration product to be
symmetric wherever within-interval derivatives are unique. -/
theorem constant_pairing_implies_symmetric_acceleration
    (interval : Set ℝ)
    (position velocity : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (acceleration : Matrix (Fin dimension) (Fin dimension) ℝ)
    (time : ℝ) (inside : time ∈ interval)
    (unique : UniqueDiffWithinAt ℝ interval time)
    (position_derivative : ∀ i j,
      HasDerivWithinAt (fun t => position t i j)
        (velocity time i j) interval time)
    (velocity_derivative : ∀ i j,
      HasDerivWithinAt (fun t => velocity t i j)
        (acceleration i j) interval time)
    (constant : ∀ t ∈ interval,
      relativeMotionPairing (position t) (velocity t) =
        relativeMotionPairing (position time) (velocity time)) :
    (position time).transpose * acceleration =
      acceleration.transpose * position time := by
  have zero_matrix : (position time).transpose * acceleration -
      acceleration.transpose * position time = 0 := by
    apply Matrix.ext
    intro row column
    have derivative := relative_motion_pairing_entry_derivative_at
      interval position velocity acceleration time row column
      position_derivative velocity_derivative
    have zero_derivative : HasDerivWithinAt
        (fun t => relativeMotionPairing (position t) (velocity t) row column)
        0 interval time := by
      apply (hasDerivWithinAt_const time interval
        (relativeMotionPairing (position time) (velocity time) row column)).congr_of_mem
        (fun t ht => congrArg (fun matrix => matrix row column) (constant t ht)) inside
    exact unique.eq_deriv interval derivative zero_derivative
  exact sub_eq_zero.mp zero_matrix

/-- Symmetric Jacobi acceleration conserves the full skew pairing on any
convex time interval. The derivative assumptions are entrywise statements of
`X' = V` and `V' = -T X`, so they also work at interval endpoints. -/
theorem relative_motion_pairing_conserved
    (interval : Set ℝ) (convex : Convex ℝ interval)
    (position velocity tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (position_derivative : ∀ time ∈ interval, ∀ row column,
      HasDerivWithinAt (fun t => position t row column)
        (velocity time row column) interval time)
    (velocity_derivative : ∀ time ∈ interval, ∀ row column,
      HasDerivWithinAt (fun t => velocity t row column)
        (-(tide time * position time) row column) interval time)
    (tide_symmetric : ∀ time ∈ interval, (tide time).transpose = tide time)
    (first second : ℝ) (first_in : first ∈ interval) (second_in : second ∈ interval) :
    relativeMotionPairing (position first) (velocity first) =
      relativeMotionPairing (position second) (velocity second) := by
  apply Matrix.ext
  intro row column
  let reading : ℝ → ℝ := fun time =>
    relativeMotionPairing (position time) (velocity time) row column
  have zero_derivative (time : ℝ) (inside : time ∈ interval) :
      HasDerivWithinAt reading 0 interval time := by
    let acceleration := -(tide time * position time)
    have derivative : HasDerivWithinAt
        (fun t => ∑ index : Fin dimension,
          (position t index row * velocity t index column -
            velocity t index row * position t index column))
        (∑ index : Fin dimension,
          ((velocity time index row * velocity time index column +
            position time index row * acceleration index column) -
           (acceleration index row * position time index column +
            velocity time index row * velocity time index column))) interval time := by
      apply HasDerivWithinAt.fun_sum
      intro index _
      exact ((position_derivative time inside index row).mul
        (velocity_derivative time inside index column)).sub
        ((velocity_derivative time inside index row).mul
          (position_derivative time inside index column))
    have acceleration_zero :
        (position time).transpose * acceleration - acceleration.transpose * position time = 0 :=
      jacobi_skew_acceleration_zero (position time) (tide time)
        (tide_symmetric time inside)
    have derivative_value_zero :
        (∑ index : Fin dimension,
          ((velocity time index row * velocity time index column +
            position time index row * acceleration index column) -
           (acceleration index row * position time index column +
            velocity time index row * velocity time index column))) = 0 := by
      calc
        _ = ∑ index : Fin dimension,
            (position time index row * acceleration index column -
              acceleration index row * position time index column) := by
                apply Finset.sum_congr rfl
                intro index _
                ring
        _ = 0 := by
          simpa only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.zero_apply, Finset.sum_sub_distrib] using
              congrArg (fun matrix : Matrix (Fin dimension) (Fin dimension) ℝ => matrix row column)
                acceleration_zero
    convert derivative using 1
    · funext t
      exact relative_motion_pairing_entry (position t) (velocity t) row column
    · exact derivative_value_zero.symm
  have bound : ‖reading second - reading first‖ ≤ (0 : ℝ) := by
    simpa using convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := (0 : ℝ))
      (f := reading) (f' := fun _ => (0 : ℝ))
      zero_derivative (fun _ _ => by simp) first_in second_in
  have equality : reading second = reading first := by
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm bound (norm_nonneg _)))
  exact equality.symm

end Continuance.TidalReconstruction
