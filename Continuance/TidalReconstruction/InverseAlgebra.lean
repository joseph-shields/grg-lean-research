import Continuance.TidalReconstruction.Wronskian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Algebraic parts of PUB03 Theorem 3.2

These identities describe the forced first-order coefficient and its
observable symmetric and skew parts. Analytic existence/uniqueness of the
time-dependent initial-value problem is a separate open proof obligation.
-/

namespace Continuance.TidalReconstruction

variable {dimension : ℕ}

/-- The material coefficient determined by the Gram derivative and skew record. -/
noncomputable def shapeLiftCoefficient (gramInverse shapeDerivative skew :
    Matrix (Fin dimension) (Fin dimension) ℝ) : Matrix (Fin dimension) (Fin dimension) ℝ :=
  (1 / 2 : ℝ) • (gramInverse * (shapeDerivative + skew))

/-- Multiplying by the Gram matrix recovers the prescribed sum. -/
theorem gram_mul_lift_coefficient
    (gram gramInverse shapeDerivative skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (left_inverse : gram * gramInverse = 1) :
    gram * shapeLiftCoefficient gramInverse shapeDerivative skew =
      (1 / 2 : ℝ) • (shapeDerivative + skew) := by
  simp [shapeLiftCoefficient, ← Matrix.mul_assoc, left_inverse]

/-- Transposition recovers the complementary symmetric-minus-skew part. -/
theorem lift_coefficient_transpose_mul_gram
    (gram gramInverse shapeDerivative skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (left_inverse : gram * gramInverse = 1)
    (gram_symmetric : gram.transpose = gram)
    (derivative_symmetric : shapeDerivative.transpose = shapeDerivative)
    (skew_symmetric : skew.transpose = -skew) :
    (shapeLiftCoefficient gramInverse shapeDerivative skew).transpose * gram =
      (1 / 2 : ℝ) • (shapeDerivative - skew) := by
  have first := congrArg Matrix.transpose
    (gram_mul_lift_coefficient gram gramInverse shapeDerivative skew left_inverse)
  simp [Matrix.transpose_mul, gram_symmetric, derivative_symmetric,
    skew_symmetric, Matrix.transpose_smul] at first
  simpa [smul_sub, sub_eq_add_neg] using first

/-- The prescribed shape derivative is the symmetric part of the lift. -/
theorem lift_coefficient_shape_derivative
    (gram gramInverse shapeDerivative skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (left_inverse : gram * gramInverse = 1)
    (gram_symmetric : gram.transpose = gram)
    (derivative_symmetric : shapeDerivative.transpose = shapeDerivative)
    (skew_symmetric : skew.transpose = -skew) :
    gram * shapeLiftCoefficient gramInverse shapeDerivative skew +
      (shapeLiftCoefficient gramInverse shapeDerivative skew).transpose * gram =
        shapeDerivative := by
  rw [gram_mul_lift_coefficient gram gramInverse shapeDerivative skew left_inverse,
    lift_coefficient_transpose_mul_gram gram gramInverse shapeDerivative skew
      left_inverse gram_symmetric derivative_symmetric skew_symmetric]
  simp only [smul_add, smul_sub]
  calc
    _ = (1 / 2 : ℝ) • shapeDerivative + (1 / 2 : ℝ) • shapeDerivative := by abel
    _ = shapeDerivative := by rw [← add_smul]; norm_num

/-- The prescribed relative-motion record is the skew part of the lift. -/
theorem lift_coefficient_skew_record
    (gram gramInverse shapeDerivative skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (left_inverse : gram * gramInverse = 1)
    (gram_symmetric : gram.transpose = gram)
    (derivative_symmetric : shapeDerivative.transpose = shapeDerivative)
    (skew_symmetric : skew.transpose = -skew) :
    gram * shapeLiftCoefficient gramInverse shapeDerivative skew -
      (shapeLiftCoefficient gramInverse shapeDerivative skew).transpose * gram =
        skew := by
  rw [gram_mul_lift_coefficient gram gramInverse shapeDerivative skew left_inverse,
    lift_coefficient_transpose_mul_gram gram gramInverse shapeDerivative skew
      left_inverse gram_symmetric derivative_symmetric skew_symmetric]
  simp only [smul_add, smul_sub]
  calc
    _ = (1 / 2 : ℝ) • skew + (1 / 2 : ℝ) • skew := by abel
    _ = skew := by rw [← add_smul]; norm_num

/-- If a compatible invertible motion already exists, its velocity is forced
by the observed Gram derivative and the conserved skew record. -/
theorem compatible_velocity_forced
    (position positionInverse gramInverse velocity shapeDerivative skew :
      Matrix (Fin dimension) (Fin dimension) ℝ)
    (right_inverse : position * positionInverse = 1)
    (gram_inverse : gramInverse * (position.transpose * position) = 1)
    (shape_derivative : shapeDerivative =
      position.transpose * velocity + velocity.transpose * position)
    (skew_record : skew =
      position.transpose * velocity - velocity.transpose * position) :
    velocity = position * shapeLiftCoefficient gramInverse shapeDerivative skew := by
  have bridge : position * gramInverse * position.transpose = 1 := by
    calc
      _ = (position * gramInverse * position.transpose) *
          (position * positionInverse) := by rw [right_inverse, Matrix.mul_one]
      _ = position * (gramInverse * (position.transpose * position)) * positionInverse := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [gram_inverse]; simpa using right_inverse
  have split : (1 / 2 : ℝ) • (shapeDerivative + skew) =
      position.transpose * velocity := by
    rw [shape_derivative, skew_record]
    simp only [smul_add, smul_sub]
    calc
      _ = (1 / 2 : ℝ) • (position.transpose * velocity) +
          (1 / 2 : ℝ) • (position.transpose * velocity) := by abel
      _ = position.transpose * velocity := by rw [← add_smul]; norm_num
  symm
  calc
    position * shapeLiftCoefficient gramInverse shapeDerivative skew =
        (position * gramInverse) * ((1 / 2 : ℝ) • (shapeDerivative + skew)) := by
          simp only [shapeLiftCoefficient, Matrix.mul_smul, Matrix.mul_assoc]
    _ = (position * gramInverse) * (position.transpose * velocity) := by rw [split]
    _ = (position * gramInverse * position.transpose) * velocity := by
          simp only [Matrix.mul_assoc]
    _ = velocity := by rw [bridge]; simp

/-- A positive-definite Gram matrix rules out a singular connecting-vector
matrix. This supplies the invertibility step once Gram preservation is known. -/
theorem position_isUnit_of_posDef_gram
    (position : Matrix (Fin dimension) (Fin dimension) ℝ)
    (positive : Matrix.PosDef (position.transpose * position)) : IsUnit position := by
  have determinant_positive := positive.det_pos
  have determinant_nonzero : (position.transpose * position).det ≠ 0 :=
    ne_of_gt determinant_positive
  rw [Matrix.det_mul, Matrix.det_transpose] at determinant_nonzero
  have position_det_nonzero : position.det ≠ 0 := by
    intro zero
    simp [zero] at determinant_nonzero
  exact (Matrix.isUnit_iff_isUnit_det position).mpr
    (isUnit_iff_ne_zero.mpr position_det_nonzero)

/-- Two invertible initial square roots of one Gram matrix differ by an
orthogonal left factor. Its constancy along a flow still needs ODE uniqueness. -/
theorem equal_gram_initial_orthogonal
    (first firstInverse second : Matrix (Fin dimension) (Fin dimension) ℝ)
    (right_inverse : first * firstInverse = 1)
    (equal_gram : second.transpose * second = first.transpose * first) :
    (second * firstInverse).transpose * (second * firstInverse) = 1 := by
  calc
    _ = firstInverse.transpose * (second.transpose * second) * firstInverse := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = firstInverse.transpose * (first.transpose * first) * firstInverse := by
      rw [equal_gram]
    _ = (first * firstInverse).transpose * (first * firstInverse) := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [right_inverse]; simp

/-- Entrywise differentiation of the Gram matrix, without assuming that
position is invertible. -/
theorem gram_entry_derivative_at
    (interval : Set ℝ)
    (position velocity : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (time : ℝ)
    (position_derivative : ∀ row column,
      HasDerivWithinAt (fun t => position t row column)
        (velocity time row column) interval time)
    (row column : Fin dimension) :
    HasDerivWithinAt
      (fun t => ((position t).transpose * position t) row column)
      (((velocity time).transpose * position time +
        (position time).transpose * velocity time) row column)
      interval time := by
  have product_derivative : HasDerivWithinAt
      (fun t => ∑ index : Fin dimension,
        position t index row * position t index column)
      (∑ index : Fin dimension,
        (velocity time index row * position time index column +
          position time index row * velocity time index column)) interval time := by
    apply HasDerivWithinAt.fun_sum
    intro index _
    exact (position_derivative index row).mul
      (position_derivative index column)
  convert product_derivative using 1
  · funext t
    simp [Matrix.mul_apply]
  · simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

/-- Uniform entrywise derivative hypotheses give the Gram product rule
at every time of the interval. -/
theorem gram_entry_derivative
    (interval : Set ℝ)
    (position velocity : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (position_derivative : ∀ time ∈ interval, ∀ row column,
      HasDerivWithinAt (fun t => position t row column)
        (velocity time row column) interval time)
    (time : ℝ) (inside : time ∈ interval) (row column : Fin dimension) :
    HasDerivWithinAt
      (fun t => ((position t).transpose * position t) row column)
      (((velocity time).transpose * position time +
        (position time).transpose * velocity time) row column)
      interval time :=
  gram_entry_derivative_at interval position velocity time
    (position_derivative time inside) row column

/-- Substitution of `X' = XA` gives the linear Gram evolution equation. -/
theorem gram_lift_derivative_algebra
    (position coefficient : Matrix (Fin dimension) (Fin dimension) ℝ) :
    (position * coefficient).transpose * position +
      position.transpose * (position * coefficient) =
        coefficient.transpose * (position.transpose * position) +
          (position.transpose * position) * coefficient := by
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- When the acceleration pairing is symmetric and position is invertible,
the reconstructed tidal operator is symmetric. The analytic proof that a
constant W gives this acceleration relation is tracked separately. -/
theorem reconstructed_tide_symmetric
    (position positionInverse acceleration :
      Matrix (Fin dimension) (Fin dimension) ℝ)
    (right_inverse : position * positionInverse = 1)
    (symmetric_acceleration :
      position.transpose * acceleration = acceleration.transpose * position) :
    (-(acceleration * positionInverse)).transpose =
      -(acceleration * positionInverse) := by
  have skew_bridge : positionInverse.transpose * acceleration.transpose =
      acceleration * positionInverse := by
    calc
      _ = positionInverse.transpose * (acceleration.transpose * position) *
            positionInverse := by simp only [Matrix.mul_assoc, right_inverse, Matrix.mul_one]
      _ = positionInverse.transpose * (position.transpose * acceleration) *
            positionInverse := by rw [← symmetric_acceleration]
      _ = (position * positionInverse).transpose * acceleration * positionInverse := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = acceleration * positionInverse := by rw [right_inverse]; simp
  simp [Matrix.transpose_mul, skew_bridge]

end Continuance.TidalReconstruction
