import Continuance.TidalReconstruction.ShapeRegularity

/-!
# Second regularity of the PUB03 matrix lift

The first-order lift satisfies `X' = X A`. A derivative of `A` makes
the velocity `X A` differentiable; the exact acceleration is
`(X A) A + X A'`. This is proved entry by entry so the derivative
retains the matrix topology of the ODE theorem.
-/

namespace Continuance.TidalReconstruction

variable {dimension : ℕ}

/-- Matrix product rule for within-interval derivatives in the default
entrywise matrix topology. -/
theorem matrix_mul_hasDerivWithinAt
    (interval : Set ℝ) (time : ℝ)
    (first second : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (first_derivative second_derivative :
      Matrix (Fin dimension) (Fin dimension) ℝ)
    (first_has_derivative :
      HasDerivWithinAt first first_derivative interval time)
    (second_has_derivative :
      HasDerivWithinAt second second_derivative interval time) :
    HasDerivWithinAt (fun t => first t * second t)
      (first_derivative * second time + first time * second_derivative)
      interval time := by
  apply hasDerivWithinAt_pi.mpr
  intro row
  apply hasDerivWithinAt_pi.mpr
  intro column
  have product_derivative : HasDerivWithinAt
      (fun t => ∑ index : Fin dimension,
        first t row index * second t index column)
      (∑ index : Fin dimension,
        (first_derivative row index * second time index column +
          first time row index * second_derivative index column))
      interval time := by
    apply HasDerivWithinAt.fun_sum
    intro index _
    have left_entry := (hasDerivWithinAt_pi.mp
      ((hasDerivWithinAt_pi.mp first_has_derivative) row)) index
    have right_entry := (hasDerivWithinAt_pi.mp
      ((hasDerivWithinAt_pi.mp second_has_derivative) index)) column
    exact left_entry.mul right_entry
  convert product_derivative using 1
  · funext t
    simp [Matrix.mul_apply]
  · simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

/-- If the coefficient has a derivative `B`, the first-order lift's
velocity has the stated acceleration derivative. -/
theorem right_linear_ode_velocity_has_derivative
    (interval : Set ℝ)
    (coefficient motion coefficientDerivative :
      ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (motion_equation : ∀ time ∈ interval,
      HasDerivWithinAt motion (motion time * coefficient time)
        interval time)
    (coefficient_equation : ∀ time ∈ interval,
      HasDerivWithinAt coefficient (coefficientDerivative time)
        interval time) :
    ∀ time ∈ interval,
      HasDerivWithinAt
        (fun t => motion t * coefficient t)
        ((motion time * coefficient time) * coefficient time +
          motion time * coefficientDerivative time)
        interval time := by
  intro time inside
  exact matrix_mul_hasDerivWithinAt interval time motion coefficient
    (motion time * coefficient time) (coefficientDerivative time)
    (motion_equation time inside) (coefficient_equation time inside)

/-- Two continuous within-interval derivatives give entrywise C²
regularity, including the one-sided derivative at an included endpoint. -/
theorem scalar_C2_of_continuous_second_derivative
    (interval : Set ℝ) (unique : UniqueDiffOn ℝ interval)
    (position velocity acceleration : ℝ → ℝ)
    (acceleration_continuous : ContinuousOn acceleration interval)
    (position_equation : ∀ time ∈ interval,
      HasDerivWithinAt position (velocity time) interval time)
    (velocity_equation : ∀ time ∈ interval,
      HasDerivWithinAt velocity (acceleration time) interval time) :
    ContDiffOn ℝ 2 position interval := by
  have velocity_C1 : ContDiffOn ℝ 1 velocity interval :=
    (contDiffOn_one_iff_derivWithin unique).2 ⟨
      (fun time inside =>
        (velocity_equation time inside).differentiableWithinAt),
      acceleration_continuous.congr (fun time inside =>
        (velocity_equation time inside).derivWithin
          (unique.uniqueDiffWithinAt inside))⟩
  have derivative_C1 : ContDiffOn ℝ 1
      (derivWithin position interval) interval :=
    velocity_C1.congr (fun time inside =>
      (position_equation time inside).derivWithin
        (unique.uniqueDiffWithinAt inside))
  have position_differentiable : DifferentiableOn ℝ position interval :=
    fun time inside =>
      (position_equation time inside).differentiableWithinAt
  have result :=
    (contDiffOn_succ_iff_derivWithin (n := 1) unique).2
      ⟨position_differentiable, (by norm_num), derivative_C1⟩
  simpa only [Nat.cast_one, one_add_one_eq_two] using result

/-- A right-linear lift driven by a continuously differentiable matrix
coefficient is entrywise C². Its acceleration is continuous and has the
product-rule value at every included time. -/
theorem right_linear_ode_C2_of_C1_coefficient
    (interval : Set ℝ) (unique : UniqueDiffOn ℝ interval)
    (coefficient motion coefficientDerivative :
      ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_continuous : ContinuousOn coefficient interval)
    (coefficientDerivative_continuous :
      ContinuousOn coefficientDerivative interval)
    (motion_equation : ∀ time ∈ interval,
      HasDerivWithinAt motion (motion time * coefficient time)
        interval time)
    (coefficient_equation : ∀ time ∈ interval,
      HasDerivWithinAt coefficient (coefficientDerivative time)
        interval time) :
    let velocity : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
      fun time => motion time * coefficient time
    let acceleration : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
      fun time => velocity time * coefficient time +
        motion time * coefficientDerivative time
    (∀ row column,
      ContDiffOn ℝ 2 (fun time => motion time row column) interval) ∧
      ContinuousOn acceleration interval ∧
      ∀ time ∈ interval,
        HasDerivWithinAt velocity (acceleration time) interval time := by
  let velocity : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
    fun time => motion time * coefficient time
  let acceleration : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
    fun time => velocity time * coefficient time +
      motion time * coefficientDerivative time
  have motion_continuous : ContinuousOn motion interval := by
    apply continuousOn_pi.mpr
    intro row
    apply continuousOn_pi.mpr
    intro column time inside
    exact ((hasDerivWithinAt_pi.mp
      ((hasDerivWithinAt_pi.mp (motion_equation time inside)) row))
      column).continuousWithinAt
  have velocity_continuous : ContinuousOn velocity interval :=
    motion_continuous.mul coefficient_continuous
  have acceleration_continuous : ContinuousOn acceleration interval :=
    (velocity_continuous.mul coefficient_continuous).add
      (motion_continuous.mul coefficientDerivative_continuous)
  have velocity_equation : ∀ time ∈ interval,
      HasDerivWithinAt velocity (acceleration time) interval time :=
    right_linear_ode_velocity_has_derivative interval coefficient
      motion coefficientDerivative motion_equation coefficient_equation
  refine ⟨?_, acceleration_continuous, velocity_equation⟩
  intro row column
  apply scalar_C2_of_continuous_second_derivative interval unique
    (fun time => motion time row column)
    (fun time => velocity time row column)
    (fun time => acceleration time row column)
    ((continuousOn_pi.mp
      ((continuousOn_pi.mp acceleration_continuous) row)) column)
  · intro time inside
    exact (hasDerivWithinAt_pi.mp
      ((hasDerivWithinAt_pi.mp (motion_equation time inside)) row))
      column
  · intro time inside
    exact (hasDerivWithinAt_pi.mp
      ((hasDerivWithinAt_pi.mp (velocity_equation time inside)) row))
      column

end Continuance.TidalReconstruction
