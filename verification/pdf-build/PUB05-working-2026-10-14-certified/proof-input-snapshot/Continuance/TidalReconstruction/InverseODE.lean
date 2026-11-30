import Continuance.TidalReconstruction.InverseAlgebra
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Matrix.Normed

/-!
# Conditional uniqueness for the PUB03 matrix lift

On a fixed compact time interval, a uniform bound on the continuous matrix
coefficient gives the Lipschitz constant required by mathlib's ODE theorem.
Global continuation and the source-C² derivative interpretation remain open.
-/

namespace Continuance.TidalReconstruction

open scoped Matrix.Norms.Operator

variable {dimension : ℕ}

/-- Right multiplication by a fixed real matrix is Lipschitz in the
operator matrix norm, with the coefficient's norm as constant. -/
theorem right_matrix_multiplication_lipschitz
    (coefficient : Matrix (Fin dimension) (Fin dimension) ℝ) :
    LipschitzWith ‖coefficient‖₊
      (fun state : Matrix (Fin dimension) (Fin dimension) ℝ => state * coefficient) := by
  apply LipschitzWith.of_dist_le_mul
  intro first second
  simpa [dist_eq_norm, ← sub_mul, mul_comm] using
    norm_mul_le (first - second) coefficient

/-- Left matrix multiplication has the analogous Lipschitz bound. -/
theorem left_matrix_multiplication_lipschitz
    (coefficient : Matrix (Fin dimension) (Fin dimension) ℝ) :
    LipschitzWith ‖coefficient‖₊
      (fun state : Matrix (Fin dimension) (Fin dimension) ℝ => coefficient * state) := by
  apply LipschitzWith.of_dist_le_mul
  intro first second
  simpa [dist_eq_norm, ← mul_sub] using
    norm_mul_le coefficient (first - second)

/-- The linear Gram vector field is Lipschitz at every fixed time. -/
theorem gram_vector_field_lipschitz
    (coefficient : Matrix (Fin dimension) (Fin dimension) ℝ) :
    LipschitzWith (‖coefficient.transpose‖₊ + ‖coefficient‖₊)
      (fun state : Matrix (Fin dimension) (Fin dimension) ℝ =>
        coefficient.transpose * state + state * coefficient) := by
  exact (left_matrix_multiplication_lipschitz coefficient.transpose).add
    (right_matrix_multiplication_lipschitz coefficient)

/-- Two solutions of the same right-linear matrix equation agree to the
right of their common initial time, provided its coefficient is uniformly
bounded there. The reversed-time companion is a separate obligation. -/
theorem right_linear_ode_unique_forward
    (initial final : ℝ)
    (coefficient first second : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (bound : NNReal)
    (coefficient_bounded : ∀ time ∈ Set.Ico initial final,
      ‖coefficient time‖₊ ≤ bound)
    (first_continuous : ContinuousOn first (Set.Icc initial final))
    (second_continuous : ContinuousOn second (Set.Icc initial final))
    (first_equation : ∀ time ∈ Set.Ico initial final,
      HasDerivWithinAt first (first time * coefficient time) (Set.Ici time) time)
    (second_equation : ∀ time ∈ Set.Ico initial final,
      HasDerivWithinAt second (second time * coefficient time) (Set.Ici time) time)
    (same_initial : first initial = second initial) :
    Set.EqOn first second (Set.Icc initial final) := by
  apply ODE_solution_unique_of_mem_Icc_right
    (v := fun time state => state * coefficient time)
    (s := fun _ => Set.univ) (K := bound)
    (fun time inside => ((right_matrix_multiplication_lipschitz
      (coefficient time)).weaken (coefficient_bounded time inside)).lipschitzOnWith)
    first_continuous first_equation (fun _ _ => Set.mem_univ _)
    second_continuous second_equation (fun _ _ => Set.mem_univ _) same_initial

/-- The same uniqueness statement to the left of the initial time. -/
theorem right_linear_ode_unique_backward
    (earlier initial : ℝ)
    (coefficient first second : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (bound : NNReal)
    (coefficient_bounded : ∀ time ∈ Set.Ioc earlier initial,
      ‖coefficient time‖₊ ≤ bound)
    (first_continuous : ContinuousOn first (Set.Icc earlier initial))
    (second_continuous : ContinuousOn second (Set.Icc earlier initial))
    (first_equation : ∀ time ∈ Set.Ioc earlier initial,
      HasDerivWithinAt first (first time * coefficient time) (Set.Iic time) time)
    (second_equation : ∀ time ∈ Set.Ioc earlier initial,
      HasDerivWithinAt second (second time * coefficient time) (Set.Iic time) time)
    (same_initial : first initial = second initial) :
    Set.EqOn first second (Set.Icc earlier initial) := by
  apply ODE_solution_unique_of_mem_Icc_left
    (v := fun time state => state * coefficient time)
    (s := fun _ => Set.univ) (K := bound)
    (fun time inside => ((right_matrix_multiplication_lipschitz
      (coefficient time)).weaken (coefficient_bounded time inside)).lipschitzOnWith)
    first_continuous first_equation (fun _ _ => Set.mem_univ _)
    second_continuous second_equation (fun _ _ => Set.mem_univ _) same_initial

/-- A continuous coefficient has a uniform operator-norm bound on a compact
time interval. -/
theorem coefficient_norm_bounded_on_Icc
    (initial final : ℝ)
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (continuous : ContinuousOn coefficient (Set.Icc initial final)) :
    ∃ bound : NNReal, ∀ time ∈ Set.Icc initial final,
      ‖coefficient time‖₊ ≤ bound := by
  have norm_continuous : ContinuousOn (fun time => ‖coefficient time‖₊)
      (Set.Icc initial final) := continuous_nnnorm.comp_continuousOn continuous
  obtain ⟨bound, upper⟩ :=
    (isCompact_Icc.bddAbove_image norm_continuous)
  exact ⟨bound, fun time inside => upper (Set.mem_image_of_mem _ inside)⟩

/-- A nonsingular continuous Gram history has a continuous matrix inverse
on its stated interval. The inverse is the actual matrix inverse. -/
theorem gram_inverse_continuousOn
    (interval : Set ℝ)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_continuous : ContinuousOn gram interval)
    (gram_nonsingular : ∀ time ∈ interval, (gram time).det ≠ 0) :
    ContinuousOn (fun time => (gram time)⁻¹) interval := by
  have determinant_continuous : ContinuousOn (fun time => (gram time).det) interval := by
    fun_prop
  have adjugate_continuous : ContinuousOn (fun time => (gram time).adjugate) interval := by
    fun_prop
  have inverse_determinant_continuous :
      ContinuousOn (fun time => ((gram time).det)⁻¹) interval :=
    determinant_continuous.inv₀ gram_nonsingular
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact inverse_determinant_continuous.smul adjugate_continuous

/-- Continuous Gram and derivative data give a continuous forced lift
coefficient wherever the Gram determinant stays nonzero. -/
theorem shape_lift_coefficient_continuousOn
    (interval : Set ℝ)
    (gram shapeDerivative : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_continuous : ContinuousOn gram interval)
    (derivative_continuous : ContinuousOn shapeDerivative interval)
    (gram_nonsingular : ∀ time ∈ interval, (gram time).det ≠ 0) :
    ContinuousOn (fun time =>
      shapeLiftCoefficient (gram time)⁻¹ (shapeDerivative time) skew) interval := by
  have inverse_continuous :=
    gram_inverse_continuousOn interval gram gram_continuous gram_nonsingular
  unfold shapeLiftCoefficient
  fun_prop

/-- Positive-definite Gram data automatically supply nonsingularity for the
coefficient-continuity statement. -/
theorem shape_lift_coefficient_continuousOn_of_posDef
    (interval : Set ℝ)
    (gram shapeDerivative : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_continuous : ContinuousOn gram interval)
    (derivative_continuous : ContinuousOn shapeDerivative interval)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef) :
    ContinuousOn (fun time =>
      shapeLiftCoefficient (gram time)⁻¹ (shapeDerivative time) skew) interval := by
  apply shape_lift_coefficient_continuousOn interval gram shapeDerivative skew
    gram_continuous derivative_continuous
  intro time inside
  exact ((gram_positive time inside).det_pos).ne'

/-- The source's positive Gram and continuous first derivative give a
finite coefficient bound on each compact segment. -/
theorem shape_lift_coefficient_bounded_on_Icc_of_posDef
    (initial final : ℝ)
    (gram shapeDerivative : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_continuous : ContinuousOn gram (Set.Icc initial final))
    (derivative_continuous : ContinuousOn shapeDerivative (Set.Icc initial final))
    (gram_positive : ∀ time ∈ Set.Icc initial final, (gram time).PosDef) :
    ∃ bound : NNReal, ∀ time ∈ Set.Icc initial final,
      ‖shapeLiftCoefficient (gram time)⁻¹ (shapeDerivative time) skew‖₊ ≤ bound := by
  exact coefficient_norm_bounded_on_Icc initial final _
    (shape_lift_coefficient_continuousOn_of_posDef (Set.Icc initial final)
      gram shapeDerivative skew gram_continuous derivative_continuous gram_positive)

/-- Continuity of the coefficient supplies the forward uniqueness bound. -/
theorem right_linear_ode_unique_forward_continuous
    (initial final : ℝ)
    (coefficient first second : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_continuous : ContinuousOn coefficient (Set.Icc initial final))
    (first_continuous : ContinuousOn first (Set.Icc initial final))
    (second_continuous : ContinuousOn second (Set.Icc initial final))
    (first_equation : ∀ time ∈ Set.Ico initial final,
      HasDerivWithinAt first (first time * coefficient time) (Set.Ici time) time)
    (second_equation : ∀ time ∈ Set.Ico initial final,
      HasDerivWithinAt second (second time * coefficient time) (Set.Ici time) time)
    (same_initial : first initial = second initial) :
    Set.EqOn first second (Set.Icc initial final) := by
  obtain ⟨bound, bounded⟩ :=
    coefficient_norm_bounded_on_Icc initial final coefficient coefficient_continuous
  exact right_linear_ode_unique_forward initial final coefficient first second bound
    (fun time inside => bounded time (Set.Ico_subset_Icc_self inside))
    first_continuous second_continuous first_equation second_equation same_initial

/-- Continuity also supplies the reversed-time uniqueness bound. -/
theorem right_linear_ode_unique_backward_continuous
    (earlier initial : ℝ)
    (coefficient first second : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_continuous : ContinuousOn coefficient (Set.Icc earlier initial))
    (first_continuous : ContinuousOn first (Set.Icc earlier initial))
    (second_continuous : ContinuousOn second (Set.Icc earlier initial))
    (first_equation : ∀ time ∈ Set.Ioc earlier initial,
      HasDerivWithinAt first (first time * coefficient time) (Set.Iic time) time)
    (second_equation : ∀ time ∈ Set.Ioc earlier initial,
      HasDerivWithinAt second (second time * coefficient time) (Set.Iic time) time)
    (same_initial : first initial = second initial) :
    Set.EqOn first second (Set.Icc earlier initial) := by
  obtain ⟨bound, bounded⟩ :=
    coefficient_norm_bounded_on_Icc earlier initial coefficient coefficient_continuous
  exact right_linear_ode_unique_backward earlier initial coefficient first second bound
    (fun time inside => bounded time (Set.Ioc_subset_Icc_self inside))
    first_continuous second_continuous first_equation second_equation same_initial

/-- A continuous coefficient need not have a global uniform norm bound:
compact bounds on the segment joining any target time to the initial time
still give uniqueness on the whole real line. -/
theorem right_linear_ode_unique_global
    (initial : ℝ)
    (coefficient first second : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_continuous : Continuous coefficient)
    (first_equation : ∀ time,
      HasDerivAt first (first time * coefficient time) time)
    (second_equation : ∀ time,
      HasDerivAt second (second time * coefficient time) time)
    (same_initial : first initial = second initial) :
    first = second := by
  have first_continuous : Continuous first :=
    continuous_iff_continuousAt.mpr (fun time => (first_equation time).continuousAt)
  have second_continuous : Continuous second :=
    continuous_iff_continuousAt.mpr (fun time => (second_equation time).continuousAt)
  funext time
  rcases le_total initial time with forward | backward
  · exact right_linear_ode_unique_forward_continuous initial time coefficient first second
      coefficient_continuous.continuousOn first_continuous.continuousOn
      second_continuous.continuousOn
      (fun t _ => (first_equation t).hasDerivWithinAt)
      (fun t _ => (second_equation t).hasDerivWithinAt)
      same_initial (Set.mem_Icc.mpr ⟨forward, le_rfl⟩)
  · exact right_linear_ode_unique_backward_continuous time initial coefficient first second
      coefficient_continuous.continuousOn first_continuous.continuousOn
      second_continuous.continuousOn
      (fun t _ => (first_equation t).hasDerivWithinAt)
      (fun t _ => (second_equation t).hasDerivWithinAt)
      same_initial (Set.mem_Icc.mpr ⟨le_rfl, backward⟩)

/-- Picard–Lindelöf supplies an actual matrix lift on a sufficiently short
compact segment. The field bound and segment length are explicit so that
this statement can later be used in a continuation argument. -/
theorem right_linear_ode_exists_on_short_segment
    (tmin tmax : ℝ) (initial_time : Set.Icc tmin tmax)
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (radius field_bound coefficient_bound : NNReal)
    (coefficient_continuous : ContinuousOn coefficient (Set.Icc tmin tmax))
    (coefficient_norm_bound : ∀ time ∈ Set.Icc tmin tmax,
      ‖coefficient time‖₊ ≤ coefficient_bound)
    (vector_field_bound : ∀ time ∈ Set.Icc tmin tmax,
      ∀ state ∈ Metric.closedBall initial radius,
        ‖state * coefficient time‖ ≤ field_bound)
    (short : field_bound *
      max (tmax - (initial_time : ℝ)) ((initial_time : ℝ) - tmin) ≤ radius) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      ∀ time ∈ Set.Icc tmin tmax,
        HasDerivWithinAt motion (motion time * coefficient time)
          (Set.Icc tmin tmax) time := by
  have picard : IsPicardLindelof
      (fun time state => state * coefficient time)
      initial_time initial radius 0 field_bound coefficient_bound := by
    refine {
      lipschitzOnWith := ?_
      continuousOn := ?_
      norm_le := ?_
      mul_max_le := ?_
    }
    · intro time inside
      exact ((right_matrix_multiplication_lipschitz (coefficient time)).weaken
        (coefficient_norm_bound time inside)).lipschitzOnWith
    · intro state _
      exact continuousOn_const.mul coefficient_continuous
    · exact vector_field_bound
    · simpa using short
  exact picard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- A coefficient bound gives the local vector-field bound required by
Picard–Lindelöf on any ball around the initial matrix. -/
theorem right_linear_field_bound_on_ball
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient : Matrix (Fin dimension) (Fin dimension) ℝ)
    (radius coefficient_bound : NNReal)
    (bounded : ‖coefficient‖₊ ≤ coefficient_bound)
    (state : Matrix (Fin dimension) (Fin dimension) ℝ)
    (inside : state ∈ Metric.closedBall initial radius) :
    ‖state * coefficient‖ ≤ ((‖initial‖₊ + radius) * coefficient_bound : NNReal) := by
  have near : ‖state - initial‖₊ ≤ radius := mem_closedBall_iff_nnnorm.mp inside
  have state_bound : ‖state‖₊ ≤ ‖initial‖₊ + radius := by
    calc
      ‖state‖₊ = ‖(state - initial) + initial‖₊ := by simp
      _ ≤ ‖state - initial‖₊ + ‖initial‖₊ := nnnorm_add_le _ _
      _ ≤ ‖initial‖₊ + radius := by
        simpa only [add_comm] using add_le_add_right near ‖initial‖₊
  have product_bound : ‖state * coefficient‖₊ ≤
      (‖initial‖₊ + radius) * coefficient_bound :=
    (nnnorm_mul_le state coefficient).trans (mul_le_mul' state_bound bounded)
  exact_mod_cast product_bound

/-- Continuous bounded coefficients give a genuine lift on any segment
short enough for the displayed radius. No separate field-bound assumption
is needed. -/
theorem right_linear_ode_exists_on_bounded_short_segment
    (tmin tmax : ℝ) (initial_time : Set.Icc tmin tmax)
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (radius coefficient_bound : NNReal)
    (coefficient_continuous : ContinuousOn coefficient (Set.Icc tmin tmax))
    (coefficient_norm_bound : ∀ time ∈ Set.Icc tmin tmax,
      ‖coefficient time‖₊ ≤ coefficient_bound)
    (short : ((‖initial‖₊ + radius) * coefficient_bound) *
      max (tmax - (initial_time : ℝ)) ((initial_time : ℝ) - tmin) ≤ radius) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      ∀ time ∈ Set.Icc tmin tmax,
        HasDerivWithinAt motion (motion time * coefficient time)
          (Set.Icc tmin tmax) time := by
  exact right_linear_ode_exists_on_short_segment tmin tmax initial_time initial coefficient
    radius ((‖initial‖₊ + radius) * coefficient_bound) coefficient_bound
    coefficient_continuous coefficient_norm_bound
    (fun time inside state in_ball =>
      right_linear_field_bound_on_ball initial (coefficient time) radius
        coefficient_bound (coefficient_norm_bound time inside) state in_ball)
    short

/-- A coefficient-dependent time step suffices for local existence
independently of the size of the initial matrix. The Picard radius is chosen
as `‖initial‖ + 1` inside the proof. -/
theorem right_linear_ode_exists_on_uniform_short_segment
    (tmin tmax : ℝ) (initial_time : Set.Icc tmin tmax)
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_bound : NNReal)
    (coefficient_continuous : ContinuousOn coefficient (Set.Icc tmin tmax))
    (coefficient_norm_bound : ∀ time ∈ Set.Icc tmin tmax,
      ‖coefficient time‖₊ ≤ coefficient_bound)
    (short : (coefficient_bound : ℝ) *
      max (tmax - (initial_time : ℝ)) ((initial_time : ℝ) - tmin) ≤ 1 / 2) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      ∀ time ∈ Set.Icc tmin tmax,
        HasDerivWithinAt motion (motion time * coefficient time)
          (Set.Icc tmin tmax) time := by
  let radius : NNReal := ‖initial‖₊ + 1
  apply right_linear_ode_exists_on_bounded_short_segment tmin tmax initial_time
    initial coefficient radius coefficient_bound coefficient_continuous
    coefficient_norm_bound
  dsimp [radius]
  have nonneg : 0 ≤ (‖initial‖₊ : ℝ) := by positivity
  exact_mod_cast show ((‖initial‖₊ : ℝ) + ((‖initial‖₊ : ℝ) + 1)) *
      (coefficient_bound : ℝ) *
      max (tmax - (initial_time : ℝ)) ((initial_time : ℝ) - tmin) ≤
      (‖initial‖₊ : ℝ) + 1 by
    nlinarith [mul_nonneg nonneg
      (sub_nonneg.mpr (by linarith : (1 : ℝ) / 2 - (coefficient_bound : ℝ) *
        max (tmax - (initial_time : ℝ)) ((initial_time : ℝ) - tmin) ≥ 0))]

/-- A coefficient-dependent step works around every point of a compact
segment, with its endpoints clipped to that segment. -/
theorem right_linear_ode_exists_near_time
    (tmin tmax : ℝ) (time : Set.Icc tmin tmax)
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (bound : NNReal) (delta : ℝ) (delta_pos : 0 < delta)
    (step : (bound : ℝ) * delta ≤ 1 / 2)
    (coefficient_continuous : ContinuousOn coefficient (Set.Icc tmin tmax))
    (coefficient_norm_bound : ∀ t ∈ Set.Icc tmin tmax,
      ‖coefficient t‖₊ ≤ bound) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion time = initial ∧
      ∀ t ∈ Set.Icc (max tmin ((time : ℝ) - delta))
          (min tmax ((time : ℝ) + delta)),
        HasDerivWithinAt motion (motion t * coefficient t)
          (Set.Icc (max tmin ((time : ℝ) - delta))
            (min tmax ((time : ℝ) + delta))) t := by
  let left := max tmin ((time : ℝ) - delta)
  let right := min tmax ((time : ℝ) + delta)
  have left_le : left ≤ (time : ℝ) := by
    dsimp [left]
    exact max_le time.property.1 (by linarith)
  have time_le : (time : ℝ) ≤ right := by
    dsimp [right]
    exact le_min time.property.2 (by linarith)
  let initial_time : Set.Icc left right := ⟨(time : ℝ), left_le, time_le⟩
  have subset : Set.Icc left right ⊆ Set.Icc tmin tmax := by
    intro t ht
    exact ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
  have distance : max (right - (time : ℝ)) ((time : ℝ) - left) ≤ delta := by
    apply max_le
    · dsimp [right]
      linarith [min_le_right tmax ((time : ℝ) + delta)]
    · dsimp [left]
      linarith [le_max_right tmin ((time : ℝ) - delta)]
  have short : (bound : ℝ) * max (right - (initial_time : ℝ))
      ((initial_time : ℝ) - left) ≤ 1 / 2 := by
    change (bound : ℝ) * max (right - (time : ℝ)) ((time : ℝ) - left) ≤ 1 / 2
    exact (mul_le_mul_of_nonneg_left distance (by positivity)).trans step
  obtain ⟨motion, initial_eq, equation⟩ :=
    right_linear_ode_exists_on_uniform_short_segment left right initial_time initial
      coefficient bound (coefficient_continuous.mono subset)
      (fun t ht => coefficient_norm_bound t (subset ht)) short
  exact ⟨motion, initial_eq, equation⟩

/-- A single positive time radius works around every time and for every
initial matrix on a compact coefficient-bounded segment. The radius depends
on the coefficient bound, not the state norm. -/
theorem right_linear_ode_exists_with_uniform_local_radius
    (tmin tmax : ℝ)
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (bound : NNReal)
    (coefficient_continuous : ContinuousOn coefficient (Set.Icc tmin tmax))
    (coefficient_norm_bound : ∀ t ∈ Set.Icc tmin tmax,
      ‖coefficient t‖₊ ≤ bound) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (time : Set.Icc tmin tmax)
        (initial : Matrix (Fin dimension) (Fin dimension) ℝ),
        ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
          motion time = initial ∧
          ∀ t ∈ Set.Icc (max tmin ((time : ℝ) - delta))
              (min tmax ((time : ℝ) + delta)),
            HasDerivWithinAt motion (motion t * coefficient t)
              (Set.Icc (max tmin ((time : ℝ) - delta))
                (min tmax ((time : ℝ) + delta))) t := by
  let delta : ℝ := 1 / (2 * (bound : ℝ) + 1)
  have denom_pos : 0 < 2 * (bound : ℝ) + 1 := by positivity
  have delta_pos : 0 < delta := by dsimp [delta]; positivity
  have step : (bound : ℝ) * delta ≤ 1 / 2 := by
    dsimp [delta]
    rw [mul_one_div]
    apply (div_le_iff₀ denom_pos).2
    nlinarith [NNReal.coe_nonneg bound]
  refine ⟨delta, delta_pos, ?_⟩
  intro time initial
  exact right_linear_ode_exists_near_time tmin tmax time initial coefficient
    bound delta delta_pos step coefficient_continuous coefficient_norm_bound

/-- A linear lift cannot grow faster than the Grönwall envelope on a
coefficient-bounded segment. This is the bound needed to continue local
solutions without finite-time escape. -/
theorem right_linear_ode_growth_forward
    (initial final : ℝ)
    (coefficient motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (bound : NNReal)
    (coefficient_bounded : ∀ time ∈ Set.Ico initial final,
      ‖coefficient time‖₊ ≤ bound)
    (motion_continuous : ContinuousOn motion (Set.Icc initial final))
    (motion_equation : ∀ time ∈ Set.Ico initial final,
      HasDerivWithinAt motion (motion time * coefficient time)
        (Set.Ici time) time) :
    ∀ time ∈ Set.Icc initial final,
      ‖motion time‖ ≤ gronwallBound ‖motion initial‖ (bound : ℝ) 0
        (time - initial) := by
  apply norm_le_gronwallBound_of_norm_deriv_right_le motion_continuous
    motion_equation le_rfl
  intro time inside
  have coefficient_norm : ‖coefficient time‖ ≤ (bound : ℝ) := by
    exact_mod_cast coefficient_bounded time inside
  calc
    ‖motion time * coefficient time‖ ≤ ‖motion time‖ * ‖coefficient time‖ :=
      norm_mul_le _ _
    _ ≤ (bound : ℝ) * ‖motion time‖ := by
      nlinarith [norm_nonneg (motion time)]
    _ = (bound : ℝ) * ‖motion time‖ + 0 := by ring

/-- Two Gram histories obeying the same bounded linear evolution agree to
the right of their common initial value. -/
theorem gram_evolution_unique_forward
    (initial final : ℝ)
    (coefficient first second : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (bound : NNReal)
    (coefficient_bounded : ∀ time ∈ Set.Ico initial final,
      ‖(coefficient time).transpose‖₊ + ‖coefficient time‖₊ ≤ bound)
    (first_continuous : ContinuousOn first (Set.Icc initial final))
    (second_continuous : ContinuousOn second (Set.Icc initial final))
    (first_equation : ∀ time ∈ Set.Ico initial final,
      HasDerivWithinAt first
        ((coefficient time).transpose * first time + first time * coefficient time)
        (Set.Ici time) time)
    (second_equation : ∀ time ∈ Set.Ico initial final,
      HasDerivWithinAt second
        ((coefficient time).transpose * second time + second time * coefficient time)
        (Set.Ici time) time)
    (same_initial : first initial = second initial) :
    Set.EqOn first second (Set.Icc initial final) := by
  apply ODE_solution_unique_of_mem_Icc_right
    (v := fun time state =>
      (coefficient time).transpose * state + state * coefficient time)
    (s := fun _ => Set.univ) (K := bound)
    (fun time inside => ((gram_vector_field_lipschitz (coefficient time)).weaken
      (coefficient_bounded time inside)).lipschitzOnWith)
    first_continuous first_equation (fun _ _ => Set.mem_univ _)
    second_continuous second_equation (fun _ _ => Set.mem_univ _) same_initial

/-- The same Gram evolution is unique to the left of the initial value. -/
theorem gram_evolution_unique_backward
    (earlier initial : ℝ)
    (coefficient first second : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (bound : NNReal)
    (coefficient_bounded : ∀ time ∈ Set.Ioc earlier initial,
      ‖(coefficient time).transpose‖₊ + ‖coefficient time‖₊ ≤ bound)
    (first_continuous : ContinuousOn first (Set.Icc earlier initial))
    (second_continuous : ContinuousOn second (Set.Icc earlier initial))
    (first_equation : ∀ time ∈ Set.Ioc earlier initial,
      HasDerivWithinAt first
        ((coefficient time).transpose * first time + first time * coefficient time)
        (Set.Iic time) time)
    (second_equation : ∀ time ∈ Set.Ioc earlier initial,
      HasDerivWithinAt second
        ((coefficient time).transpose * second time + second time * coefficient time)
        (Set.Iic time) time)
    (same_initial : first initial = second initial) :
    Set.EqOn first second (Set.Icc earlier initial) := by
  apply ODE_solution_unique_of_mem_Icc_left
    (v := fun time state =>
      (coefficient time).transpose * state + state * coefficient time)
    (s := fun _ => Set.univ) (K := bound)
    (fun time inside => ((gram_vector_field_lipschitz (coefficient time)).weaken
      (coefficient_bounded time inside)).lipschitzOnWith)
    first_continuous first_equation (fun _ _ => Set.mem_univ _)
    second_continuous second_equation (fun _ _ => Set.mem_univ _) same_initial

/-- Continuity on a compact segment bounds both sides of the Gram vector
field, including the transpose coefficient. -/
theorem gram_coefficient_norm_bounded_on_Icc
    (initial final : ℝ)
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (continuous : ContinuousOn coefficient (Set.Icc initial final)) :
    ∃ bound : NNReal, ∀ time ∈ Set.Icc initial final,
      ‖(coefficient time).transpose‖₊ + ‖coefficient time‖₊ ≤ bound := by
  have trans_continuous : ContinuousOn (fun time => (coefficient time).transpose)
      (Set.Icc initial final) :=
    (Continuous.matrix_transpose continuous_id).comp_continuousOn continuous
  have norms_continuous : ContinuousOn
      (fun time => ‖(coefficient time).transpose‖₊ + ‖coefficient time‖₊)
      (Set.Icc initial final) :=
    (continuous_nnnorm.comp_continuousOn trans_continuous).add
      (continuous_nnnorm.comp_continuousOn continuous)
  obtain ⟨bound, upper⟩ :=
    (isCompact_Icc.bddAbove_image norms_continuous)
  exact ⟨bound, fun time inside => upper (Set.mem_image_of_mem _ inside)⟩

/-- A continuous coefficient gives uniqueness for the Gram equation to the
right of a common initial value. -/
theorem gram_evolution_unique_forward_continuous
    (initial final : ℝ)
    (coefficient first second : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_continuous : ContinuousOn coefficient (Set.Icc initial final))
    (first_continuous : ContinuousOn first (Set.Icc initial final))
    (second_continuous : ContinuousOn second (Set.Icc initial final))
    (first_equation : ∀ time ∈ Set.Ico initial final,
      HasDerivWithinAt first
        ((coefficient time).transpose * first time + first time * coefficient time)
        (Set.Ici time) time)
    (second_equation : ∀ time ∈ Set.Ico initial final,
      HasDerivWithinAt second
        ((coefficient time).transpose * second time + second time * coefficient time)
        (Set.Ici time) time)
    (same_initial : first initial = second initial) :
    Set.EqOn first second (Set.Icc initial final) := by
  obtain ⟨bound, bounded⟩ :=
    gram_coefficient_norm_bounded_on_Icc initial final coefficient coefficient_continuous
  exact gram_evolution_unique_forward initial final coefficient first second bound
    (fun time inside => bounded time (Set.Ico_subset_Icc_self inside))
    first_continuous second_continuous first_equation second_equation same_initial

/-- The same conclusion holds to the left of the initial value. -/
theorem gram_evolution_unique_backward_continuous
    (earlier initial : ℝ)
    (coefficient first second : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_continuous : ContinuousOn coefficient (Set.Icc earlier initial))
    (first_continuous : ContinuousOn first (Set.Icc earlier initial))
    (second_continuous : ContinuousOn second (Set.Icc earlier initial))
    (first_equation : ∀ time ∈ Set.Ioc earlier initial,
      HasDerivWithinAt first
        ((coefficient time).transpose * first time + first time * coefficient time)
        (Set.Iic time) time)
    (second_equation : ∀ time ∈ Set.Ioc earlier initial,
      HasDerivWithinAt second
        ((coefficient time).transpose * second time + second time * coefficient time)
        (Set.Iic time) time)
    (same_initial : first initial = second initial) :
    Set.EqOn first second (Set.Icc earlier initial) := by
  obtain ⟨bound, bounded⟩ :=
    gram_coefficient_norm_bounded_on_Icc earlier initial coefficient coefficient_continuous
  exact gram_evolution_unique_backward earlier initial coefficient first second bound
    (fun time inside => bounded time (Set.Ioc_subset_Icc_self inside))
    first_continuous second_continuous first_equation second_equation same_initial

/-- The Gram product rule only needs the lift equation at the current
time and in the current within-interval filter. -/
theorem lifted_gram_has_derivative_at
    (interval : Set ℝ)
    (position coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (time : ℝ)
    (lift_equation : ∀ row column,
      HasDerivWithinAt (fun t => position t row column)
        ((position time * coefficient time) row column) interval time)
    :
    HasDerivWithinAt (fun t => (position t).transpose * position t)
      ((coefficient time).transpose * ((position time).transpose * position time) +
        ((position time).transpose * position time) * coefficient time)
      interval time := by
  apply hasDerivWithinAt_pi.mpr
  intro row
  apply hasDerivWithinAt_pi.mpr
  intro column
  have entry := gram_entry_derivative_at interval position
    (fun t => position t * coefficient t) time lift_equation row column
  simpa only [gram_lift_derivative_algebra (position time) (coefficient time)] using entry

/-- The matrix-valued Gram derivative of any lifted motion satisfies the
exact linear equation used by the source proof. -/
theorem lifted_gram_has_derivative
    (interval : Set ℝ)
    (position coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (lift_equation : ∀ time ∈ interval, ∀ row column,
      HasDerivWithinAt (fun t => position t row column)
        ((position time * coefficient time) row column) interval time)
    (time : ℝ) (inside : time ∈ interval) :
    HasDerivWithinAt (fun t => (position t).transpose * position t)
      ((coefficient time).transpose * ((position time).transpose * position time) +
        ((position time).transpose * position time) * coefficient time)
      interval time :=
  lifted_gram_has_derivative_at interval position coefficient time
    (lift_equation time inside)

/-- Given a lifted motion and a prescribed Gram history satisfying the
same linear equation, compact-interval uniqueness forces their agreement
to the right of the initial time. -/
theorem lifted_gram_agrees_forward
    (initial final : ℝ)
    (position coefficient gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (position_continuous : ContinuousOn position (Set.Icc initial final))
    (coefficient_continuous : ContinuousOn coefficient (Set.Icc initial final))
    (gram_continuous : ContinuousOn gram (Set.Icc initial final))
    (lift_equation : ∀ time ∈ Set.Ico initial final, ∀ row column,
      HasDerivWithinAt (fun t => position t row column)
        ((position time * coefficient time) row column) (Set.Ici time) time)
    (gram_equation : ∀ time ∈ Set.Ico initial final,
      HasDerivWithinAt gram
        ((coefficient time).transpose * gram time + gram time * coefficient time)
        (Set.Ici time) time)
    (same_initial : (position initial).transpose * position initial = gram initial) :
    Set.EqOn (fun time => (position time).transpose * position time)
      gram (Set.Icc initial final) := by
  have derived_continuous : ContinuousOn
      (fun time => (position time).transpose * position time)
      (Set.Icc initial final) :=
    ((Continuous.matrix_transpose continuous_id).comp_continuousOn
      position_continuous).mul position_continuous
  apply gram_evolution_unique_forward_continuous initial final coefficient
    (fun time => (position time).transpose * position time) gram
    coefficient_continuous derived_continuous gram_continuous
    (fun time inside => lifted_gram_has_derivative_at (Set.Ici time)
      position coefficient time (lift_equation time inside))
    gram_equation same_initial

/-- The Gram agreement also propagates to earlier times. -/
theorem lifted_gram_agrees_backward
    (earlier initial : ℝ)
    (position coefficient gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (position_continuous : ContinuousOn position (Set.Icc earlier initial))
    (coefficient_continuous : ContinuousOn coefficient (Set.Icc earlier initial))
    (gram_continuous : ContinuousOn gram (Set.Icc earlier initial))
    (lift_equation : ∀ time ∈ Set.Ioc earlier initial, ∀ row column,
      HasDerivWithinAt (fun t => position t row column)
        ((position time * coefficient time) row column) (Set.Iic time) time)
    (gram_equation : ∀ time ∈ Set.Ioc earlier initial,
      HasDerivWithinAt gram
        ((coefficient time).transpose * gram time + gram time * coefficient time)
        (Set.Iic time) time)
    (same_initial : (position initial).transpose * position initial = gram initial) :
    Set.EqOn (fun time => (position time).transpose * position time)
      gram (Set.Icc earlier initial) := by
  have derived_continuous : ContinuousOn
      (fun time => (position time).transpose * position time)
      (Set.Icc earlier initial) :=
    ((Continuous.matrix_transpose continuous_id).comp_continuousOn
      position_continuous).mul position_continuous
  apply gram_evolution_unique_backward_continuous earlier initial coefficient
    (fun time => (position time).transpose * position time) gram
    coefficient_continuous derived_continuous gram_continuous
    (fun time inside => lifted_gram_has_derivative_at (Set.Iic time)
      position coefficient time (lift_equation time inside))
    gram_equation same_initial

end Continuance.TidalReconstruction
