import Continuance.TidalReconstruction.InverseODE

/-!
# Reverse-time growth for the PUB03 matrix lift

Time reversal is proved entry by entry. This keeps the derivative in the
same default matrix topology as the original ODE hypothesis, while the
growth theorem uses the operator norm for its estimate.
-/

namespace Continuance.TidalReconstruction

variable {dimension : ℕ}

/-- Reflect a left derivative of a real matrix about time zero. The
entrywise proof avoids changing the matrix topology in the chain rule. -/
theorem matrix_hasDerivWithinAt_time_reverse
    (motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (time : ℝ)
    (derivative : Matrix (Fin dimension) (Fin dimension) ℝ)
    (h : HasDerivWithinAt motion derivative (Set.Iic time) time) :
    HasDerivWithinAt (fun s => motion (-s)) (-derivative)
      (Set.Ici (-time)) (-time) := by
  have neg_deriv : HasDerivWithinAt (fun s : ℝ => -s) (-1)
      (Set.Ici (-time)) (-time) :=
    (hasDerivAt_id (-time)).neg.hasDerivWithinAt
  have maps : Set.MapsTo (fun s : ℝ => -s)
      (Set.Ici (-time)) (Set.Iic time) := by
    intro s hs
    simpa only [neg_neg] using
      (Set.mem_Iic.mpr (neg_le_neg (Set.mem_Ici.mp hs)))
  apply hasDerivWithinAt_pi.mpr
  intro row
  apply hasDerivWithinAt_pi.mpr
  intro column
  have entry : HasDerivWithinAt (fun s => motion s row column)
      (derivative row column) (Set.Iic time) time :=
    (hasDerivWithinAt_pi.mp ((hasDerivWithinAt_pi.mp h) row)) column
  have entry_at : HasDerivWithinAt (fun s => motion s row column)
      (derivative row column) (Set.Iic time) (- -time) := by
    simpa using entry
  have reverse := entry_at.scomp (-time) neg_deriv maps
  simpa only [Function.comp_def, neg_neg, neg_one_smul, Matrix.neg_apply] using reverse

open scoped Matrix.Norms.Operator

/-- An existing lift cannot blow up when followed backward across a
coefficient-bounded compact interval. -/
theorem right_linear_ode_growth_backward
    (earlier initial : ℝ)
    (coefficient motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (bound : NNReal)
    (coefficient_bounded : ∀ time ∈ Set.Ioc earlier initial,
      ‖coefficient time‖₊ ≤ bound)
    (motion_continuous : ContinuousOn motion (Set.Icc earlier initial))
    (motion_equation : ∀ time ∈ Set.Ioc earlier initial,
      HasDerivWithinAt motion (motion time * coefficient time)
        (Set.Iic time) time) :
    ∀ time ∈ Set.Icc earlier initial,
      ‖motion time‖ ≤ gronwallBound ‖motion initial‖ (bound : ℝ) 0
        (initial - time) := by
  let reflectedMotion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
    fun time => motion (-time)
  let reflectedCoefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
    fun time => -(coefficient (-time))
  have reflected_continuous : ContinuousOn reflectedMotion
      (Set.Icc (-initial) (-earlier)) := by
    apply motion_continuous.comp (continuous_neg.continuousOn)
    intro time inside
    exact Set.mem_Icc.mpr ⟨by linarith [inside.2], by linarith [inside.1]⟩
  have reflected_bounded : ∀ time ∈ Set.Ico (-initial) (-earlier),
      ‖reflectedCoefficient time‖₊ ≤ bound := by
    intro time inside
    have old_time : -time ∈ Set.Ioc earlier initial := by
      exact Set.mem_Ioc.mpr ⟨by linarith [inside.2], by linarith [inside.1]⟩
    simpa [reflectedCoefficient] using coefficient_bounded (-time) old_time
  have reflected_equation : ∀ time ∈ Set.Ico (-initial) (-earlier),
      HasDerivWithinAt reflectedMotion
        (reflectedMotion time * reflectedCoefficient time)
        (Set.Ici time) time := by
    intro time inside
    have old_time : -time ∈ Set.Ioc earlier initial := by
      exact Set.mem_Ioc.mpr ⟨by linarith [inside.2], by linarith [inside.1]⟩
    have reversed := matrix_hasDerivWithinAt_time_reverse motion (-time)
      (motion (-time) * coefficient (-time)) (motion_equation (-time) old_time)
    simpa [reflectedMotion, reflectedCoefficient, Matrix.mul_neg] using reversed
  have forward := right_linear_ode_growth_forward (-initial) (-earlier)
    reflectedCoefficient reflectedMotion bound reflected_bounded
    reflected_continuous reflected_equation
  intro time inside
  have reflected_inside : -time ∈ Set.Icc (-initial) (-earlier) :=
    Set.mem_Icc.mpr ⟨by linarith [inside.2], by linarith [inside.1]⟩
  simpa only [reflectedMotion, neg_neg, sub_eq_add_neg, add_comm] using
    forward (-time) reflected_inside

/-- A single compact coefficient bound controls an existing lift on both
sides of its initial time. -/
theorem right_linear_ode_growth_two_sided
    (earlier initial final : ℝ) (earlier_le : earlier ≤ initial)
    (initial_le : initial ≤ final)
    (coefficient motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (bound : NNReal)
    (coefficient_bounded : ∀ time ∈ Set.Icc earlier final,
      ‖coefficient time‖₊ ≤ bound)
    (motion_continuous : ContinuousOn motion (Set.Icc earlier final))
    (motion_equation_forward : ∀ time ∈ Set.Ico initial final,
      HasDerivWithinAt motion (motion time * coefficient time)
        (Set.Ici time) time)
    (motion_equation_backward : ∀ time ∈ Set.Ioc earlier initial,
      HasDerivWithinAt motion (motion time * coefficient time)
        (Set.Iic time) time) :
    ∀ time ∈ Set.Icc earlier final,
      ‖motion time‖ ≤ gronwallBound ‖motion initial‖ (bound : ℝ) 0
        |time - initial| := by
  have forward := right_linear_ode_growth_forward initial final coefficient motion bound
    (fun time inside => coefficient_bounded time
      ⟨earlier_le.trans inside.1, inside.2.le⟩)
    (motion_continuous.mono (fun time inside =>
      ⟨earlier_le.trans inside.1, inside.2⟩))
    motion_equation_forward
  have backward := right_linear_ode_growth_backward earlier initial coefficient motion bound
    (fun time inside => coefficient_bounded time
      ⟨inside.1.le, inside.2.trans initial_le⟩)
    (motion_continuous.mono (fun time inside =>
      ⟨inside.1, inside.2.trans initial_le⟩))
    motion_equation_backward
  intro time inside
  rcases le_total time initial with left | right
  · have earlier_inside : time ∈ Set.Icc earlier initial := ⟨inside.1, left⟩
    have distance : |time - initial| = initial - time := by
      rw [abs_of_nonpos (sub_nonpos.mpr left)]
      ring
    rw [distance]
    exact backward time earlier_inside
  · have later_inside : time ∈ Set.Icc initial final := ⟨right, inside.2⟩
    rw [abs_of_nonneg (sub_nonneg.mpr right)]
    exact forward time later_inside

/-- Positive shape data supply the compact coefficient bound needed for
two-sided growth of any existing compatible lift. -/
theorem shape_lift_growth_two_sided_of_posDef
    (earlier initial final : ℝ) (earlier_le : earlier ≤ initial)
    (initial_le : initial ≤ final)
    (gram shapeDerivative motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_continuous : ContinuousOn gram (Set.Icc earlier final))
    (derivative_continuous : ContinuousOn shapeDerivative (Set.Icc earlier final))
    (gram_positive : ∀ time ∈ Set.Icc earlier final, (gram time).PosDef)
    (motion_continuous : ContinuousOn motion (Set.Icc earlier final))
    (motion_equation_forward : ∀ time ∈ Set.Ico initial final,
      HasDerivWithinAt motion
        (motion time * shapeLiftCoefficient (gram time)⁻¹
          (shapeDerivative time) skew) (Set.Ici time) time)
    (motion_equation_backward : ∀ time ∈ Set.Ioc earlier initial,
      HasDerivWithinAt motion
        (motion time * shapeLiftCoefficient (gram time)⁻¹
          (shapeDerivative time) skew) (Set.Iic time) time) :
    ∃ bound : NNReal, ∀ time ∈ Set.Icc earlier final,
      ‖motion time‖ ≤ gronwallBound ‖motion initial‖ (bound : ℝ) 0
        |time - initial| := by
  obtain ⟨bound, bounded⟩ :=
    shape_lift_coefficient_bounded_on_Icc_of_posDef earlier final
      gram shapeDerivative skew gram_continuous derivative_continuous gram_positive
  exact ⟨bound, right_linear_ode_growth_two_sided earlier initial final
    earlier_le initial_le _ motion bound bounded motion_continuous
    motion_equation_forward motion_equation_backward⟩

/-- On a compact segment with positive continuous shape data, one local
time radius works for every starting time and every initial matrix. -/
theorem shape_lift_exists_with_uniform_local_radius_of_posDef
    (tmin tmax : ℝ)
    (gram shapeDerivative : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_continuous : ContinuousOn gram (Set.Icc tmin tmax))
    (derivative_continuous : ContinuousOn shapeDerivative (Set.Icc tmin tmax))
    (gram_positive : ∀ time ∈ Set.Icc tmin tmax, (gram time).PosDef) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (time : Set.Icc tmin tmax)
        (initial : Matrix (Fin dimension) (Fin dimension) ℝ),
        ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
          motion time = initial ∧
          ∀ t ∈ Set.Icc (max tmin ((time : ℝ) - delta))
              (min tmax ((time : ℝ) + delta)),
            HasDerivWithinAt motion
              (motion t * shapeLiftCoefficient (gram t)⁻¹
                (shapeDerivative t) skew)
              (Set.Icc (max tmin ((time : ℝ) - delta))
                (min tmax ((time : ℝ) + delta))) t := by
  obtain ⟨bound, bounded⟩ :=
    shape_lift_coefficient_bounded_on_Icc_of_posDef tmin tmax
      gram shapeDerivative skew gram_continuous derivative_continuous gram_positive
  exact right_linear_ode_exists_with_uniform_local_radius tmin tmax _ bound
    (shape_lift_coefficient_continuousOn_of_posDef (Set.Icc tmin tmax)
      gram shapeDerivative skew gram_continuous derivative_continuous gram_positive)
    bounded

end Continuance.TidalReconstruction
