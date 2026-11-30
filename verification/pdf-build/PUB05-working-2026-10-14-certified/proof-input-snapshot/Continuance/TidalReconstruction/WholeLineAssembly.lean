import Continuance.TidalReconstruction.CompactOverlap

/-!
# Assembly of compact PUB03 lifts on the real line

Each time receives a compact lift on a closed segment that contains the
prescribed initial time and a full neighborhood of that time. Overlap
uniqueness makes the selected values compatible. The result proves the
whole-line case; the paper also admits intervals with endpoints.
-/

namespace Continuance.TidalReconstruction

open Filter

variable {dimension : ℕ}

/-- A continuous right-linear matrix coefficient admits a differentiable
lift on the entire real line from any prescribed initial matrix. The
construction selects compact lifts and uses overlap uniqueness to make
their point values one global motion. -/
theorem right_linear_ode_exists_global
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_continuous : Continuous coefficient)
    (initial_time : ℝ)
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      ∀ time, HasDerivAt motion (motion time * coefficient time) time := by
  classical
  let lower : ℝ → ℝ := fun time => min initial_time time - 1
  let upper : ℝ → ℝ := fun time => max initial_time time + 1
  have initial_inside : ∀ time,
      initial_time ∈ Set.Icc (lower time) (upper time) := by
    intro time
    dsimp [lower, upper]
    exact ⟨by linarith [min_le_left initial_time time],
      by linarith [le_max_left initial_time time]⟩
  have target_inside : ∀ time,
      time ∈ Set.Icc (lower time) (upper time) := by
    intro time
    dsimp [lower, upper]
    exact ⟨by linarith [min_le_right initial_time time],
      by linarith [le_max_right initial_time time]⟩
  have lower_lt : ∀ time, lower time < time := by
    intro time
    dsimp [lower]
    linarith [min_le_right initial_time time]
  have upper_gt : ∀ time, time < upper time := by
    intro time
    dsimp [upper]
    linarith [le_max_right initial_time time]
  have compact_exists : ∀ time,
      ∃ localMotion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
        localMotion initial_time = initial ∧
        ContinuousOn localMotion (Set.Icc (lower time) (upper time)) ∧
        ∀ s ∈ Set.Icc (lower time) (upper time),
          HasDerivWithinAt localMotion (localMotion s * coefficient s)
            (Set.Icc (lower time) (upper time)) s := by
    intro time
    have continuous_segment : ContinuousOn coefficient
        (Set.Icc (lower time) (upper time)) :=
      coefficient_continuous.continuousOn
    obtain ⟨bound, bounded⟩ := coefficient_norm_bounded_on_Icc
      (lower time) (upper time) coefficient continuous_segment
    exact right_linear_ode_exists_on_compact_segment
      (lower time) (upper time) ⟨initial_time, initial_inside time⟩
      coefficient bound continuous_segment bounded initial
  let localMotion : ℝ → ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
    fun time => Classical.choose (compact_exists time)
  have local_spec : ∀ time,
      localMotion time initial_time = initial ∧
      ContinuousOn (localMotion time) (Set.Icc (lower time) (upper time)) ∧
      ∀ s ∈ Set.Icc (lower time) (upper time),
        HasDerivWithinAt (localMotion time)
          (localMotion time s * coefficient s)
          (Set.Icc (lower time) (upper time)) s := by
    intro time
    exact Classical.choose_spec (compact_exists time)
  let motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
    fun time => localMotion time time
  have agrees_local : ∀ time s,
      s ∈ Set.Icc (lower time) (upper time) →
      motion s = localMotion time s := by
    intro time s inside
    have overlap := right_linear_ode_agrees_on_compact_overlap
      (lower s) (upper s) (lower time) (upper time) initial_time
      (initial_inside s) (initial_inside time)
      coefficient (localMotion s) (localMotion time)
      coefficient_continuous.continuousOn
      (local_spec s).2.1 (local_spec time).2.1
      (local_spec s).2.2 (local_spec time).2.2
      ((local_spec s).1.trans (local_spec time).1.symm)
    have both : s ∈ Set.Icc
        (max (lower s) (lower time)) (min (upper s) (upper time)) :=
      ⟨max_le (target_inside s).1 inside.1,
        le_min (target_inside s).2 inside.2⟩
    exact overlap both
  have initial_eq : motion initial_time = initial := by
    exact (local_spec initial_time).1
  refine ⟨motion, initial_eq, ?_⟩
  intro time
  have center : time ∈ Set.Ioo (lower time) (upper time) :=
    ⟨lower_lt time, upper_gt time⟩
  have local_derivative :=
    (local_spec time).2.2 time (target_inside time)
  apply hasDerivAt_pi.mpr
  intro row
  apply hasDerivAt_pi.mpr
  intro column
  have entry := (hasDerivWithinAt_pi.mp
    ((hasDerivWithinAt_pi.mp local_derivative) row)) column
  have entry_at := entry.hasDerivAt (Icc_mem_nhds center.1 center.2)
  have same_eventually : (fun s => motion s row column) =ᶠ[nhds time]
      (fun s => localMotion time s row column) := by
    filter_upwards [Ioo_mem_nhds center.1 center.2] with s hs
    rw [agrees_local time s (Set.Ioo_subset_Icc_self hs)]
  have result := entry_at.congr_of_eventuallyEq same_eventually
  simpa only [motion] using result

/-- Existence and uniqueness of the right-linear matrix lift on all real
times, under a globally continuous coefficient. -/
theorem right_linear_ode_exists_unique_global
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_continuous : Continuous coefficient)
    (initial_time : ℝ)
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ) :
    ∃! motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      ∀ time, HasDerivAt motion (motion time * coefficient time) time := by
  obtain ⟨motion, initial_eq, equation⟩ :=
    right_linear_ode_exists_global coefficient coefficient_continuous
      initial_time initial
  refine ⟨motion, ⟨initial_eq, equation⟩, ?_⟩
  intro other other_spec
  exact (right_linear_ode_unique_global initial_time coefficient other motion
    coefficient_continuous other_spec.2 equation
    (other_spec.1.trans initial_eq.symm))

/-- If the positive-Gram shape data are continuous on the whole real
line, their forced coefficient admits a global matrix lift from any
initial matrix. This whole-line case does not yet cover every manuscript
interval or the source-C² derivative convention. -/
theorem shape_lift_exists_global_of_posDef
    (gram shapeDerivative : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_continuous : Continuous gram)
    (derivative_continuous : Continuous shapeDerivative)
    (gram_positive : ∀ time, (gram time).PosDef)
    (initial_time : ℝ)
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      ∀ time, HasDerivAt motion
        (motion time * shapeLiftCoefficient (gram time)⁻¹
          (shapeDerivative time) skew) time := by
  have coefficient_continuous : Continuous
      (fun time => shapeLiftCoefficient (gram time)⁻¹
        (shapeDerivative time) skew) := by
    apply continuousOn_univ.mp
    exact shape_lift_coefficient_continuousOn_of_posDef Set.univ
      gram shapeDerivative skew
      gram_continuous.continuousOn derivative_continuous.continuousOn
      (fun time _ => gram_positive time)
  exact right_linear_ode_exists_global _ coefficient_continuous
    initial_time initial

end Continuance.TidalReconstruction
