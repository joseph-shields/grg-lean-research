import Continuance.TidalReconstruction.WholeLineAssembly
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Assembly of PUB03 compact lifts on an interval

A local compact cover is enough to assemble the checked compact lifts
into one motion on a time set. Each compact neighborhood contains the
prescribed initial time. The neighborhood condition is relative to the
time set, so a one-sided compact neighborhood can serve an included
endpoint. Deriving this cover from the manuscript's interval convention
is a separate source-binding step.
-/

namespace Continuance.TidalReconstruction

open Filter

variable {dimension : ℕ}

/-- Assemble compact matrix lifts over a time set with a compatible
compact neighborhood around each included time. The coefficient is
continuous on that set. -/
theorem right_linear_ode_exists_on_interval_of_compact_cover
    (interval : Set ℝ)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_continuous : ContinuousOn coefficient interval)
    (compact_cover : ∀ time : interval,
      ∃ bounds : ℝ × ℝ,
        initial_time ∈ Set.Icc bounds.1 bounds.2 ∧
        (time : ℝ) ∈ Set.Icc bounds.1 bounds.2 ∧
        Set.Icc bounds.1 bounds.2 ⊆ interval ∧
        Set.Icc bounds.1 bounds.2 ∈ nhdsWithin (time : ℝ) interval)
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      ∀ time ∈ interval,
        HasDerivWithinAt motion (motion time * coefficient time)
          interval time := by
  classical
  let bounds : interval → ℝ × ℝ := fun time => Classical.choose (compact_cover time)
  have bounds_spec : ∀ time : interval,
      initial_time ∈ Set.Icc (bounds time).1 (bounds time).2 ∧
      (time : ℝ) ∈ Set.Icc (bounds time).1 (bounds time).2 ∧
      Set.Icc (bounds time).1 (bounds time).2 ⊆ interval ∧
      Set.Icc (bounds time).1 (bounds time).2 ∈
        nhdsWithin (time : ℝ) interval := by
    intro time
    exact Classical.choose_spec (compact_cover time)
  have compact_exists : ∀ time : interval,
      ∃ localMotion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
        localMotion initial_time = initial ∧
        ContinuousOn localMotion (Set.Icc (bounds time).1 (bounds time).2) ∧
        ∀ s ∈ Set.Icc (bounds time).1 (bounds time).2,
          HasDerivWithinAt localMotion (localMotion s * coefficient s)
            (Set.Icc (bounds time).1 (bounds time).2) s := by
    intro time
    have continuous_segment : ContinuousOn coefficient
        (Set.Icc (bounds time).1 (bounds time).2) :=
      coefficient_continuous.mono (bounds_spec time).2.2.1
    obtain ⟨bound, bounded⟩ := coefficient_norm_bounded_on_Icc
      (bounds time).1 (bounds time).2 coefficient continuous_segment
    exact right_linear_ode_exists_on_compact_segment
      (bounds time).1 (bounds time).2
      ⟨initial_time, (bounds_spec time).1⟩ coefficient bound
      continuous_segment bounded initial
  let localMotion : interval → ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
    fun time => Classical.choose (compact_exists time)
  have local_spec : ∀ time : interval,
      localMotion time initial_time = initial ∧
      ContinuousOn (localMotion time)
        (Set.Icc (bounds time).1 (bounds time).2) ∧
      ∀ s ∈ Set.Icc (bounds time).1 (bounds time).2,
        HasDerivWithinAt (localMotion time)
          (localMotion time s * coefficient s)
          (Set.Icc (bounds time).1 (bounds time).2) s := by
    intro time
    exact Classical.choose_spec (compact_exists time)
  let motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
    fun time => if h : time ∈ interval then localMotion ⟨time, h⟩ time else initial
  have motion_inside (time : interval) :
      motion time = localMotion time time := by
    simp [motion, time.property]
  have agrees_local : ∀ (time : interval) (s : ℝ),
      s ∈ Set.Icc (bounds time).1 (bounds time).2 →
      motion s = localMotion time s := by
    intro time s inside
    have s_in_interval : s ∈ interval := (bounds_spec time).2.2.1 inside
    let s_sub : interval := ⟨s, s_in_interval⟩
    have overlap := right_linear_ode_agrees_on_compact_overlap
      (bounds s_sub).1 (bounds s_sub).2
      (bounds time).1 (bounds time).2 initial_time
      (bounds_spec s_sub).1 (bounds_spec time).1
      coefficient (localMotion s_sub) (localMotion time)
      (coefficient_continuous.mono (bounds_spec s_sub).2.2.1)
      (local_spec s_sub).2.1 (local_spec time).2.1
      (local_spec s_sub).2.2 (local_spec time).2.2
      ((local_spec s_sub).1.trans (local_spec time).1.symm)
    have both : s ∈ Set.Icc
        (max (bounds s_sub).1 (bounds time).1)
        (min (bounds s_sub).2 (bounds time).2) :=
      ⟨max_le (bounds_spec s_sub).2.1.1 inside.1,
        le_min (bounds_spec s_sub).2.1.2 inside.2⟩
    calc
      motion s = localMotion s_sub s := by simp [motion, s_in_interval, s_sub]
      _ = localMotion time s := overlap both
  have initial_eq : motion initial_time = initial := by
    rw [motion_inside ⟨initial_time, initial_inside⟩]
    exact (local_spec ⟨initial_time, initial_inside⟩).1
  refine ⟨motion, initial_eq, ?_⟩
  intro time inside
  let selected : interval := ⟨time, inside⟩
  have selected_derivative :=
    (local_spec selected).2.2 time (bounds_spec selected).2.1
  apply hasDerivWithinAt_pi.mpr
  intro row
  apply hasDerivWithinAt_pi.mpr
  intro column
  have entry := (hasDerivWithinAt_pi.mp
    ((hasDerivWithinAt_pi.mp selected_derivative) row)) column
  have entry_agrees : ∀ s ∈ Set.Icc (bounds selected).1 (bounds selected).2,
      motion s row column = localMotion selected s row column := by
    intro s hs
    rw [agrees_local selected s hs]
  have restricted := entry.congr_of_mem entry_agrees
    (bounds_spec selected).2.1
  have interval_derivative := restricted.mono_of_mem_nhdsWithin
    (bounds_spec selected).2.2.2
  have at_time : motion time = localMotion selected time :=
    motion_inside selected
  rw [at_time]
  exact interval_derivative

/-- Every order-connected time set has the local compact cover used by
the assembly theorem. The chosen compact interval contains the initial
time and a relative neighborhood of the target. This includes included
endpoints and singleton intervals. -/
theorem ordConnected_compact_cover
    (interval : Set ℝ) (interval_connected : Set.OrdConnected interval)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval) :
    ∀ time : interval,
      ∃ bounds : ℝ × ℝ,
        initial_time ∈ Set.Icc bounds.1 bounds.2 ∧
        (time : ℝ) ∈ Set.Icc bounds.1 bounds.2 ∧
        Set.Icc bounds.1 bounds.2 ⊆ interval ∧
        Set.Icc bounds.1 bounds.2 ∈
          nhdsWithin (time : ℝ) interval := by
  let _ : Set.OrdConnected interval := interval_connected
  intro time
  by_cases has_left : ∃ left ∈ interval, left < (time : ℝ)
  · obtain ⟨left, left_inside, left_lt⟩ := has_left
    by_cases has_right : ∃ right ∈ interval, (time : ℝ) < right
    · obtain ⟨right, right_inside, right_gt⟩ := has_right
      let lo := min initial_time left
      let hi := max initial_time right
      have lo_inside : lo ∈ interval :=
        min_rec' (· ∈ interval) initial_inside left_inside
      have hi_inside : hi ∈ interval :=
        max_rec' (· ∈ interval) initial_inside right_inside
      have lo_lt : lo < (time : ℝ) :=
        (min_le_right initial_time left).trans_lt left_lt
      have hi_gt : (time : ℝ) < hi :=
        right_gt.trans_le (le_max_right initial_time right)
      refine ⟨(lo, hi),
        ⟨min_le_left _ _, le_max_left _ _⟩,
        ⟨lo_lt.le, hi_gt.le⟩,
        Set.Icc_subset interval lo_inside hi_inside, ?_⟩
      exact nhdsWithin_le_nhds (Icc_mem_nhds lo_lt hi_gt)
    · have no_right : ∀ s ∈ interval, s ≤ (time : ℝ) := by
        intro s hs
        by_contra h
        exact has_right ⟨s, hs, lt_of_not_ge h⟩
      let lo := min initial_time left
      have lo_inside : lo ∈ interval :=
        min_rec' (· ∈ interval) initial_inside left_inside
      have lo_lt : lo < (time : ℝ) :=
        (min_le_right initial_time left).trans_lt left_lt
      refine ⟨(lo, time),
        ⟨min_le_left _ _, no_right initial_time initial_inside⟩,
        ⟨lo_lt.le, le_refl _⟩,
        Set.Icc_subset interval lo_inside time.property, ?_⟩
      apply mem_of_superset
        (inter_mem
          (nhdsWithin_le_nhds (Ioi_mem_nhds lo_lt))
          self_mem_nhdsWithin)
      intro s hs
      exact ⟨hs.1.le, no_right s hs.2⟩
  · have no_left : ∀ s ∈ interval, (time : ℝ) ≤ s := by
      intro s hs
      by_contra h
      exact has_left ⟨s, hs, lt_of_not_ge h⟩
    by_cases has_right : ∃ right ∈ interval, (time : ℝ) < right
    · obtain ⟨right, right_inside, right_gt⟩ := has_right
      let hi := max initial_time right
      have hi_inside : hi ∈ interval :=
        max_rec' (· ∈ interval) initial_inside right_inside
      have hi_gt : (time : ℝ) < hi :=
        right_gt.trans_le (le_max_right initial_time right)
      refine ⟨(time, hi),
        ⟨no_left initial_time initial_inside, le_max_left _ _⟩,
        ⟨le_refl _, hi_gt.le⟩,
        Set.Icc_subset interval time.property hi_inside, ?_⟩
      apply mem_of_superset
        (inter_mem
          (nhdsWithin_le_nhds (Iio_mem_nhds hi_gt))
          self_mem_nhdsWithin)
      intro s hs
      exact ⟨no_left s hs.2, hs.1.le⟩
    · have no_right : ∀ s ∈ interval, s ≤ (time : ℝ) := by
        intro s hs
        by_contra h
        exact has_right ⟨s, hs, lt_of_not_ge h⟩
      have initial_eq : initial_time = (time : ℝ) :=
        le_antisymm (no_right initial_time initial_inside)
          (no_left initial_time initial_inside)
      refine ⟨(time, time),
        ⟨initial_eq.ge, initial_eq.le⟩,
        ⟨le_refl _, le_refl _⟩,
        Set.Icc_subset interval time.property time.property, ?_⟩
      apply mem_of_superset self_mem_nhdsWithin
      intro s hs
      exact ⟨no_left s hs, no_right s hs⟩

/-- The same compact-cover assembly applies to the forced coefficient
from continuous positive-definite Gram data and continuous shape
derivative. The source-C² and interval-cover bridges remain explicit. -/
theorem shape_lift_exists_on_interval_of_compact_cover_of_posDef
    (interval : Set ℝ)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram shapeDerivative : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_continuous : ContinuousOn gram interval)
    (derivative_continuous : ContinuousOn shapeDerivative interval)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (compact_cover : ∀ time : interval,
      ∃ bounds : ℝ × ℝ,
        initial_time ∈ Set.Icc bounds.1 bounds.2 ∧
        (time : ℝ) ∈ Set.Icc bounds.1 bounds.2 ∧
        Set.Icc bounds.1 bounds.2 ⊆ interval ∧
        Set.Icc bounds.1 bounds.2 ∈ nhdsWithin (time : ℝ) interval)
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      ∀ time ∈ interval,
        HasDerivWithinAt motion
          (motion time * shapeLiftCoefficient (gram time)⁻¹
            (shapeDerivative time) skew) interval time := by
  exact right_linear_ode_exists_on_interval_of_compact_cover interval
    initial_time initial_inside
    (fun time => shapeLiftCoefficient (gram time)⁻¹
      (shapeDerivative time) skew)
    (shape_lift_coefficient_continuousOn_of_posDef interval
      gram shapeDerivative skew gram_continuous derivative_continuous
      gram_positive)
    compact_cover initial

/-- Every order-connected real time set admits a global within-interval
right-linear matrix lift from any initial time in the set. Included
endpoints receive their one-sided within-interval derivatives. -/
theorem right_linear_ode_exists_on_ordConnected
    (interval : Set ℝ) (interval_connected : Set.OrdConnected interval)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_continuous : ContinuousOn coefficient interval)
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      ∀ time ∈ interval,
        HasDerivWithinAt motion (motion time * coefficient time)
          interval time := by
  exact right_linear_ode_exists_on_interval_of_compact_cover interval
    initial_time initial_inside coefficient coefficient_continuous
    (ordConnected_compact_cover interval interval_connected initial_time
      initial_inside) initial

/-- Open bounded intervals are order-connected, so the general assembly
theorem gives their lift directly. -/
theorem right_linear_ode_exists_on_Ioo
    (first last : ℝ) (initial_time : Set.Ioo first last)
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_continuous : ContinuousOn coefficient (Set.Ioo first last))
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      ∀ time ∈ Set.Ioo first last,
        HasDerivWithinAt motion (motion time * coefficient time)
          (Set.Ioo first last) time :=
  right_linear_ode_exists_on_ordConnected _ inferInstance
    initial_time initial_time.property coefficient coefficient_continuous initial

/-- A bounded interval with only its right endpoint included. -/
theorem right_linear_ode_exists_on_Ioc
    (first last : ℝ) (initial_time : Set.Ioc first last)
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_continuous : ContinuousOn coefficient (Set.Ioc first last))
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      ∀ time ∈ Set.Ioc first last,
        HasDerivWithinAt motion (motion time * coefficient time)
          (Set.Ioc first last) time :=
  right_linear_ode_exists_on_ordConnected _ inferInstance
    initial_time initial_time.property coefficient coefficient_continuous initial

/-- A bounded interval with only its left endpoint included. -/
theorem right_linear_ode_exists_on_Ico
    (first last : ℝ) (initial_time : Set.Ico first last)
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_continuous : ContinuousOn coefficient (Set.Ico first last))
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      ∀ time ∈ Set.Ico first last,
        HasDerivWithinAt motion (motion time * coefficient time)
          (Set.Ico first last) time :=
  right_linear_ode_exists_on_ordConnected _ inferInstance
    initial_time initial_time.property coefficient coefficient_continuous initial

/-- An open right ray. -/
theorem right_linear_ode_exists_on_Ioi
    (first : ℝ) (initial_time : Set.Ioi first)
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_continuous : ContinuousOn coefficient (Set.Ioi first))
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      ∀ time ∈ Set.Ioi first,
        HasDerivWithinAt motion (motion time * coefficient time)
          (Set.Ioi first) time :=
  right_linear_ode_exists_on_ordConnected _ inferInstance
    initial_time initial_time.property coefficient coefficient_continuous initial

/-- An open left ray. -/
theorem right_linear_ode_exists_on_Iio
    (last : ℝ) (initial_time : Set.Iio last)
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_continuous : ContinuousOn coefficient (Set.Iio last))
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      ∀ time ∈ Set.Iio last,
        HasDerivWithinAt motion (motion time * coefficient time)
          (Set.Iio last) time :=
  right_linear_ode_exists_on_ordConnected _ inferInstance
    initial_time initial_time.property coefficient coefficient_continuous initial

/-- A right ray with its finite endpoint included. -/
theorem right_linear_ode_exists_on_Ici
    (first : ℝ) (initial_time : Set.Ici first)
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_continuous : ContinuousOn coefficient (Set.Ici first))
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      ∀ time ∈ Set.Ici first,
        HasDerivWithinAt motion (motion time * coefficient time)
          (Set.Ici first) time :=
  right_linear_ode_exists_on_ordConnected _ inferInstance
    initial_time initial_time.property coefficient coefficient_continuous initial

/-- A left ray with its finite endpoint included. -/
theorem right_linear_ode_exists_on_Iic
    (last : ℝ) (initial_time : Set.Iic last)
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_continuous : ContinuousOn coefficient (Set.Iic last))
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      ∀ time ∈ Set.Iic last,
        HasDerivWithinAt motion (motion time * coefficient time)
          (Set.Iic last) time :=
  right_linear_ode_exists_on_ordConnected _ inferInstance
    initial_time initial_time.property coefficient coefficient_continuous initial

/-- Two lifts on an order-connected interval with the same initial
matrix and the same within-interval ODE agree at every included time.
Each target is compared on the compact segment joining it to the
initial time. -/
theorem right_linear_ode_unique_on_ordConnected
    (interval : Set ℝ) (interval_connected : Set.OrdConnected interval)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (coefficient first second : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_continuous : ContinuousOn coefficient interval)
    (first_equation : ∀ time ∈ interval,
      HasDerivWithinAt first (first time * coefficient time)
        interval time)
    (second_equation : ∀ time ∈ interval,
      HasDerivWithinAt second (second time * coefficient time)
        interval time)
    (same_initial : first initial_time = second initial_time) :
    Set.EqOn first second interval := by
  let _ : Set.OrdConnected interval := interval_connected
  intro time inside
  let lower := min initial_time time
  let upper := max initial_time time
  have lower_inside : lower ∈ interval :=
    min_rec' (· ∈ interval) initial_inside inside
  have upper_inside : upper ∈ interval :=
    max_rec' (· ∈ interval) initial_inside inside
  have subset : Set.Icc lower upper ⊆ interval :=
    Set.Icc_subset interval lower_inside upper_inside
  have initial_segment : initial_time ∈ Set.Icc lower upper :=
    ⟨min_le_left _ _, le_max_left _ _⟩
  have target_segment : time ∈ Set.Icc lower upper :=
    ⟨min_le_right _ _, le_max_right _ _⟩
  have first_restricted : ∀ s ∈ Set.Icc lower upper,
      HasDerivWithinAt first (first s * coefficient s)
        (Set.Icc lower upper) s := by
    intro s hs
    exact matrix_hasDerivWithinAt_mono first
      (first s * coefficient s) interval (Set.Icc lower upper) s
      (first_equation s (subset hs)) subset
  have second_restricted : ∀ s ∈ Set.Icc lower upper,
      HasDerivWithinAt second (second s * coefficient s)
        (Set.Icc lower upper) s := by
    intro s hs
    exact matrix_hasDerivWithinAt_mono second
      (second s * coefficient s) interval (Set.Icc lower upper) s
      (second_equation s (subset hs)) subset
  have equal_segment := right_linear_ode_unique_on_compact_segment
    lower upper ⟨initial_time, initial_segment⟩
    coefficient first second (coefficient_continuous.mono subset)
    (right_linear_ode_continuous_on_Icc lower upper coefficient first
      first_restricted)
    (right_linear_ode_continuous_on_Icc lower upper coefficient second
      second_restricted)
    first_restricted second_restricted same_initial
  exact equal_segment target_segment

/-- Continuous positive-definite Gram data and continuous shape
derivative admit the forced first-order lift throughout any
order-connected real interval. The C², Gram-agreement, prescribed-skew
and tidal conclusions of the paper remain separate. -/
theorem shape_lift_exists_on_ordConnected_of_posDef
    (interval : Set ℝ) (interval_connected : Set.OrdConnected interval)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram shapeDerivative : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_continuous : ContinuousOn gram interval)
    (derivative_continuous : ContinuousOn shapeDerivative interval)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      ∀ time ∈ interval,
        HasDerivWithinAt motion
          (motion time * shapeLiftCoefficient (gram time)⁻¹
            (shapeDerivative time) skew) interval time := by
  exact shape_lift_exists_on_interval_of_compact_cover_of_posDef
    interval initial_time initial_inside gram shapeDerivative skew
    gram_continuous derivative_continuous gram_positive
    (ordConnected_compact_cover interval interval_connected initial_time
      initial_inside) initial

/-- The forced positive-Gram lift is unique among motions satisfying the
same within-interval first-order equation and initial value. -/
theorem shape_lift_unique_on_ordConnected_of_posDef
    (interval : Set ℝ) (interval_connected : Set.OrdConnected interval)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram shapeDerivative : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_continuous : ContinuousOn gram interval)
    (derivative_continuous : ContinuousOn shapeDerivative interval)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (first second : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (first_equation : ∀ time ∈ interval,
      HasDerivWithinAt first
        (first time * shapeLiftCoefficient (gram time)⁻¹
          (shapeDerivative time) skew) interval time)
    (second_equation : ∀ time ∈ interval,
      HasDerivWithinAt second
        (second time * shapeLiftCoefficient (gram time)⁻¹
          (shapeDerivative time) skew) interval time)
    (same_initial : first initial_time = second initial_time) :
    Set.EqOn first second interval := by
  exact right_linear_ode_unique_on_ordConnected interval
    interval_connected initial_time initial_inside
    (fun time => shapeLiftCoefficient (gram time)⁻¹
      (shapeDerivative time) skew) first second
    (shape_lift_coefficient_continuousOn_of_posDef interval
      gram shapeDerivative skew gram_continuous derivative_continuous
      gram_positive)
    first_equation second_equation same_initial

end Continuance.TidalReconstruction
