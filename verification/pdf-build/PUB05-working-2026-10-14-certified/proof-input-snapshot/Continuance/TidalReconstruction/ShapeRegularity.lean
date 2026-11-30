import Continuance.TidalReconstruction.IntervalAssembly
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Topology

/-!
# Entrywise C² shape history for PUB03

The manuscript supplies a twice continuously differentiable
positive-definite Gram history. Its matrix entries use Lean's scalar
`ContDiffOn` on the time set. The stated first derivative `H` is tied to
those entries by equality with `derivWithin`, which uses the appropriate
one-sided derivative at an included endpoint. We then recover the
matrix-valued continuity and within-interval derivative hypotheses
required by the already checked first-order lift.
-/

namespace Continuance.TidalReconstruction

variable {dimension : ℕ}

/-- An interval with at least two distinct times has unique one-sided
derivatives at all its included times. This connects the manuscript's
non-singleton interval convention to mathlib's `UniqueDiffOn`. -/
theorem uniqueDiffOn_of_ordConnected_nontrivial
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial) :
    UniqueDiffOn ℝ interval := by
  have convex : Convex ℝ interval := connected.convex
  exact uniqueDiffOn_convex convex
    (convex.nontrivial_iff_nonempty_interior.mp nontrivial)

/-- The paper's $H=G'$ as an entrywise derivative within the admitted
interval. Its values outside the interval carry no theorem claim. -/
noncomputable def gramFirstDerivativeWithin
    (interval : Set ℝ)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ) :
    ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
  fun time row column =>
    derivWithin (fun s => gram s row column) interval time

/-- The paper's $K=G''$ as the derivative within the interval of the
canonical first-derivative history. -/
noncomputable def gramSecondDerivativeWithin
    (interval : Set ℝ)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ) :
    ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
  gramFirstDerivativeWithin interval
    (gramFirstDerivativeWithin interval gram)

/-- Entrywise C² regularity and an exact first-derivative identity imply
the continuous matrix data and Gram derivative used by the inverse ODE.
`UniqueDiffOn` records derivative uniqueness at included endpoints. -/
theorem gram_history_data_of_entrywise_C2
    (interval : Set ℝ) (unique : UniqueDiffOn ℝ interval)
    (gram shapeDerivative : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (derivative_eq : ∀ time ∈ interval, ∀ row column,
      shapeDerivative time row column =
        derivWithin (fun s => gram s row column) interval time) :
    ContinuousOn gram interval ∧
      ContinuousOn shapeDerivative interval ∧
      ∀ time ∈ interval,
        HasDerivWithinAt gram (shapeDerivative time) interval time := by
  have gram_continuous : ContinuousOn gram interval := by
    apply continuousOn_pi.mpr
    intro row
    apply continuousOn_pi.mpr
    intro column
    exact (gram_C2 row column).continuousOn
  have derivative_continuous : ContinuousOn shapeDerivative interval := by
    apply continuousOn_pi.mpr
    intro row
    apply continuousOn_pi.mpr
    intro column
    have scalar := (gram_C2 row column).continuousOn_derivWithin unique
      (by norm_num)
    exact scalar.congr (fun time inside => derivative_eq time inside row column)
  refine ⟨gram_continuous, derivative_continuous, ?_⟩
  intro time inside
  apply hasDerivWithinAt_pi.mpr
  intro row
  apply hasDerivWithinAt_pi.mpr
  intro column
  have scalar := ((gram_C2 row column).differentiableOn
    (by norm_num) time inside).hasDerivWithinAt
  simpa only [derivative_eq time inside row column] using scalar

/-- The same C² input makes the stated second derivative continuous and
identifies it as the within-interval derivative of `H`. The equalities
with `derivWithin` specify one-sided values at included endpoints. -/
theorem gram_history_second_data_of_entrywise_C2
    (interval : Set ℝ) (unique : UniqueDiffOn ℝ interval)
    (gram shapeDerivative secondDerivative :
      ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (first_eq : ∀ time ∈ interval, ∀ row column,
      shapeDerivative time row column =
        derivWithin (fun s => gram s row column) interval time)
    (second_eq : ∀ time ∈ interval, ∀ row column,
      secondDerivative time row column =
        derivWithin (fun s => shapeDerivative s row column) interval time) :
    ContinuousOn secondDerivative interval ∧
      ∀ time ∈ interval,
        HasDerivWithinAt shapeDerivative (secondDerivative time)
          interval time := by
  have first_C1 : ∀ row column,
      ContDiffOn ℝ 1 (fun time => shapeDerivative time row column) interval := by
    intro row column
    have scalar := (gram_C2 row column).derivWithin (m := 1) unique
      (by norm_num)
    exact scalar.congr (fun time inside => first_eq time inside row column)
  have second_continuous : ContinuousOn secondDerivative interval := by
    apply continuousOn_pi.mpr
    intro row
    apply continuousOn_pi.mpr
    intro column
    have scalar := (first_C1 row column).continuousOn_derivWithin unique
      (by norm_num)
    exact scalar.congr (fun time inside => second_eq time inside row column)
  refine ⟨second_continuous, ?_⟩
  intro time inside
  apply hasDerivWithinAt_pi.mpr
  intro row
  apply hasDerivWithinAt_pi.mpr
  intro column
  have scalar := ((first_C1 row column).differentiableOn
    (by norm_num) time inside).hasDerivWithinAt
  simpa only [second_eq time inside row column] using scalar

/-- A non-singleton C² Gram history carries canonical continuous first
and second derivative histories, with the exact within-interval
derivatives needed by the inverse proof. -/
theorem canonical_gram_data_of_entrywise_C2
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval) :
    ContinuousOn gram interval ∧
      ContinuousOn (gramFirstDerivativeWithin interval gram) interval ∧
      ContinuousOn (gramSecondDerivativeWithin interval gram) interval ∧
      (∀ time ∈ interval,
        HasDerivWithinAt gram
          (gramFirstDerivativeWithin interval gram time) interval time) ∧
      (∀ time ∈ interval,
        HasDerivWithinAt (gramFirstDerivativeWithin interval gram)
          (gramSecondDerivativeWithin interval gram time)
          interval time) := by
  have unique := uniqueDiffOn_of_ordConnected_nontrivial interval
    connected nontrivial
  obtain ⟨gram_continuous, first_continuous, first_derivative⟩ :=
    gram_history_data_of_entrywise_C2 interval unique gram
      (gramFirstDerivativeWithin interval gram) gram_C2
      (fun _ _ _ _ => rfl)
  obtain ⟨second_continuous, second_derivative⟩ :=
    gram_history_second_data_of_entrywise_C2 interval unique gram
      (gramFirstDerivativeWithin interval gram)
      (gramSecondDerivativeWithin interval gram) gram_C2
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  exact ⟨gram_continuous, first_continuous, second_continuous,
    first_derivative, second_derivative⟩

/-- The paper's non-singleton interval and entrywise C² shape data,
with `H` identified as the within-interval derivative, supply the
checked first-order lift. The other conclusions of the complete inverse
remain separate obligations. -/
theorem shape_lift_exists_on_ordConnected_of_entrywise_C2
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram shapeDerivative : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (derivative_eq : ∀ time ∈ interval, ∀ row column,
      shapeDerivative time row column =
        derivWithin (fun s => gram s row column) interval time)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      ∀ time ∈ interval,
        HasDerivWithinAt motion
          (motion time * shapeLiftCoefficient (gram time)⁻¹
            (shapeDerivative time) skew) interval time := by
  have unique := uniqueDiffOn_of_ordConnected_nontrivial interval
    connected nontrivial
  obtain ⟨gram_continuous, derivative_continuous, _⟩ :=
    gram_history_data_of_entrywise_C2 interval unique gram shapeDerivative
      gram_C2 derivative_eq
  exact shape_lift_exists_on_ordConnected_of_posDef interval connected
    initial_time initial_inside gram shapeDerivative skew
    gram_continuous derivative_continuous gram_positive initial

/-- The same source-level C² data give first-order lift uniqueness on
the manuscript interval. -/
theorem shape_lift_unique_on_ordConnected_of_entrywise_C2
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram shapeDerivative : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (derivative_eq : ∀ time ∈ interval, ∀ row column,
      shapeDerivative time row column =
        derivWithin (fun s => gram s row column) interval time)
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
  have unique := uniqueDiffOn_of_ordConnected_nontrivial interval
    connected nontrivial
  obtain ⟨gram_continuous, derivative_continuous, _⟩ :=
    gram_history_data_of_entrywise_C2 interval unique gram shapeDerivative
      gram_C2 derivative_eq
  exact shape_lift_unique_on_ordConnected_of_posDef interval connected
    initial_time initial_inside gram shapeDerivative skew
    gram_continuous derivative_continuous gram_positive
    first second first_equation second_equation same_initial

/-- The canonical derivative $H=G'$ removes the separate derivative
identification hypothesis from the first-order existence statement. -/
theorem shape_lift_exists_on_ordConnected_of_canonical_C2
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      ∀ time ∈ interval,
        HasDerivWithinAt motion
          (motion time * shapeLiftCoefficient (gram time)⁻¹
            (gramFirstDerivativeWithin interval gram time) skew)
          interval time := by
  exact shape_lift_exists_on_ordConnected_of_entrywise_C2 interval
    connected nontrivial initial_time initial_inside gram
    (gramFirstDerivativeWithin interval gram) skew gram_C2
    (fun _ _ _ _ => rfl) gram_positive initial

end Continuance.TidalReconstruction
