import Continuance.SpinReadout.Consistency

/-!
# PUB05: physical disturbances invisible to the consistency residual

An explicit coordinate ball of radius 1/15 around the maximally mixed state
is physical. Every interior physical state admits sufficiently small
perturbations in all coordinate directions. These changes alter the actual
eighteen physical means, while their three consistency residuals agree.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder

theorem source_physical_coordinate_ball :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 15)) (1 / 15) ⊆
      physicalCoordinateSet := by
  intro u hu
  have hn : ‖u‖ < (1 / 15 : ℝ) := by simpa using hu
  change (sourceCoordinateState u.ofLp).PosSemidef
  apply source_coordinate_state_posSemidef
  intro j
  have hj : |u.ofLp j| ≤ ‖u‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u j
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15)]
  nlinarith

theorem source_zero_physical_interior :
    (0 : EuclideanSpace ℝ (Fin 15)) ∈ interior physicalCoordinateSet := by
  apply mem_interior_iff_mem_nhds.mpr
  exact Metric.mem_nhds_iff.mpr
    ⟨1 / 15, by norm_num, source_physical_coordinate_ball⟩

theorem source_physical_interior_neighborhood
    (v : EuclideanSpace ℝ (Fin 15)) (hv : v ∈ interior physicalCoordinateSet) :
    ∃ ε > 0, ∀ d : EuclideanSpace ℝ (Fin 15),
      ‖d‖ < ε → v + d ∈ physicalCoordinateSet := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp hv)
  refine ⟨ε, hε, fun d hd => hb ?_⟩
  simpa [Metric.mem_ball, dist_eq_norm] using hd

theorem physical_source_coordinate_extended
    (v : EuclideanSpace ℝ (Fin 15)) (hv : v ∈ physicalCoordinateSet) :
    physicalSourceExtended (sourceCoordinateState v.ofLp) =
      sourceExtendedMap v.ofLp := by
  rw [physical_source_extended_eq _ hv (source_coordinate_state_trace_one _),
    source_coordinate_state_coordinates]

theorem source_physical_coordinate_states_ne
    (v w : EuclideanSpace ℝ (Fin 15)) (hvw : v ≠ w) :
    sourceCoordinateState v.ofLp ≠ sourceCoordinateState w.ofLp := by
  intro h
  exact hvw (WithLp.ofLp_injective 2 (source_coordinate_state_injective h))

theorem source_physical_invisible_perturbation
    (v d : EuclideanSpace ℝ (Fin 15))
    (hv : v ∈ physicalCoordinateSet) (hvd : v + d ∈ physicalCoordinateSet)
    (hd : d ≠ 0) :
    (sourceCoordinateState (v + d).ofLp).PosSemidef ∧
    Matrix.trace (sourceCoordinateState (v + d).ofLp) = 1 ∧
    sourceCoordinateState (v + d).ofLp ≠ sourceCoordinateState v.ofLp ∧
    physicalSourceExtended (sourceCoordinateState (v + d).ofLp) ≠
      physicalSourceExtended (sourceCoordinateState v.ofLp) ∧
    physicalSourceExtended (sourceCoordinateState (v + d).ofLp) =
      physicalSourceExtended (sourceCoordinateState v.ofLp) +
        sourceExtendedMap d.ofLp ∧
    sourceResidualMap (physicalSourceExtended (sourceCoordinateState (v + d).ofLp)) =
      sourceResidualMap (physicalSourceExtended (sourceCoordinateState v.ofLp)) := by
  have hne : v + d ≠ v := by
    intro h
    exact hd ((add_left_cancel (show v + d = v + 0 by simpa using h)))
  have hcoords : (v + d).ofLp ≠ v.ofLp := by
    intro h
    exact hne (WithLp.ofLp_injective 2 h)
  refine ⟨hvd, source_coordinate_state_trace_one _,
    source_physical_coordinate_states_ne _ _ hne, ?_, ?_, ?_⟩
  · rw [physical_source_coordinate_extended _ hvd,
      physical_source_coordinate_extended _ hv]
    exact fun h => hcoords (source_extended_injective h)
  · rw [physical_source_coordinate_extended _ hvd,
      physical_source_coordinate_extended _ hv]
    exact sourceExtendedMap.map_add _ _
  · rw [physical_source_coordinate_extended _ hvd,
      physical_source_coordinate_extended _ hv,
      source_residual_model_zero, source_residual_model_zero]

theorem source_physical_residual_interior_theorem
    (v : EuclideanSpace ℝ (Fin 15)) (hv : v ∈ interior physicalCoordinateSet) :
    ∃ ε > 0, ∀ d : EuclideanSpace ℝ (Fin 15), ‖d‖ < ε → d ≠ 0 →
      (sourceCoordinateState (v + d).ofLp).PosSemidef ∧
      Matrix.trace (sourceCoordinateState (v + d).ofLp) = 1 ∧
      sourceCoordinateState (v + d).ofLp ≠ sourceCoordinateState v.ofLp ∧
      physicalSourceExtended (sourceCoordinateState (v + d).ofLp) ≠
        physicalSourceExtended (sourceCoordinateState v.ofLp) ∧
      physicalSourceExtended (sourceCoordinateState (v + d).ofLp) =
        physicalSourceExtended (sourceCoordinateState v.ofLp) +
          sourceExtendedMap d.ofLp ∧
      sourceResidualMap (physicalSourceExtended (sourceCoordinateState (v + d).ofLp)) =
        sourceResidualMap (physicalSourceExtended (sourceCoordinateState v.ofLp)) := by
  obtain ⟨ε, hε, hb⟩ := source_physical_interior_neighborhood v hv
  exact ⟨ε, hε, fun d hd hne => source_physical_invisible_perturbation v d
    (interior_subset hv) (hb d hd) hne⟩

end Continuance.SpinReadout
