import Continuance.SpinReadout.Confidence

/-!
# PUB05 confidence: the physical projected trace-distance radius

The chosen metric projection depends only on the raw observed estimate,
and its universal nearest-state/Frobenius guarantees are proved. The
simultaneous mean event bounds the actual inverse error and projected
trace distance, including the physical diameter cap. The source maximum
mean bound and projected confidence event both have probability >= 1-delta.
Certification of the spectral projection implementation is separate.
-/

namespace Continuance.SpinReadout
open MeasureTheory ProbabilityTheory

noncomputable def sourceCoordinateProjection (x : EuclideanSpace ℝ (Fin 15)) :
    EuclideanSpace ℝ (Fin 15) :=
  Classical.choose (physical_projection_frobenius_guarantee x)

theorem source_coordinate_projection_spec (x : EuclideanSpace ℝ (Fin 15)) :
    sourceCoordinateProjection x ∈ physicalCoordinateSet ∧
    (∀ z ∈ physicalCoordinateSet,
      sourceFrobeniusDistance x (sourceCoordinateProjection x) ≤ sourceFrobeniusDistance x z) ∧
    (∀ z ∈ physicalCoordinateSet,
      sourceFrobeniusDistance (sourceCoordinateProjection x) z ≤ sourceFrobeniusDistance x z) :=
  Classical.choose_spec (physical_projection_frobenius_guarantee x)

theorem euclidean_fifteen_coordinate_bound (e : Fin 15 → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (he : ∀ j, |e j| ≤ ε) :
    ‖(WithLp.toLp 2 e : EuclideanSpace ℝ (Fin 15))‖ ≤ Real.sqrt 15 * ε := by
  have hs : (∑ j : Fin 15, (e j)^2) ≤ 15*ε^2 := by
    calc
      _ ≤ ∑ j : Fin 15, ε^2 := by
        apply Finset.sum_le_sum
        intro j hj
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (e j)) hε).mpr (he j)
      _ = _ := by simp
  have hnorm : ‖(WithLp.toLp 2 e : EuclideanSpace ℝ (Fin 15))‖^2 =
      ∑ j : Fin 15, (e j)^2 := by
    simpa using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 e : EuclideanSpace ℝ (Fin 15))
  have hr : (Real.sqrt 15)^2 = (15 : ℝ) := Real.sq_sqrt (by norm_num)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hε)).mp
  rw [hnorm]
  nlinarith

theorem source_shot_raw_error_operator (n : Fin 15 → ℕ)
    (v : EuclideanSpace ℝ (Fin 15)) (ω : sourceShotIndex n → Bool) :
    sourceShotRaw n ω - v = sourceInverseOperator
      (WithLp.toLp 2 (sourceShotMeans n ω - sourceMeasurementR.mulVec v.ofLp)) := by
  rw [sourceInverseOperator, Matrix.toEuclideanCLM_toLp]
  apply WithLp.ofLp_injective 2
  change sourceInverseR.mulVec (sourceShotMeans n ω) - v.ofLp =
    sourceInverseR.mulVec (sourceShotMeans n ω - sourceMeasurementR.mulVec v.ofLp)
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, source_inverse_real_left, Matrix.one_mulVec]

theorem source_projection_coordinate_radius (x v : EuclideanSpace ℝ (Fin 15))
    (hv : v ∈ physicalCoordinateSet) (R : ℝ) (hx : ‖x-v‖ ≤ R) :
    sourceCoordinateTraceDistance (sourceCoordinateProjection x).ofLp v.ofLp ≤ min 1 (R/2) := by
  have hp := (source_coordinate_projection_spec x).1
  have hc := physical_source_trace_distance_le_one (sourceCoordinateProjection x) v hp hv
  have ht := source_coordinate_trace_distance_bound (sourceCoordinateProjection x).ofLp v.ofLp
  rw [euclidean_toLp_ofLp_sub] at ht
  have hf := (source_coordinate_projection_spec x).2.2 v hv
  rw [source_frobenius_distance_eq_half_euclidean,
    source_frobenius_distance_eq_half_euclidean] at hf
  apply le_min hc
  exact ht.trans (hf.trans (div_le_div_of_nonneg_right hx (by norm_num)))

noncomputable def sourceProjectedConfidenceEvent (N : ℕ)
    (v : EuclideanSpace ℝ (Fin 15)) (δ : ℝ) : Set (EqualShotIndex N → Bool) :=
  {ω | sourceCoordinateTraceDistance
      (sourceCoordinateProjection (sourceShotRaw (fun _ => N) ω)).ofLp v.ofLp ≤
    min 1 (Real.sqrt 15 * sourceConfidenceEpsilon N δ / (2*sourceLeastSingularValue))}

theorem source_mean_event_implies_projected_event (N : ℕ) (hN : 0 < N)
    (v : EuclideanSpace ℝ (Fin 15)) (hv : v ∈ physicalCoordinateSet)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    sourceMeanConfidenceEvent N (sourceMeasurementR.mulVec v.ofLp) δ ⊆
      sourceProjectedConfidenceEvent N v δ := by
  intro ω hω
  let e : Fin 15 → ℝ := sourceShotMeans (fun _ => N) ω - sourceMeasurementR.mulVec v.ofLp
  have he : ∀ j, |e j| ≤ sourceConfidenceEpsilon N δ := hω
  have heNorm := euclidean_fifteen_coordinate_bound e (sourceConfidenceEpsilon N δ)
    (le_of_lt (source_confidence_epsilon_pos N hN δ hδ hδ1)) he
  have hx : ‖sourceShotRaw (fun _ => N) ω - v‖ ≤
      Real.sqrt 15 * sourceConfidenceEpsilon N δ / sourceLeastSingularValue := by
    rw [source_shot_raw_error_operator]
    calc
      _ ≤ ‖sourceInverseOperator‖ * ‖(WithLp.toLp 2 e : EuclideanSpace ℝ (Fin 15))‖ :=
        sourceInverseOperator.le_opNorm _
      _ ≤ ‖sourceInverseOperator‖ * (Real.sqrt 15 * sourceConfidenceEpsilon N δ) :=
        mul_le_mul_of_nonneg_left heNorm (norm_nonneg _)
      _ = _ := by
        rw [source_least_singular_eq_inv_norm]
        field_simp
  have hp := source_projection_coordinate_radius (sourceShotRaw (fun _ => N) ω) v hv
    (Real.sqrt 15 * sourceConfidenceEpsilon N δ / sourceLeastSingularValue) hx
  have hr : (Real.sqrt 15 * sourceConfidenceEpsilon N δ / sourceLeastSingularValue)/2 =
      Real.sqrt 15 * sourceConfidenceEpsilon N δ / (2*sourceLeastSingularValue) := by ring
  rw [hr] at hp
  exact hp

theorem source_projected_trace_confidence (N : ℕ) (hN : 0 < N)
    (v : EuclideanSpace ℝ (Fin 15)) (hv : v ∈ physicalCoordinateSet)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    1-δ ≤ (sourceEqualShotPMF N (sourceMeasurementR.mulVec v.ofLp)
      (fun i => source_physical_means_bound v hv i)).toMeasure.real
        (sourceProjectedConfidenceEvent N v δ) := by
  have h := source_mean_simultaneous_confidence N hN (sourceMeasurementR.mulVec v.ofLp)
    (fun i => source_physical_means_bound v hv i) δ hδ hδ1
  exact h.trans (measureReal_mono (source_mean_event_implies_projected_event N hN v hv δ hδ hδ1))

theorem source_physical_confidence_theorem (N : ℕ) (hN : 0 < N)
    (v : EuclideanSpace ℝ (Fin 15)) (hv : v ∈ physicalCoordinateSet)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    0 < sourceConfidenceEpsilon N δ ∧
    1-δ ≤ (sourceEqualShotPMF N (sourceMeasurementR.mulVec v.ofLp)
      (fun i => source_physical_means_bound v hv i)).toMeasure.real
      {ω | sourceMaxMeanDeviation N (sourceMeasurementR.mulVec v.ofLp) ω ≤
        sourceConfidenceEpsilon N δ} ∧
    1-δ ≤ (sourceEqualShotPMF N (sourceMeasurementR.mulVec v.ofLp)
      (fun i => source_physical_means_bound v hv i)).toMeasure.real
        (sourceProjectedConfidenceEvent N v δ) := by
  have hm := source_mean_simultaneous_confidence N hN (sourceMeasurementR.mulVec v.ofLp)
    (fun i => source_physical_means_bound v hv i) δ hδ hδ1
  have he : sourceMeanConfidenceEvent N (sourceMeasurementR.mulVec v.ofLp) δ =
      {ω | sourceMaxMeanDeviation N (sourceMeasurementR.mulVec v.ofLp) ω ≤
        sourceConfidenceEpsilon N δ} := by
    ext ω
    exact source_mean_event_iff_max N (sourceMeasurementR.mulVec v.ofLp) δ ω
  rw [he] at hm
  exact ⟨source_confidence_epsilon_pos N hN δ hδ hδ1, hm,
    source_projected_trace_confidence N hN v hv δ hδ hδ1⟩

end Continuance.SpinReadout
