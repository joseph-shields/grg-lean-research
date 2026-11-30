import Continuance.SpinReadout.CalibrationSingular
import Continuance.SpinReadout.ScalarLowerBound
import Mathlib.Analysis.Matrix.Spectrum

/-!
# PUB05 Theorem 7.1: trace-distance calibration bound

For a Hermitian four-dimensional matrix, the trace norm is the sum of
absolute real eigenvalues. The Pauli-product basis binds the squared
Hilbert-Schmidt error to the exact fifteen source coordinates. A
four-term Cauchy-Schwarz estimate then converts the checked coordinate
error to the printed trace-distance inequality.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder

/-- Schatten trace norm of a Hermitian two-spin operator, represented by
the sum of the absolute values of its four real eigenvalues. -/
noncomputable def hermitianTraceNorm (A : PairOperator) (hA : A.IsHermitian) : ℝ :=
  ∑ i : PairIndex, |hA.eigenvalues i|

/-- The Hermitian trace norm is nonnegative. -/
theorem hermitian_trace_norm_nonneg (A : PairOperator) (hA : A.IsHermitian) :
    0 ≤ hermitianTraceNorm A hA := by
  unfold hermitianTraceNorm
  exact Finset.sum_nonneg (fun i hi => abs_nonneg _)

/-- Four-dimensional Cauchy-Schwarz: the trace norm squared is at most
four times the sum of squared real eigenvalues. -/
theorem hermitian_trace_norm_sq_le (A : PairOperator) (hA : A.IsHermitian) :
    (hermitianTraceNorm A hA) ^ 2 ≤
      4 * ∑ i : PairIndex, (hA.eigenvalues i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset PairIndex)
    (fun _ => (1 : ℝ)) (fun i => |hA.eigenvalues i|)
  simpa [hermitianTraceNorm, PairIndex, Fin.sum_univ_succ,
    Fintype.sum_prod_type, abs_mul_abs_self] using h


/-- For any Hermitian operator, its quadratic trace is the sum of
squared real eigenvalues. Positivity is not required. -/
theorem hermitian_trace_square_formula (A : PairOperator)
    (hA : A.IsHermitian) :
    Matrix.trace (A * A) =
      (∑ i : PairIndex, (hA.eigenvalues i) ^ 2 : ℝ) := by
  let U : Matrix PairIndex PairIndex ℂ := hA.eigenvectorUnitary
  have hU : star U * U = 1 := by
    simp [U]
  let L : Matrix PairIndex PairIndex ℂ :=
    Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  conv_lhs => rw [hA.spectral_theorem]
  change Matrix.trace ((U * L * star U) *
    (U * L * star U)) = _
  calc
    Matrix.trace ((U * L * star U) *
      (U * L * star U)) =
      Matrix.trace (U * (L * L) * star U) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U) U (L * star U)]
        simp only [hU, Matrix.one_mul]
    _ = Matrix.trace (L * L) := by
      rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]
    _ = _ := by
      simp [L, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, pow_two]


/-- Pauli orthogonality makes the squared Hilbert-Schmidt error exactly
one quarter of the squared Euclidean coordinate error. -/
theorem source_coordinate_difference_trace_square
    (u v : Fin 15 → ℝ) :
    (Matrix.trace ((sourceCoordinateState u - sourceCoordinateState v) *
      (sourceCoordinateState u - sourceCoordinateState v))).re =
      (∑ i : Fin 15, (u i - v i) ^ 2) / 4 := by
  have h := trace_square_pauli_sum (sourceCoordinateState u - sourceCoordinateState v)
  conv at h =>
    rhs
    simp only [Matrix.sub_mul, Matrix.trace_sub]
  simp [sourceCoordinateState, sourceCoordinatesData, bloch_pair_trace,
    PauliPairLabel, Fintype.sum_prod_type, Fin.sum_univ_succ] at h
  have hr := congrArg Complex.re h
  simp at hr
  simp_rw [← Complex.ofReal_sub, ← Complex.ofReal_pow, Complex.ofReal_re] at hr
  simp [sourceCoordinateState, sourceCoordinatesData, Fin.sum_univ_succ] at hr ⊢
  linear_combination hr


/-- Every raw Bloch reconstruction difference is Hermitian even if the
raw estimate is not positive. -/
theorem source_coordinate_difference_hermitian (u v : Fin 15 → ℝ) :
    (sourceCoordinateState u - sourceCoordinateState v).IsHermitian := by
  unfold sourceCoordinateState
  exact (bloch_density_isHermitian _ _ _).sub (bloch_density_isHermitian _ _ _)

/-- The trace norm of a raw Bloch reconstruction error is bounded by
the Euclidean error of its fifteen coefficients. -/
theorem source_coordinate_trace_norm_le_euclidean (u v : Fin 15 → ℝ) :
    hermitianTraceNorm (sourceCoordinateState u - sourceCoordinateState v)
      (source_coordinate_difference_hermitian u v) ≤
      ‖(WithLp.toLp 2 (u - v) : EuclideanSpace ℝ (Fin 15))‖ := by
  let A := sourceCoordinateState u - sourceCoordinateState v
  let hA : A.IsHermitian := source_coordinate_difference_hermitian u v
  have hsq := hermitian_trace_norm_sq_le A hA
  have hformula := hermitian_trace_square_formula A hA
  have hreal := congrArg Complex.re hformula
  simp at hreal
  simp_rw [← Complex.ofReal_pow, Complex.ofReal_re] at hreal
  rw [← hreal, source_coordinate_difference_trace_square u v] at hsq
  have hvec : ‖(WithLp.toLp 2 (u - v) : EuclideanSpace ℝ (Fin 15))‖ ^ 2 =
      ∑ i : Fin 15, (u i - v i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Pi.sub_apply]
  rw [← hvec] at hsq
  have hn := hermitian_trace_norm_nonneg A hA
  nlinarith [norm_nonneg (WithLp.toLp 2 (u - v) : EuclideanSpace ℝ (Fin 15))]


/-- The exact source coordinate decoder returns the original physical
state, not merely a state with equal measured means. -/
theorem physical_state_eq_source_coordinate_state
    (ρ : PairOperator) (hρ : ρ.PosSemidef)
    (htr : Matrix.trace ρ = 1) :
    sourceCoordinateState (sourceStateCoordinates
      (firstBlochOf ρ, secondBlochOf ρ, correlationBlochOf ρ)) = ρ := by
  unfold sourceCoordinateState
  rw [source_coordinates_data_inverse]
  exact hermitian_trace_one_bloch_expansion ρ hρ.isHermitian htr


/-- Half of the Hermitian trace norm between two source-coordinate
operators; the second operator equals the true state for physical data. -/
noncomputable def sourceCoordinateTraceDistance (u v : Fin 15 → ℝ) : ℝ :=
  hermitianTraceNorm (sourceCoordinateState u - sourceCoordinateState v)
    (source_coordinate_difference_hermitian u v) / 2

/-- The source's trace-distance conversion with the correct factor one half. -/
theorem source_coordinate_trace_distance_bound (u v : Fin 15 → ℝ) :
    sourceCoordinateTraceDistance u v ≤
      ‖(WithLp.toLp 2 (u - v) : EuclideanSpace ℝ (Fin 15))‖ / 2 := by
  unfold sourceCoordinateTraceDistance
  exact div_le_div_of_nonneg_right
    (source_coordinate_trace_norm_le_euclidean u v) (by norm_num)


/-- The coordinate-function subtraction is the Euclidean subtraction. -/
theorem euclidean_toLp_ofLp_sub (u v : EuclideanSpace ℝ (Fin 15)) :
    (WithLp.toLp 2 (u.ofLp - v.ofLp) : EuclideanSpace ℝ (Fin 15)) = u - v := by
  rfl


/-- The nominal raw density reconstruction obeys the source's full
trace-distance inequality for every positive unit-trace input. -/
theorem physical_nominal_trace_distance_bound
    (ρ : PairOperator) (hρ : ρ.PosSemidef)
    (htr : Matrix.trace ρ = 1)
    (e : EuclideanSpace ℝ (Fin 15))
    (D : EuclideanSpace ℝ (Fin 15) →L[ℝ] EuclideanSpace ℝ (Fin 15)) :
    let v : EuclideanSpace ℝ (Fin 15) := WithLp.toLp 2
      (sourceStateCoordinates (firstBlochOf ρ, secondBlochOf ρ,
        correlationBlochOf ρ))
    let estimate := sourceInverseOperator ((sourceReadoutOperator + D) v + e)
    sourceCoordinateTraceDistance estimate.ofLp v.ofLp ≤
      (‖e‖ + Real.sqrt 3 * ‖D‖) / (2 * sourceLeastSingularValue) := by
  let v : EuclideanSpace ℝ (Fin 15) := WithLp.toLp 2
    (sourceStateCoordinates (firstBlochOf ρ, secondBlochOf ρ,
      correlationBlochOf ρ))
  let estimate := sourceInverseOperator ((sourceReadoutOperator + D) v + e)
  have hcoord := physical_nominal_readout_error_singular ρ hρ htr e D
  have htrace := source_coordinate_trace_distance_bound estimate.ofLp v.ofLp
  rw [euclidean_toLp_ofLp_sub] at htrace
  calc
    sourceCoordinateTraceDistance estimate.ofLp v.ofLp ≤ ‖estimate - v‖ / 2 := htrace
    _ ≤ ((‖e‖ + Real.sqrt 3 * ‖D‖) / sourceLeastSingularValue) / 2 := by
      exact div_le_div_of_nonneg_right hcoord (by norm_num)
    _ = (‖e‖ + Real.sqrt 3 * ‖D‖) / (2 * sourceLeastSingularValue) := by
      ring


/-- The calibrated inverse has a noise-only trace-distance bound with
the reduced minimum-gain denominator. -/
theorem calibrated_trace_distance_bound
    (D : EuclideanSpace ℝ (Fin 15) →L[ℝ] EuclideanSpace ℝ (Fin 15))
    (small : ‖D‖ < sourceLeastSingularValue)
    (v estimate e : EuclideanSpace ℝ (Fin 15))
    (measurement : (sourceReadoutOperator + D) estimate =
      (sourceReadoutOperator + D) v + e) :
    sourceCoordinateTraceDistance estimate.ofLp v.ofLp ≤
      ‖e‖ / (2 * (sourceLeastSingularValue - ‖D‖)) := by
  have hcoord := calibrated_readout_error_singular D small v estimate e measurement
  have htrace := source_coordinate_trace_distance_bound estimate.ofLp v.ofLp
  rw [euclidean_toLp_ofLp_sub] at htrace
  calc
    sourceCoordinateTraceDistance estimate.ofLp v.ofLp ≤ ‖estimate - v‖ / 2 := htrace
    _ ≤ (‖e‖ / (sourceLeastSingularValue - ‖D‖)) / 2 := by
      exact div_le_div_of_nonneg_right hcoord (by norm_num)
    _ = ‖e‖ / (2 * (sourceLeastSingularValue - ‖D‖)) := by
      have hden : sourceLeastSingularValue - ‖D‖ ≠ 0 :=
        ne_of_gt (sub_pos.mpr small)
      field_simp

/-- The coordinate vector in the final theorem denotes precisely the
given physical input state. -/
theorem physical_state_vector_represents_state
    (ρ : PairOperator) (hρ : ρ.PosSemidef)
    (htr : Matrix.trace ρ = 1) :
    let v : EuclideanSpace ℝ (Fin 15) := WithLp.toLp 2
      (sourceStateCoordinates (firstBlochOf ρ, secondBlochOf ρ,
        correlationBlochOf ρ))
    sourceCoordinateState v.ofLp = ρ := by
  exact physical_state_eq_source_coordinate_state ρ hρ htr


/-- The complete source Theorem 7.1 in its exact physical and fifteen-mean model. -/
theorem source_readout_control_error_theorem
    (ρ : PairOperator) (hρ : ρ.PosSemidef)
    (htr : Matrix.trace ρ = 1)
    (D : EuclideanSpace ℝ (Fin 15) →L[ℝ] EuclideanSpace ℝ (Fin 15))
    (e : EuclideanSpace ℝ (Fin 15)) :
    let v : EuclideanSpace ℝ (Fin 15) := WithLp.toLp 2
      (sourceStateCoordinates (firstBlochOf ρ, secondBlochOf ρ,
        correlationBlochOf ρ))
    let raw := sourceInverseOperator ((sourceReadoutOperator + D) v + e)
    sourceCoordinateState v.ofLp = ρ ∧
    sourceCoordinateTraceDistance raw.ofLp v.ofLp ≤
      (‖e‖ + Real.sqrt 3 * ‖D‖) / (2 * sourceLeastSingularValue) ∧
    (‖D‖ < sourceLeastSingularValue →
      Function.Bijective (sourceReadoutOperator + D) ∧
      sourceLeastSingularValue - ‖D‖ ≤ sourcePerturbedLeastSingularValue D ∧
      ∀ estimate : EuclideanSpace ℝ (Fin 15),
        (sourceReadoutOperator + D) estimate =
          (sourceReadoutOperator + D) v + e →
        sourceCoordinateTraceDistance estimate.ofLp v.ofLp ≤
          ‖e‖ / (2 * (sourceLeastSingularValue - ‖D‖))) := by
  constructor
  · exact physical_state_vector_represents_state ρ hρ htr
  constructor
  · exact physical_nominal_trace_distance_bound ρ hρ htr e D
  intro hsmall
  refine ⟨source_perturbed_bijective D hsmall,
    source_perturbed_least_singular_lower D, ?_⟩
  intro estimate hmeasurement
  exact calibrated_trace_distance_bound D hsmall _ estimate e hmeasurement

end Continuance.SpinReadout
