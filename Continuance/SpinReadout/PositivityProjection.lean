import Continuance.SpinReadout.CalibrationTraceDistance
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed

/-!
# PUB05 Corollary 7.2: nearest physical-state projection

The positive source-coordinate states form a closed convex subset of the
fifteen-dimensional Euclidean space. The Hilbert projection theorem gives a
nearest physical state. The Pauli trace-square identity identifies one half
of the coordinate norm with the Hermitian Frobenius distance, so projection
does not enlarge the target error. Positive unit-trace states have trace
distance at most one, completing the source's capped radius.
-/

open scoped ComplexOrder

namespace Continuance.SpinReadout

open InnerProductSpace

theorem convex_projection_target_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K)
    {x p z : E} (hp : p ∈ K) (hz : z ∈ K)
    (hmin : ‖x - p‖ = ⨅ w : K, ‖x - w‖) :
    ‖p - z‖ ≤ ‖x - z‖ := by
  have hi := (norm_eq_iInf_iff_real_inner_le_zero hK hp).mp hmin z hz
  have hsq : ‖p - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
    have heq : ‖x - z‖ ^ 2 =
        ‖x - p‖ ^ 2 + ‖p - z‖ ^ 2 - 2 * inner ℝ (x - p) (z - p) := by
      rw [show x - z = (x - p) - (z - p) by abel]
      rw [@norm_sub_sq ℝ E _ _ _ _ _]
      rw [show p - z = -(z - p) by abel, norm_neg]
      simp only [RCLike.re_to_real]
      ring
    nlinarith [sq_nonneg ‖x - p‖]
  nlinarith [norm_nonneg (p - z), norm_nonneg (x - z)]

theorem exists_convex_projection_target_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hne : K.Nonempty) (hcomplete : IsComplete K)
    (hconvex : Convex ℝ K) (x : E) :
    ∃ p ∈ K, (‖x - p‖ = ⨅ w : K, ‖x - w‖) ∧
      (∀ z ∈ K, ‖x - p‖ ≤ ‖x - z‖) ∧
      ∀ z ∈ K, ‖p - z‖ ≤ ‖x - z‖ := by
  obtain ⟨p, hp, hmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hcomplete hconvex x
  have hnearest : ∀ z ∈ K, ‖x - p‖ ≤ ‖x - z‖ := by
    intro z hz
    rw [hmin]
    have hb : BddBelow (Set.range (fun w : K => ‖x - (w : E)‖)) := by
      refine ⟨0, ?_⟩
      rintro y ⟨w, rfl⟩
      exact norm_nonneg _
    exact ciInf_le hb ⟨z, hz⟩
  exact ⟨p, hp, hmin, hnearest, fun z hz =>
    convex_projection_target_bound hconvex hp hz hmin⟩


theorem source_coordinate_state_affine
    (u v : Fin 15 → ℝ) (a b : ℝ) (hab : a + b = 1) :
    sourceCoordinateState (a • u + b • v) =
      a • sourceCoordinateState u + b • sourceCoordinateState v := by
  rw [sourceCoordinateState, bloch_density_source_coordinates]
  rw [sourceCoordinateState, bloch_density_source_coordinates]
  rw [sourceCoordinateState, bloch_density_source_coordinates]
  unfold sourcePauliAverage
  ext i j
  simp [Matrix.smul_apply, Matrix.add_apply, Finset.sum_add_distrib,
    Pi.add_apply, Pi.smul_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  have hs :
      (∑ k : Fin 15,
        15 * ((a : ℂ) * u k + (b : ℂ) * v k) * sourcePauliBasis k i j) =
      (a : ℂ) * (∑ k : Fin 15,
        15 * (u k : ℂ) * sourcePauliBasis k i j) +
      (b : ℂ) * (∑ k : Fin 15,
        15 * (v k : ℂ) * sourcePauliBasis k i j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [hs]
  linear_combination -((4 : ℂ)⁻¹ * (15 : ℂ)⁻¹ * ((15 : PairOperator) i j)) * hc


def physicalCoordinateSet : Set (EuclideanSpace ℝ (Fin 15)) :=
  {v | (sourceCoordinateState v.ofLp).PosSemidef}

theorem source_coordinate_state_continuous :
    Continuous (fun v : EuclideanSpace ℝ (Fin 15) =>
      sourceCoordinateState v.ofLp) := by
  unfold sourceCoordinateState blochDensity
    sourceCoordinatesData firstBlochSum secondBlochSum correlationBlochSum
  fun_prop

theorem physical_coordinate_set_closed : IsClosed physicalCoordinateSet := by
  change IsClosed ((fun v : EuclideanSpace ℝ (Fin 15) =>
    sourceCoordinateState v.ofLp) ⁻¹' {A : PairOperator | A.PosSemidef})
  exact Matrix.posSemidef_is_closed.preimage source_coordinate_state_continuous

theorem physical_coordinate_set_nonempty : physicalCoordinateSet.Nonempty := by
  refine ⟨0, ?_⟩
  have h0 := source_coordinate_state_posSemidef (0 : Fin 15 → ℝ) (by
    intro j
    norm_num)
  simpa [physicalCoordinateSet] using h0

theorem physical_coordinate_set_convex : Convex ℝ physicalCoordinateSet := by
  intro u hu v hv a b ha hb hab
  change (sourceCoordinateState (a • u.ofLp + b • v.ofLp)).PosSemidef
  rw [source_coordinate_state_affine _ _ a b hab]
  exact hu.smul ha |>.add (hv.smul hb)


theorem exists_physical_coordinate_projection
    (x : EuclideanSpace ℝ (Fin 15)) :
    ∃ p ∈ physicalCoordinateSet,
      (‖x - p‖ = ⨅ z : physicalCoordinateSet, ‖x - z‖) ∧
      (∀ z ∈ physicalCoordinateSet, ‖x - p‖ ≤ ‖x - z‖) ∧
      ∀ z ∈ physicalCoordinateSet, ‖p - z‖ ≤ ‖x - z‖ := by
  exact exists_convex_projection_target_bound
    physical_coordinate_set_nonempty
    physical_coordinate_set_closed.isComplete
    physical_coordinate_set_convex x

theorem physical_state_coordinates_mem
    (ρ : PairOperator) (hρ : ρ.PosSemidef)
    (htr : Matrix.trace ρ = 1) :
    (WithLp.toLp 2
      (sourceStateCoordinates (firstBlochOf ρ, secondBlochOf ρ,
        correlationBlochOf ρ)) : EuclideanSpace ℝ (Fin 15)) ∈
        physicalCoordinateSet := by
  change (sourceCoordinateState
    (sourceStateCoordinates (firstBlochOf ρ, secondBlochOf ρ,
      correlationBlochOf ρ))).PosSemidef
  rw [physical_state_eq_source_coordinate_state ρ hρ htr]
  exact hρ


noncomputable def sourceFrobeniusDistance
    (u v : EuclideanSpace ℝ (Fin 15)) : ℝ :=
  Real.sqrt ((Matrix.trace
    ((sourceCoordinateState u.ofLp - sourceCoordinateState v.ofLp) *
      (sourceCoordinateState u.ofLp - sourceCoordinateState v.ofLp))).re)

theorem source_frobenius_distance_eq_half_euclidean
    (u v : EuclideanSpace ℝ (Fin 15)) :
    sourceFrobeniusDistance u v = ‖u - v‖ / 2 := by
  rw [sourceFrobeniusDistance,
    source_coordinate_difference_trace_square]
  have hvec : ‖u - v‖ ^ 2 =
      ∑ i : Fin 15, (u.ofLp i - v.ofLp i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp
  rw [← hvec]
  rw [show ‖u - v‖ ^ 2 / 4 = (‖u - v‖ / 2) ^ 2 by ring]
  rw [Real.sqrt_sq_eq_abs,
    abs_of_nonneg (div_nonneg (norm_nonneg _) (by norm_num))]


theorem physical_projection_frobenius_guarantee
    (x : EuclideanSpace ℝ (Fin 15)) :
    ∃ p ∈ physicalCoordinateSet,
      (∀ z ∈ physicalCoordinateSet,
        sourceFrobeniusDistance x p ≤ sourceFrobeniusDistance x z) ∧
      (∀ z ∈ physicalCoordinateSet,
        sourceFrobeniusDistance p z ≤ sourceFrobeniusDistance x z) := by
  obtain ⟨p, hp, hmin, hnearest, himprove⟩ :=
    exists_physical_coordinate_projection x
  refine ⟨p, hp, ?_, ?_⟩
  · intro z hz
    rw [source_frobenius_distance_eq_half_euclidean,
      source_frobenius_distance_eq_half_euclidean]
    exact div_le_div_of_nonneg_right (hnearest z hz) (by norm_num)
  · intro z hz
    rw [source_frobenius_distance_eq_half_euclidean,
      source_frobenius_distance_eq_half_euclidean]
    exact div_le_div_of_nonneg_right (himprove z hz) (by norm_num)

theorem physical_projection_trace_distance_guarantee
    (ρ : PairOperator) (hρ : ρ.PosSemidef)
    (htr : Matrix.trace ρ = 1)
    (x : EuclideanSpace ℝ (Fin 15)) :
    let v : EuclideanSpace ℝ (Fin 15) := WithLp.toLp 2
      (sourceStateCoordinates (firstBlochOf ρ, secondBlochOf ρ,
        correlationBlochOf ρ))
    ∃ p ∈ physicalCoordinateSet,
      (∀ z ∈ physicalCoordinateSet,
        sourceFrobeniusDistance x p ≤ sourceFrobeniusDistance x z) ∧
      sourceFrobeniusDistance p v ≤ sourceFrobeniusDistance x v ∧
      sourceCoordinateTraceDistance p.ofLp v.ofLp ≤
        sourceFrobeniusDistance x v := by
  let v : EuclideanSpace ℝ (Fin 15) := WithLp.toLp 2
    (sourceStateCoordinates (firstBlochOf ρ, secondBlochOf ρ,
      correlationBlochOf ρ))
  have hv : v ∈ physicalCoordinateSet :=
    physical_state_coordinates_mem ρ hρ htr
  obtain ⟨p, hp, hnearest, himprove⟩ := physical_projection_frobenius_guarantee x
  refine ⟨p, hp, hnearest, himprove v hv, ?_⟩
  have htrace := source_coordinate_trace_distance_bound p.ofLp v.ofLp
  rw [euclidean_toLp_ofLp_sub] at htrace
  rw [← source_frobenius_distance_eq_half_euclidean] at htrace
  exact htrace.trans (himprove v hv)


theorem physical_nominal_projection_error_bound
    (ρ : PairOperator) (hρ : ρ.PosSemidef)
    (htr : Matrix.trace ρ = 1)
    (D : EuclideanSpace ℝ (Fin 15) →L[ℝ] EuclideanSpace ℝ (Fin 15))
    (e : EuclideanSpace ℝ (Fin 15)) :
    let v : EuclideanSpace ℝ (Fin 15) := WithLp.toLp 2
      (sourceStateCoordinates (firstBlochOf ρ, secondBlochOf ρ,
        correlationBlochOf ρ))
    let raw := sourceInverseOperator ((sourceReadoutOperator + D) v + e)
    ∃ p : EuclideanSpace ℝ (Fin 15),
      p ∈ physicalCoordinateSet ∧
      (sourceCoordinateState p.ofLp).PosSemidef ∧
      Matrix.trace (sourceCoordinateState p.ofLp) = 1 ∧
      (∀ z ∈ physicalCoordinateSet,
        sourceFrobeniusDistance raw p ≤ sourceFrobeniusDistance raw z) ∧
      sourceFrobeniusDistance p v ≤ sourceFrobeniusDistance raw v ∧
      sourceCoordinateTraceDistance p.ofLp v.ofLp ≤
        (‖e‖ + Real.sqrt 3 * ‖D‖) / (2 * sourceLeastSingularValue) := by
  let v : EuclideanSpace ℝ (Fin 15) := WithLp.toLp 2
    (sourceStateCoordinates (firstBlochOf ρ, secondBlochOf ρ,
      correlationBlochOf ρ))
  let raw := sourceInverseOperator ((sourceReadoutOperator + D) v + e)
  obtain ⟨p, hp, hnearest, hfrob, htrace⟩ :=
    physical_projection_trace_distance_guarantee ρ hρ htr raw
  refine ⟨p, hp, hp, source_coordinate_state_trace_one p.ofLp,
    hnearest, hfrob, ?_⟩
  have hcoord := physical_nominal_readout_error_singular ρ hρ htr e D
  have hraw : sourceFrobeniusDistance raw v = ‖raw - v‖ / 2 :=
    source_frobenius_distance_eq_half_euclidean raw v
  rw [hraw] at htrace
  calc
    sourceCoordinateTraceDistance p.ofLp v.ofLp ≤ ‖raw - v‖ / 2 := htrace
    _ ≤ ((‖e‖ + Real.sqrt 3 * ‖D‖) / sourceLeastSingularValue) / 2 :=
      div_le_div_of_nonneg_right hcoord (by norm_num)
    _ = (‖e‖ + Real.sqrt 3 * ‖D‖) / (2 * sourceLeastSingularValue) := by ring

section FrobeniusMatrixNorm

open scoped Matrix.Norms.Frobenius
open Complex

/-- On Hermitian two-spin operators, Mathlib's matrix Frobenius norm is
the square root of the real trace of the square. -/
theorem hermitian_frobenius_norm_eq_sqrt_trace
    (A : PairOperator) (hA : A.IsHermitian) :
    ‖A‖ = Real.sqrt (Matrix.trace (A * A)).re := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hsym : A j i = star (A i j) := by
    have hh := congrArg (fun M : PairOperator => M j i) hA.eq
    simpa [Matrix.conjTranspose_apply] using hh.symm
  rw [hsym, Complex.star_def, RCLike.mul_conj]
  norm_cast

/-- The projection metric is exactly the standard matrix Frobenius norm. -/
theorem source_frobenius_distance_eq_matrix_norm
    (u v : EuclideanSpace ℝ (Fin 15)) :
    sourceFrobeniusDistance u v =
      ‖sourceCoordinateState u.ofLp - sourceCoordinateState v.ofLp‖ := by
  exact (hermitian_frobenius_norm_eq_sqrt_trace
    (sourceCoordinateState u.ofLp - sourceCoordinateState v.ofLp)
    (source_coordinate_difference_hermitian u.ofLp v.ofLp)).symm

end FrobeniusMatrixNorm

section PhysicalTraceDistanceCap

open Complex

theorem physical_trace_distance_le_one
    (ρ σ : PairOperator) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (htrρ : Matrix.trace ρ = 1) (htrσ : Matrix.trace σ = 1) :
    hermitianTraceNorm (ρ - σ) (hρ.isHermitian.sub hσ.isHermitian) / 2 ≤ 1 := by
  let A : PairOperator := ρ - σ
  let hA : A.IsHermitian := hρ.isHermitian.sub hσ.isHermitian
  let U : PairOperator := hA.eigenvectorUnitary
  let B : PairOperator := star U * ρ * U
  let C : PairOperator := star U * σ * U
  let L : PairOperator := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hU : star U * U = 1 := by simp [U]
  have hUU : U * star U = 1 := by simp [U]
  have hB : B.PosSemidef := hρ.conjTranspose_mul_mul_same U
  have hC : C.PosSemidef := hσ.conjTranspose_mul_mul_same U
  have hL : B - C = L := by
    calc
      B - C = star U * A * U := by
        simp [B, C, A, Matrix.mul_sub, Matrix.sub_mul]
      _ = L := by
        rw [hA.spectral_theorem]
        change star U * (U * L * star U) * U = L
        simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]
        rw [Matrix.mul_assoc, hU, Matrix.mul_one]
  have heig (i : PairIndex) :
      hA.eigenvalues i = (B i i).re - (C i i).re := by
    have hi := congrArg (fun M : PairOperator => M i i) hL
    have hr := congrArg Complex.re hi
    simpa [L, Matrix.diagonal_apply, Matrix.sub_apply] using hr.symm
  have htrB : Matrix.trace B = 1 := by
    change Matrix.trace (star U * ρ * U) = 1
    rw [Matrix.trace_mul_cycle]
    rw [hUU, Matrix.one_mul, htrρ]
  have htrC : Matrix.trace C = 1 := by
    change Matrix.trace (star U * σ * U) = 1
    rw [Matrix.trace_mul_cycle]
    rw [hUU, Matrix.one_mul, htrσ]
  have hdiagB (i : PairIndex) : 0 ≤ (B i i).re :=
    (Complex.nonneg_iff.mp hB.diag_nonneg).1
  have hdiagC (i : PairIndex) : 0 ≤ (C i i).re :=
    (Complex.nonneg_iff.mp hC.diag_nonneg).1
  have habs (i : PairIndex) :
      |hA.eigenvalues i| ≤ (B i i).re + (C i i).re := by
    rw [heig]
    exact abs_le.mpr ⟨by linarith [hdiagB i, hdiagC i],
      by linarith [hdiagB i, hdiagC i]⟩
  have hsumB : (∑ i : PairIndex, (B i i).re) = 1 := by
    have hr := congrArg Complex.re htrB
    simpa [Matrix.trace, Matrix.diag_apply, re_sum] using hr
  have hsumC : (∑ i : PairIndex, (C i i).re) = 1 := by
    have hr := congrArg Complex.re htrC
    simpa [Matrix.trace, Matrix.diag_apply, re_sum] using hr
  have hsum :
      (∑ i : PairIndex, |hA.eigenvalues i|) ≤ 2 := by
    calc
      (∑ i : PairIndex, |hA.eigenvalues i|) ≤
          ∑ i : PairIndex, ((B i i).re + (C i i).re) :=
        Finset.sum_le_sum (fun i hi => habs i)
      _ = 2 := by
        rw [Finset.sum_add_distrib, hsumB, hsumC]
        norm_num
  unfold hermitianTraceNorm
  change (∑ i : PairIndex, |hA.eigenvalues i|) / 2 ≤ 1
  linarith

theorem physical_source_trace_distance_le_one
    (u v : EuclideanSpace ℝ (Fin 15))
    (hu : u ∈ physicalCoordinateSet)
    (hv : v ∈ physicalCoordinateSet) :
    sourceCoordinateTraceDistance u.ofLp v.ofLp ≤ 1 := by
  unfold sourceCoordinateTraceDistance
  exact physical_trace_distance_le_one
    (sourceCoordinateState u.ofLp) (sourceCoordinateState v.ofLp)
    hu hv (source_coordinate_state_trace_one u.ofLp)
    (source_coordinate_state_trace_one v.ofLp)


end PhysicalTraceDistanceCap

section CompleteProjectionCorollary

open scoped Matrix.Norms.Frobenius

/-- PUB05 Corollary 7.2: the nearest positive unit-trace reconstruction
retains the Frobenius guarantee, and its trace-distance radius is capped
by the physical diameter one. -/
theorem source_physical_projection_corollary
    (ρ : PairOperator) (hρ : ρ.PosSemidef)
    (htr : Matrix.trace ρ = 1)
    (D : EuclideanSpace ℝ (Fin 15) →L[ℝ] EuclideanSpace ℝ (Fin 15))
    (e : EuclideanSpace ℝ (Fin 15)) :
    let v : EuclideanSpace ℝ (Fin 15) := WithLp.toLp 2
      (sourceStateCoordinates (firstBlochOf ρ, secondBlochOf ρ,
        correlationBlochOf ρ))
    let raw := sourceInverseOperator ((sourceReadoutOperator + D) v + e)
    sourceCoordinateState v.ofLp = ρ ∧
    ∃ p : EuclideanSpace ℝ (Fin 15),
      let projected := sourceCoordinateState p.ofLp
      let rawMatrix := sourceCoordinateState raw.ofLp
      projected.PosSemidef ∧
      Matrix.trace projected = 1 ∧
      (∀ τ : PairOperator, τ.PosSemidef → Matrix.trace τ = 1 →
        ‖rawMatrix - projected‖ ≤ ‖rawMatrix - τ‖) ∧
      ‖projected - ρ‖ ≤ ‖rawMatrix - ρ‖ ∧
      sourceCoordinateTraceDistance p.ofLp v.ofLp ≤
        min 1 ((‖e‖ + Real.sqrt 3 * ‖D‖) /
          (2 * sourceLeastSingularValue)) := by
  let v : EuclideanSpace ℝ (Fin 15) := WithLp.toLp 2
    (sourceStateCoordinates (firstBlochOf ρ, secondBlochOf ρ,
      correlationBlochOf ρ))
  let raw := sourceInverseOperator ((sourceReadoutOperator + D) v + e)
  constructor
  · exact physical_state_vector_represents_state ρ hρ htr
  obtain ⟨p, hp, hpos, htraceone, hnearest, hfrob, hbound⟩ :=
    physical_nominal_projection_error_bound ρ hρ htr D e
  refine ⟨p, hpos, htraceone, ?_, ?_, ?_⟩
  · intro τ hτ htτ
    let w : EuclideanSpace ℝ (Fin 15) := WithLp.toLp 2
      (sourceStateCoordinates (firstBlochOf τ, secondBlochOf τ,
        correlationBlochOf τ))
    have hw : w ∈ physicalCoordinateSet :=
      physical_state_coordinates_mem τ hτ htτ
    have heq : sourceCoordinateState w.ofLp = τ :=
      physical_state_vector_represents_state τ hτ htτ
    simpa only [source_frobenius_distance_eq_matrix_norm, heq] using
      hnearest w hw
  · have heq : sourceCoordinateState v.ofLp = ρ :=
      physical_state_vector_represents_state ρ hρ htr
    have hmatrix :
        ‖sourceCoordinateState p.ofLp - sourceCoordinateState v.ofLp‖ ≤
          ‖sourceCoordinateState raw.ofLp - sourceCoordinateState v.ofLp‖ := by
      simpa only [source_frobenius_distance_eq_matrix_norm] using hfrob
    simpa only [heq] using hmatrix
  · have hv : v ∈ physicalCoordinateSet :=
      physical_state_coordinates_mem ρ hρ htr
    exact le_min (physical_source_trace_distance_le_one p v hp hv) hbound

end CompleteProjectionCorollary

end Continuance.SpinReadout
