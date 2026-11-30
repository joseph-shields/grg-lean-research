import Continuance.SpinReadout.AllocationShots
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# PUB05 Proposition 8.1: exact physical measurements and consistency

The three extra source means are bound to the physical quarter-turn
histories and the exact rational coefficient matrix. A constructive inverse
proves that zero residual is equivalent to membership in the eighteen-mean
model column space. Surjectivity of the identity block gives residual rank
three; injectivity of the first fifteen rows gives model rank fifteen.
The physical criterion is stated for actual positive trace-one matrices.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder

abbrev ExtendedMeanIndex := Fin 15 ⊕ Fin 3

def sourceExtraQ : Matrix (Fin 3) (Fin 15) ℚ :=
  !![(-1/2 : ℚ), 0, 0, 0, 0, 1/2, 0, 0, 0, 1/2, 0, 0, 0, (-1/2 : ℚ), 0;
    0, (-1/2 : ℚ), 0, 1/2, 0, 0, 0, 0, (-1/2 : ℚ), 0, 0, 0, 0, 1/2, 0;
    (1/2 : ℚ), 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, (-1/2 : ℚ), (-1/2 : ℚ), 0, 0]

def sourceExtraR : Matrix (Fin 3) (Fin 15) ℝ :=
  fun i j => (sourceExtraQ i j : ℝ)

def sourceResidualLeftQ : Matrix (Fin 3) (Fin 15) ℚ :=
  !![0, 0, 1, 0, 0, -1, 1, -1, 0, 0, 1, 1, -1, 0, 0;
    (1/2 : ℚ), 1/2, (-1/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), 1/2,
      -1, 1, 0, 0, 0, -1, 1, 0, 0;
    (-1/2 : ℚ), 1/2, 1/2, 1/2, (-1/2 : ℚ), (-1/2 : ℚ),
      0, -1, 1, 0, 1, 0, -1, 0, 0]

theorem source_residual_left_rational_exact :
    -(sourceExtraQ * sourceInverseQ) = sourceResidualLeftQ := by
  decide +kernel

theorem source_residual_left_real_exact :
    -(sourceExtraR * sourceInverseR) =
      fun i j => (sourceResidualLeftQ i j : ℝ) := by
  funext i j
  have h := congrArg (fun A : Matrix (Fin 3) (Fin 15) ℚ => (A i j : ℝ))
    source_residual_left_rational_exact
  simpa [sourceExtraR, sourceInverseR, Matrix.mul_apply] using h

noncomputable def sourceExtraSchedule (p : BlochData) : Fin 3 → ℝ :=
  let Y := preparedHistory (rotationAbout (Real.pi / 2) axisY) p.1 p.2.1 p.2.2
  let Z := preparedHistory (rotationAbout (Real.pi / 2) axisZ) p.1 p.2.1 p.2.2
  ![Y (Real.pi / 2) 2, Z (Real.pi / 2) 0, Z (Real.pi / 2) 1]

theorem source_extra_schedule_matrix (p : BlochData) :
    sourceExtraSchedule p = sourceExtraR.mulVec (sourceStateCoordinates p) := by
  funext i
  fin_cases i <;>
    simp only [sourceExtraSchedule, preparedHistory, freeHistory,
      orientedCorrelation, Matrix.mul_apply] <;>
    simp [sourceExtraR, sourceExtraQ, sourceStateCoordinates, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ, rotationAbout,
      rotationAxis, axisY, axisZ, Real.cos_pi_div_two,
      Real.sin_pi_div_two] <;> ring

noncomputable def physicalSourceExtras (ρ : PairOperator) : Fin 3 → ℝ :=
  ![physicalPreparedHistory quarterSpinY ρ (Real.pi / 2) 2,
    physicalPreparedHistory quarterSpinZ ρ (Real.pi / 2) 0,
    physicalPreparedHistory quarterSpinZ ρ (Real.pi / 2) 1]

theorem physical_source_extras_eq (ρ : PairOperator)
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    physicalSourceExtras ρ = sourceExtraSchedule
      (firstBlochOf ρ, secondBlochOf ρ, correlationBlochOf ρ) := by
  have hY := physical_prepared_history_eq quarterSpinY
    (rotationAbout (Real.pi / 2) axisY)
    quarter_spin_y_represents quarter_spin_y_unitary ρ hρ htr
  have hZ := physical_prepared_history_eq quarterSpinZ
    (rotationAbout (Real.pi / 2) axisZ)
    quarter_spin_z_represents quarter_spin_z_unitary ρ hρ htr
  funext i
  fin_cases i <;> simp [physicalSourceExtras, sourceExtraSchedule, hY, hZ]

def sourceExtendedMatrix : Matrix ExtendedMeanIndex (Fin 15) ℝ :=
  Matrix.fromRows sourceMeasurementR sourceExtraR

noncomputable def sourceResidualMatrix : Matrix (Fin 3) ExtendedMeanIndex ℝ :=
  Matrix.fromCols (-(sourceExtraR * sourceInverseR)) 1

noncomputable def sourceResidualMap : (ExtendedMeanIndex → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  Matrix.toLin' sourceResidualMatrix

noncomputable def sourceExtendedMap : (Fin 15 → ℝ) →ₗ[ℝ] (ExtendedMeanIndex → ℝ) :=
  Matrix.toLin' sourceExtendedMatrix

theorem source_residual_apply (z : ExtendedMeanIndex → ℝ) :
    sourceResidualMap z =
      (z ∘ Sum.inr) - sourceExtraR.mulVec
        (sourceInverseR.mulVec (z ∘ Sum.inl)) := by
  simp [sourceResidualMap, Matrix.toLin'_apply, sourceResidualMatrix,
    Matrix.fromCols_mulVec, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
  abel

theorem source_extended_apply (v : Fin 15 → ℝ) :
    sourceExtendedMap v = Sum.elim (sourceMeasurementR.mulVec v) (sourceExtraR.mulVec v) := by
  simp [sourceExtendedMap, Matrix.toLin'_apply, sourceExtendedMatrix,
    Matrix.fromRows_mulVec]

theorem source_residual_model_zero (v : Fin 15 → ℝ) :
    sourceResidualMap (sourceExtendedMap v) = 0 := by
  rw [source_residual_apply, source_extended_apply]
  simp [Matrix.mulVec_mulVec, source_inverse_real_left]

theorem source_residual_invisible_shift (z : ExtendedMeanIndex → ℝ) (v : Fin 15 → ℝ) :
    sourceResidualMap (z + sourceExtendedMap v) = sourceResidualMap z := by
  rw [map_add, source_residual_model_zero, add_zero]

theorem source_residual_surjective : Function.Surjective sourceResidualMap := by
  intro r
  refine ⟨Sum.elim 0 r, ?_⟩
  rw [source_residual_apply]
  simp

theorem source_residual_rank_three :
    Module.finrank ℝ (LinearMap.range sourceResidualMap) = 3 := by
  rw [LinearMap.range_eq_top.mpr source_residual_surjective]
  simp

theorem source_residual_zero_iff (z : ExtendedMeanIndex → ℝ) :
    sourceResidualMap z = 0 ↔ ∃ v : Fin 15 → ℝ, sourceExtendedMap v = z := by
  constructor
  · intro hz
    refine ⟨sourceInverseR.mulVec (z ∘ Sum.inl), ?_⟩
    have he : z ∘ Sum.inr = sourceExtraR.mulVec
        (sourceInverseR.mulVec (z ∘ Sum.inl)) := by
      rw [source_residual_apply] at hz
      exact sub_eq_zero.mp hz
    rw [source_extended_apply]
    funext s
    cases s with
    | inl i =>
      simp [Matrix.mulVec_mulVec,
        (mul_eq_one_comm).mpr source_inverse_real_left]
    | inr i => exact (congrFun he i).symm
  · rintro ⟨v, rfl⟩
    exact source_residual_model_zero v

theorem source_residual_kernel_eq_range :
    LinearMap.ker sourceResidualMap = LinearMap.range sourceExtendedMap := by
  ext z
  exact source_residual_zero_iff z

theorem source_residual_matrix_annihilates :
    sourceResidualMatrix * sourceExtendedMatrix = 0 := by
  unfold sourceResidualMatrix sourceExtendedMatrix
  rw [Matrix.fromCols_mul_fromRows]
  simp [Matrix.neg_mul, Matrix.mul_assoc, source_inverse_real_left]

theorem source_extended_reconstruction (v : Fin 15 → ℝ) :
    sourceInverseR.mulVec (sourceExtendedMap v ∘ Sum.inl) = v := by
  rw [source_extended_apply]
  simp [Matrix.mulVec_mulVec, source_inverse_real_left]

theorem source_extended_injective : Function.Injective sourceExtendedMap := by
  intro v w h
  have hc := congrArg (fun z => sourceInverseR.mulVec (z ∘ Sum.inl)) h
  simpa only [source_extended_reconstruction] using hc

theorem source_extended_rank_fifteen :
    Module.finrank ℝ (LinearMap.range sourceExtendedMap) = 15 := by
  rw [LinearMap.finrank_range_of_inj source_extended_injective]
  simp

theorem source_extended_of_zero_residual (z : ExtendedMeanIndex → ℝ)
    (hz : sourceResidualMap z = 0) :
    sourceExtendedMap (sourceInverseR.mulVec (z ∘ Sum.inl)) = z := by
  obtain ⟨v, hv⟩ := (source_residual_zero_iff z).mp hz
  have hc := congrArg (fun z => sourceInverseR.mulVec (z ∘ Sum.inl)) hv
  rw [source_extended_reconstruction] at hc
  simpa only [← hc] using hv

noncomputable def physicalSourceExtended (ρ : PairOperator) : ExtendedMeanIndex → ℝ :=
  Sum.elim (physicalSourceSchedule ρ) (physicalSourceExtras ρ)

theorem physical_source_extended_eq (ρ : PairOperator)
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    physicalSourceExtended ρ = sourceExtendedMap (sourceStateCoordinates
      (firstBlochOf ρ, secondBlochOf ρ, correlationBlochOf ρ)) := by
  rw [physicalSourceExtended, physical_source_schedule_eq ρ hρ htr,
    physical_source_extras_eq ρ hρ htr, source_schedule_matrix,
    source_extra_schedule_matrix, source_extended_apply]

theorem source_physical_consistency_iff (z : ExtendedMeanIndex → ℝ) :
    (∃ ρ : PairOperator, ρ.PosSemidef ∧ Matrix.trace ρ = 1 ∧
      physicalSourceExtended ρ = z) ↔
    sourceResidualMap z = 0 ∧
      (sourceCoordinateState (sourceInverseR.mulVec (z ∘ Sum.inl))).PosSemidef := by
  constructor
  · rintro ⟨ρ, hρ, htr, hz⟩
    let v := sourceStateCoordinates (firstBlochOf ρ, secondBlochOf ρ, correlationBlochOf ρ)
    have hv : sourceExtendedMap v = z := by
      rw [← physical_source_extended_eq ρ hρ htr]
      exact hz
    have hc : sourceInverseR.mulVec (z ∘ Sum.inl) = v := by
      rw [← hv, source_extended_reconstruction]
    refine ⟨(source_residual_zero_iff z).mpr ⟨v, hv⟩, ?_⟩
    rw [hc]
    rw [physical_state_eq_source_coordinate_state ρ hρ htr]
    exact hρ
  · rintro ⟨hz, hp⟩
    let v := sourceInverseR.mulVec (z ∘ Sum.inl)
    refine ⟨sourceCoordinateState v, hp, source_coordinate_state_trace_one v, ?_⟩
    rw [physical_source_extended_eq _ hp (source_coordinate_state_trace_one v),
      source_coordinate_state_coordinates]
    exact source_extended_of_zero_residual z hz

end Continuance.SpinReadout
