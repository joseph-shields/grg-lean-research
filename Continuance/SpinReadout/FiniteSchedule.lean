import Continuance.SpinReadout.QuarterUnitary

/-!
# PUB05 Theorem 5.1: exact finite measurement matrices

The two rational arrays below transcribe the frozen source CSV files
`measurement_matrix_exact.csv` and `inverse_matrix_exact.csv` in the
stated row and coefficient orders. Matrix identities are checked in
Lean; their link to the physical schedule is proved separately.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder

def sourceMeasurementQ : Matrix (Fin 15) (Fin 15) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (1/2 : ℚ), 0, 0, (1/2 : ℚ), 0, 0, 0, 0, 0, 0, 0, (-1/2 : ℚ), 0, (1/2 : ℚ), 0;
    0, (1/2 : ℚ), 0, 0, (1/2 : ℚ), 0, 0, 0, (1/2 : ℚ), 0, 0, 0, (-1/2 : ℚ), 0, 0;
    0, 0, (1/2 : ℚ), 0, 0, (1/2 : ℚ), 0, (-1/2 : ℚ), 0, (1/2 : ℚ), 0, 0, 0, 0, 0;
    (1/2 : ℚ), 0, 0, (1/2 : ℚ), 0, 0, 0, 0, 0, 0, (1/2 : ℚ), 0, 0, 0, (1/2 : ℚ);
    0, 0, (-1/2 : ℚ), 0, (1/2 : ℚ), 0, 0, 0, (1/2 : ℚ), (-1/2 : ℚ), 0, 0, 0, 0, 0;
    0, (1/2 : ℚ), 0, 0, 0, (1/2 : ℚ), 0, (-1/2 : ℚ), 0, 0, 0, 0, (-1/2 : ℚ), 0, 0;
    0, 0, (1/2 : ℚ), (1/2 : ℚ), 0, 0, 0, (-1/2 : ℚ), 0, 0, 0, (-1/2 : ℚ), 0, 0, 0;
    0, (1/2 : ℚ), 0, 0, (1/2 : ℚ), 0, (1/2 : ℚ), 0, 0, 0, 0, 0, 0, 0, (1/2 : ℚ);
    0, 0, (1/2 : ℚ), 0, 0, (1/2 : ℚ), (1/2 : ℚ), 0, 0, 0, (1/2 : ℚ), 0, 0, 0, 0]

def sourceInverseQ : Matrix (Fin 15) (Fin 15) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (1/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (1/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), 0, 0, 0, -1, 0, 0, 0, 1, 1;
    0, 0, 0, 0, 0, 1, 0, 1, -1, 0, -1, -1, 0, 0, 0;
    0, 0, 0, 0, -1, 0, 0, 1, 1, 0, 1, -1, 0, 0, 0;
    0, 0, -1, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, 0, 0;
    (-1/2 : ℚ), (1/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (1/2 : ℚ), (-1/2 : ℚ), 0, 0, 0, 1, 0, 0, 0, -1, 1;
    0, 0, 1, 1, 0, -1, 0, -1, 1, 0, 1, 1, -2, 0, 0;
    0, 1, 0, 0, 0, 0, 0, -1, 1, 0, 1, -1, 0, 0, 0;
    -1, 0, 1, 0, 0, -1, 2, -1, 1, 0, 1, 1, -2, 0, 0;
    (-1/2 : ℚ), (-1/2 : ℚ), (1/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (1/2 : ℚ), 0, 0, 0, 1, 0, 0, 0, 1, -1]

/-- Four even row exchanges followed by exact rational L/U factors.
The certificate is checked against the frozen measurement matrix in Lean. -/
def sourceRowPermutation : Equiv.Perm (Fin 15) :=
  Equiv.swap 6 13 * Equiv.swap 7 8 *
    Equiv.swap 9 10 * Equiv.swap 11 12

private def sourceLowerQ : Matrix (Fin 15) (Fin 15) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, (1/2 : ℚ), 0, 0, (1/2 : ℚ), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, (1/2 : ℚ), 0, 0, (1/2 : ℚ), 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, (1/2 : ℚ), 0, 0, (1/2 : ℚ), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, (-1/2 : ℚ), 0, (1/2 : ℚ), 0, 0, 0, 1, 1, 0, 0, 0, 0, 0;
    (1/2 : ℚ), 0, 0, (1/2 : ℚ), 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, (1/2 : ℚ), (1/2 : ℚ), 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0;
    0, (1/2 : ℚ), 0, 0, 0, (1/2 : ℚ), 0, 1, 0, 1, 0, 0, 1, 0, 0;
    (1/2 : ℚ), 0, 0, (1/2 : ℚ), 0, 0, 0, 0, 0, 0, 0, 1, (-1/2 : ℚ), 1, 0;
    0, 0, (1/2 : ℚ), 0, 0, (1/2 : ℚ), 1, 0, 0, 0, 1, 0, 0, 0, 1]

private def sourceUpperQ : Matrix (Fin 15) (Fin 15) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, (1/2 : ℚ), 0, 0, 0, 0, 0, 0, 0, (1/2 : ℚ);
    0, 0, 0, 0, 0, 0, 0, (-1/2 : ℚ), 0, (1/2 : ℚ), 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, (1/2 : ℚ), 0, 0, 0, (-1/2 : ℚ), 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, (-1/2 : ℚ), 0, 0, (1/2 : ℚ), 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/2 : ℚ), 0, 0, 0, (1/2 : ℚ);
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1/2 : ℚ), (-1/2 : ℚ), 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/2 : ℚ), 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]

private theorem source_lu_factorisation :
    sourceMeasurementQ.submatrix sourceRowPermutation id =
      sourceLowerQ * sourceUpperQ := by
  decide +kernel

private theorem source_lower_triangular : sourceLowerQ.IsLowerTriangular := by
  decide +kernel

private theorem source_upper_triangular : sourceUpperQ.IsUpperTriangular := by
  decide +kernel

private theorem source_row_permutation_sign :
    sourceRowPermutation.sign = 1 := by
  decide +kernel

private theorem source_lower_det : sourceLowerQ.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular sourceLowerQ source_lower_triangular]
  decide +kernel

private theorem source_upper_det :
    sourceUpperQ.det = (-1 / 128 : ℚ) := by
  rw [Matrix.det_of_isUpperTriangular source_upper_triangular]
  decide +kernel

theorem source_measurement_det :
    sourceMeasurementQ.det = (-1 / 128 : ℚ) := by
  calc
    sourceMeasurementQ.det =
        (sourceMeasurementQ.submatrix sourceRowPermutation id).det := by
          rw [Matrix.det_permute, source_row_permutation_sign]
          norm_num
    _ = (sourceLowerQ * sourceUpperQ).det := by
      rw [source_lu_factorisation]
    _ = sourceLowerQ.det * sourceUpperQ.det := Matrix.det_mul _ _
    _ = -1 / 128 := by rw [source_lower_det, source_upper_det]; ring

theorem source_inverse_left : sourceInverseQ * sourceMeasurementQ = 1 := by
  decide +kernel

theorem source_inverse_eq : sourceMeasurementQ⁻¹ = sourceInverseQ :=
  Matrix.inv_eq_left_inv source_inverse_left

theorem source_inverse_right : sourceMeasurementQ * sourceInverseQ = 1 :=
  (mul_eq_one_comm).mpr source_inverse_left

theorem source_inverse_frobenius_sq :
    (∑ i : Fin 15, ∑ j : Fin 15,
      (sourceInverseQ i j) ^ 2) = (131 / 2 : ℚ) := by
  decide +kernel

theorem source_actual_inverse_frobenius_sq :
    (∑ i : Fin 15, ∑ j : Fin 15,
      (sourceMeasurementQ⁻¹ i j) ^ 2) = (131 / 2 : ℚ) := by
  rw [source_inverse_eq]
  exact source_inverse_frobenius_sq

def sourceStateCoordinates (p : BlochData) : Fin 15 → ℝ :=
  ![p.1 0, p.1 1, p.1 2,
    p.2.1 0, p.2.1 1, p.2.1 2,
    p.2.2 0 0, p.2.2 0 1, p.2.2 0 2,
    p.2.2 1 0, p.2.2 1 1, p.2.2 1 2,
    p.2.2 2 0, p.2.2 2 1, p.2.2 2 2]

/-- The fifteen scalar means in the frozen source table, in its row
order. Each component is a separate repeated-copy mean. -/
noncomputable def sourceSchedule (p : BlochData) : Fin 15 → ℝ :=
  let a := p.1
  let b := p.2.1
  let T := p.2.2
  let I := preparedHistory 1 a b T
  let X := preparedHistory (rotationAbout (Real.pi / 2) axisX) a b T
  let Y := preparedHistory (rotationAbout (Real.pi / 2) axisY) a b T
  let Z := preparedHistory (rotationAbout (Real.pi / 2) axisZ) a b T
  ![I 0 0, I 0 1, I 0 2,
    I Real.pi 0, I Real.pi 1, I Real.pi 2,
    I (Real.pi / 2) 0, I (Real.pi / 2) 1, I (Real.pi / 2) 2,
    X (Real.pi / 2) 0, X (Real.pi / 2) 1, X (Real.pi / 2) 2,
    Y (Real.pi / 2) 0, Y (Real.pi / 2) 1,
    Z (Real.pi / 2) 2]

def sourceMeasurementR : Matrix (Fin 15) (Fin 15) ℝ :=
  fun i j => (sourceMeasurementQ i j : ℝ)

theorem source_measurement_real_det :
    sourceMeasurementR.det = (-1 / 128 : ℝ) := by
  have hM : sourceMeasurementQ.map (fun q => (q : ℝ)) =
      sourceMeasurementR := by
    ext i j
    rfl
  have h := Rat.cast_det (F := ℝ) sourceMeasurementQ
  rw [hM] at h
  calc
    sourceMeasurementR.det = (sourceMeasurementQ.det : ℝ) := h.symm
    _ = -1 / 128 := by rw [source_measurement_det]; norm_num

def sourceInverseR : Matrix (Fin 15) (Fin 15) ℝ :=
  fun i j => (sourceInverseQ i j : ℝ)

theorem source_inverse_real_left :
    sourceInverseR * sourceMeasurementR = 1 := by
  have h := congrArg
    (fun M : Matrix (Fin 15) (Fin 15) ℚ =>
      M.map (Rat.castHom ℝ)) source_inverse_left
  rw [Matrix.map_mul] at h
  have hK : sourceInverseQ.map (Rat.castHom ℝ) = sourceInverseR := by
    ext i j
    rfl
  have hM : sourceMeasurementQ.map (Rat.castHom ℝ) = sourceMeasurementR := by
    ext i j
    rfl
  rw [hK, hM] at h
  simpa using h

theorem source_inverse_real_eq :
    sourceMeasurementR⁻¹ = sourceInverseR :=
  Matrix.inv_eq_left_inv source_inverse_real_left

theorem source_real_inverse_frobenius_sq :
    (∑ i : Fin 15, ∑ j : Fin 15,
      (sourceMeasurementR⁻¹ i j) ^ 2) = (131 / 2 : ℝ) := by
  rw [source_inverse_real_eq]
  norm_num [sourceInverseR, sourceInverseQ, Fin.sum_univ_succ]

theorem source_schedule_matrix (p : BlochData) :
    sourceSchedule p =
      sourceMeasurementR.mulVec (sourceStateCoordinates p) := by
  funext i
  fin_cases i <;>
    simp only [sourceSchedule, preparedHistory, freeHistory,
      orientedCorrelation, Matrix.mul_apply] <;>
    simp [sourceMeasurementR, sourceMeasurementQ,
      sourceStateCoordinates, Matrix.mulVec, Matrix.one_apply,
      dotProduct, Fin.sum_univ_succ,
      rotationAbout, rotationAxis, axisX, axisY, axisZ,
      Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_pi, Real.sin_pi] <;>
    ring

theorem source_schedule_reconstruction (p : BlochData) :
    sourceInverseR.mulVec (sourceSchedule p) =
      sourceStateCoordinates p := by
  rw [source_schedule_matrix, Matrix.mulVec_mulVec,
    source_inverse_real_left, Matrix.one_mulVec]

def sourceCoordinatesData (v : Fin 15 → ℝ) : BlochData :=
  (![v 0, v 1, v 2],
    ![v 3, v 4, v 5],
    !![v 6, v 7, v 8;
       v 9, v 10, v 11;
       v 12, v 13, v 14])

theorem source_coordinates_data_inverse (p : BlochData) :
    sourceCoordinatesData (sourceStateCoordinates p) = p := by
  apply Prod.ext
  · funext i
    fin_cases i <;> rfl
  · apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl

theorem source_schedule_injective :
    Function.Injective sourceSchedule := by
  intro p q h
  have hv := congrArg sourceInverseR.mulVec h
  rw [source_schedule_reconstruction,
    source_schedule_reconstruction] at hv
  calc
    p = sourceCoordinatesData (sourceStateCoordinates p) :=
      (source_coordinates_data_inverse p).symm
    _ = sourceCoordinatesData (sourceStateCoordinates q) := by rw [hv]
    _ = q := source_coordinates_data_inverse q

/-- The same fifteen configurations evaluated from the actual
first-spin unitary gates, swap evolution and Pauli matrix traces. -/
noncomputable def physicalSourceSchedule
    (ρ : PairOperator) : Fin 15 → ℝ :=
  let I := physicalPreparedHistory 1 ρ
  let X := physicalPreparedHistory quarterSpinX ρ
  let Y := physicalPreparedHistory quarterSpinY ρ
  let Z := physicalPreparedHistory quarterSpinZ ρ
  ![I 0 0, I 0 1, I 0 2,
    I Real.pi 0, I Real.pi 1, I Real.pi 2,
    I (Real.pi / 2) 0, I (Real.pi / 2) 1, I (Real.pi / 2) 2,
    X (Real.pi / 2) 0, X (Real.pi / 2) 1, X (Real.pi / 2) 2,
    Y (Real.pi / 2) 0, Y (Real.pi / 2) 1,
    Z (Real.pi / 2) 2]

theorem physical_source_schedule_eq (ρ : PairOperator)
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    physicalSourceSchedule ρ =
      sourceSchedule (firstBlochOf ρ, secondBlochOf ρ,
        correlationBlochOf ρ) := by
  have hI (phase : ℝ) := physical_prepared_history_eq 1 1
    identity_pauli_represents (by simp) ρ hρ htr phase
  have hX (phase : ℝ) := physical_prepared_history_eq quarterSpinX
    (rotationAbout (Real.pi / 2) axisX)
    quarter_spin_x_represents quarter_spin_x_unitary
    ρ hρ htr phase
  have hY (phase : ℝ) := physical_prepared_history_eq quarterSpinY
    (rotationAbout (Real.pi / 2) axisY)
    quarter_spin_y_represents quarter_spin_y_unitary
    ρ hρ htr phase
  have hZ (phase : ℝ) := physical_prepared_history_eq quarterSpinZ
    (rotationAbout (Real.pi / 2) axisZ)
    quarter_spin_z_represents quarter_spin_z_unitary
    ρ hρ htr phase
  funext i
  fin_cases i <;>
    simp [physicalSourceSchedule, sourceSchedule, hI, hX, hY, hZ]

theorem physical_source_schedule_injective
    (ρ₀ ρ₁ : PairOperator)
    (hρ₀ : ρ₀.PosSemidef) (hρ₁ : ρ₁.PosSemidef)
    (htr₀ : Matrix.trace ρ₀ = 1)
    (htr₁ : Matrix.trace ρ₁ = 1)
    (h : physicalSourceSchedule ρ₀ = physicalSourceSchedule ρ₁) :
    ρ₀ = ρ₁ := by
  have hs : sourceSchedule
      (firstBlochOf ρ₀, secondBlochOf ρ₀,
        correlationBlochOf ρ₀) =
      sourceSchedule
        (firstBlochOf ρ₁, secondBlochOf ρ₁,
          correlationBlochOf ρ₁) := by
    simpa only [physical_source_schedule_eq ρ₀ hρ₀ htr₀,
      physical_source_schedule_eq ρ₁ hρ₁ htr₁] using h
  have hp := source_schedule_injective hs
  have ha : firstBlochOf ρ₀ = firstBlochOf ρ₁ :=
    congrArg (fun p : BlochData => p.1) hp
  have hb : secondBlochOf ρ₀ = secondBlochOf ρ₁ :=
    congrArg (fun p : BlochData => p.2.1) hp
  have hT : correlationBlochOf ρ₀ = correlationBlochOf ρ₁ :=
    congrArg (fun p : BlochData => p.2.2) hp
  calc
    ρ₀ = blochDensity (firstBlochOf ρ₀) (secondBlochOf ρ₀)
          (correlationBlochOf ρ₀) :=
        (hermitian_trace_one_bloch_expansion ρ₀ hρ₀.isHermitian htr₀).symm
    _ = blochDensity (firstBlochOf ρ₁) (secondBlochOf ρ₁)
          (correlationBlochOf ρ₁) := by rw [ha, hb, hT]
    _ = ρ₁ :=
      hermitian_trace_one_bloch_expansion ρ₁ hρ₁.isHermitian htr₁

noncomputable def xQuarterContrast (T : Correlation3) : Bloch3 :=
  orientedCorrelation (rotationAbout (Real.pi / 2) axisX * T)

noncomputable def yQuarterContrast (T : Correlation3) : Bloch3 :=
  orientedCorrelation (rotationAbout (Real.pi / 2) axisY * T)

noncomputable def zQuarterContrast (T : Correlation3) : Bloch3 :=
  orientedCorrelation (rotationAbout (Real.pi / 2) axisZ * T)

/-- The three diagonal inverse formulas displayed in Theorem 5.1. -/
theorem source_diagonal_inverse (T : Correlation3) :
    T 0 0 = yQuarterContrast T 1 + zQuarterContrast T 2 -
        xQuarterContrast T 0 ∧
    T 1 1 = xQuarterContrast T 0 + zQuarterContrast T 2 -
        yQuarterContrast T 1 ∧
    T 2 2 = xQuarterContrast T 0 + yQuarterContrast T 1 -
        zQuarterContrast T 2 := by
  simp only [xQuarterContrast, yQuarterContrast, zQuarterContrast,
    orientedCorrelation, Matrix.mul_apply]
  simp [rotationAbout, rotationAxis, axisX, axisY, axisZ,
    Fin.sum_univ_three, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  constructor
  · ring
  constructor
  · ring
  · ring

/-- The source's symmetric off-diagonal inverse formulas, with the
skew record's sign convention kept explicit. -/
theorem source_offdiagonal_inverse (T : Correlation3) :
    (T 0 2 + T 2 0) / 2 =
      xQuarterContrast T 1 - xQuarterContrast T 2 +
        orientedCorrelation T 2 ∧
    (T 0 1 + T 1 0) / 2 =
      orientedCorrelation T 1 - xQuarterContrast T 1 -
        xQuarterContrast T 2 ∧
    (T 1 2 + T 2 1) / 2 =
      -2 * yQuarterContrast T 0 -
        (orientedCorrelation T 1 - xQuarterContrast T 1 -
          xQuarterContrast T 2) +
        orientedCorrelation T 2 + orientedCorrelation T 0 := by
  simp only [xQuarterContrast, yQuarterContrast,
    orientedCorrelation, Matrix.mul_apply]
  simp [rotationAbout, rotationAxis, axisX, axisY,
    Fin.sum_univ_three, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  constructor
  · ring
  constructor
  · ring
  · ring

end Continuance.SpinReadout
