import Continuance.SpinReadout.PreparationUnitary

/-!
# PUB05 Theorem 4.2: explicit first-spin preparation gates

Witness matrices for the identity and three positive quarter-turns.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder

theorem identity_pauli_represents :
    PauliRepresents (1 : SpinOperator) (1 : Correlation3) := by
  intro i
  simp [Matrix.one_apply]

noncomputable def quarterScale : ℂ := (Real.sqrt 2 / 2 : ℝ)

private theorem quarter_scale_sq : quarterScale ^ 2 = (1 / 2 : ℂ) := by
  have h : (Real.sqrt 2 / 2 : ℝ) ^ 2 = 1 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  change ((↑(Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2) = 1 / 2
  have hc := congrArg (fun r : ℝ => (r : ℂ)) h
  simpa [quarterScale] using hc

private theorem quarter_scale_conj_mul_two :
    (starRingEnd ℂ) quarterScale * quarterScale * 2 = 1 := by
  change star quarterScale * quarterScale * 2 = 1
  have hreal : star quarterScale = quarterScale := by simp [quarterScale]
  rw [hreal, ← pow_two, quarter_scale_sq]
  norm_num

private theorem quarter_scale_conj_mul_two_I :
    (starRingEnd ℂ) quarterScale * Complex.I * quarterScale * 2 =
      Complex.I := by
  calc
    _ = ((starRingEnd ℂ) quarterScale * quarterScale * 2) * Complex.I := by ring
    _ = Complex.I := by rw [quarter_scale_conj_mul_two, one_mul]

private theorem quarter_scale_plus_I_square :
    (starRingEnd ℂ) quarterScale * (1 + Complex.I) *
      (quarterScale * (1 + Complex.I)) = Complex.I := by
  calc
    _ = ((starRingEnd ℂ) quarterScale * quarterScale * 2) * Complex.I := by
      ring_nf
      simp [Complex.I_sq]
    _ = Complex.I := by rw [quarter_scale_conj_mul_two, one_mul]

noncomputable def quarterSpinX : SpinOperator :=
  quarterScale • ![![1, -Complex.I], ![-Complex.I, 1]]

theorem quarter_spin_x_unitary :
    quarterSpinX.conjTranspose * quarterSpinX = 1 := by
  ext i j
  change (∑ k : Fin 2, quarterSpinX.conjTranspose i k * quarterSpinX k j) =
    (1 : SpinOperator) i j
  simp_rw [Matrix.conjTranspose_apply]
  have hreal : star quarterScale = quarterScale := by simp [quarterScale]
  fin_cases i <;> fin_cases j <;>
    simp [quarterSpinX, Fin.sum_univ_two, Complex.conj_I,
      hreal, mul_assoc, ← pow_two, quarter_scale_sq] <;>
    ring_nf <;> norm_num [Complex.I_sq, quarter_scale_sq]

theorem quarter_spin_x_represents :
    PauliRepresents quarterSpinX
      (rotationAbout (Real.pi / 2) axisX) := by
  intro i
  have hreal : star quarterScale = quarterScale := by simp [quarterScale]
  fin_cases i <;>
    simp [rotationAbout, rotationAxis, axisX, pauliAt,
      Fin.sum_univ_three, Real.cos_pi_div_two,
      Real.sin_pi_div_two] <;>
    (ext p q
     try rw [show (-pauliZ) p q = -(pauliZ p q) from rfl]
     simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
     fin_cases p <;> fin_cases q <;>
       simp [quarterSpinX, pauliX, pauliY, pauliZ,
         Fin.sum_univ_two, Complex.conj_I, hreal] <;>
       ring_nf <;> norm_num [Complex.I_sq, quarter_scale_sq,
         Matrix.neg_apply] <;> ring)

noncomputable def quarterSpinY : SpinOperator :=
  ![![quarterScale, -quarterScale], ![quarterScale, quarterScale]]

theorem quarter_spin_y_unitary :
    quarterSpinY.conjTranspose * quarterSpinY = 1 := by
  ext i j
  change (∑ k : Fin 2, quarterSpinY.conjTranspose i k * quarterSpinY k j) =
    (1 : SpinOperator) i j
  simp_rw [Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [quarterSpinY, Fin.sum_univ_two] <;>
    ring_nf <;>
    exact quarter_scale_conj_mul_two

theorem quarter_spin_y_represents :
    PauliRepresents quarterSpinY
      (rotationAbout (Real.pi / 2) axisY) := by
  intro i
  fin_cases i <;>
    simp [rotationAbout, rotationAxis, axisY, pauliAt,
      Fin.sum_univ_three, Real.cos_pi_div_two,
      Real.sin_pi_div_two] <;>
    (ext p q
     try rw [show (-pauliX) p q = -(pauliX p q) from rfl]
     try rw [show (-pauliZ) p q = -(pauliZ p q) from rfl]
     simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
     fin_cases p <;> fin_cases q <;>
       simp [quarterSpinY, pauliX, pauliY, pauliZ,
         Fin.sum_univ_two] <;>
       try ring_nf <;> norm_num [Complex.I_sq, quarter_scale_sq] <;>
       first | exact quarter_scale_conj_mul_two | exact quarter_scale_conj_mul_two_I)

noncomputable def quarterSpinZ : SpinOperator :=
  ![![quarterScale * (1 - Complex.I), 0],
    ![0, quarterScale * (1 + Complex.I)]]

theorem quarter_spin_z_unitary :
    quarterSpinZ.conjTranspose * quarterSpinZ = 1 := by
  ext i j
  change (∑ k : Fin 2, quarterSpinZ.conjTranspose i k * quarterSpinZ k j) =
    (1 : SpinOperator) i j
  simp_rw [Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [quarterSpinZ, Fin.sum_univ_two, Complex.conj_I] <;>
    ring_nf <;> norm_num [Complex.I_sq, quarter_scale_sq] <;>
    simpa [mul_two] using quarter_scale_conj_mul_two

theorem quarter_spin_z_represents :
    PauliRepresents quarterSpinZ
      (rotationAbout (Real.pi / 2) axisZ) := by
  intro i
  fin_cases i <;>
    simp [rotationAbout, rotationAxis, axisZ, pauliAt,
      Fin.sum_univ_three, Real.cos_pi_div_two,
      Real.sin_pi_div_two] <;>
    (ext p q
     try rw [show (-pauliY) p q = -(pauliY p q) from rfl]
     simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
     fin_cases p <;> fin_cases q <;>
       simp [quarterSpinZ, pauliX, pauliY, pauliZ,
         Fin.sum_univ_two, Complex.conj_I] <;>
       try ring_nf <;> norm_num [Complex.I_sq, quarter_scale_sq] <;>
       first | exact quarter_scale_conj_mul_two |
         exact quarter_scale_conj_mul_two_I |
         exact quarter_scale_plus_I_square |
         simpa [mul_two] using quarter_scale_conj_mul_two)

def quarterAxes : Fin 3 → Bloch3 := ![axisX, axisY, axisZ]

noncomputable def quarterSpin : Fin 3 → SpinOperator :=
  ![quarterSpinX, quarterSpinY, quarterSpinZ]

theorem quarter_spin_unitary (j : Fin 3) :
    (quarterSpin j).conjTranspose * quarterSpin j = 1 := by
  fin_cases j
  · exact quarter_spin_x_unitary
  · exact quarter_spin_y_unitary
  · exact quarter_spin_z_unitary

theorem quarter_spin_represents (j : Fin 3) :
    PauliRepresents (quarterSpin j)
      (rotationAbout (Real.pi / 2) (quarterAxes j)) := by
  fin_cases j
  · exact quarter_spin_x_represents
  · exact quarter_spin_y_represents
  · exact quarter_spin_z_represents

theorem quarter_axes_unit (j : Fin 3) :
    squaredLength3 (quarterAxes j) = 1 := by
  fin_cases j <;>
    simp [quarterAxes, axisX, axisY, axisZ,
      squaredLength3, Fin.sum_univ_three]

theorem quarter_axes_independent :
    LinearIndependent ℝ quarterAxes := by
  have hf : axisFrame quarterAxes = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axisFrame, quarterAxes, axisX, axisY, axisZ]
  have hu : IsUnit (axisFrame quarterAxes) := by rw [hf]; exact isUnit_one
  have hc : LinearIndependent ℝ (axisFrame quarterAxes).col :=
    Matrix.linearIndependent_cols_iff_isUnit.mpr hu
  have heq : (axisFrame quarterAxes).col = quarterAxes := by
    funext j i
    rfl
  rwa [heq] at hc

/-- Identity and the three explicit first-spin quarter-turn gates
separate arbitrary positive unit-trace two-spin states from their
complete physical first-spin vector histories. -/
theorem four_unitary_physical_histories_injective
    (ρ₁ ρ₂ : PairOperator)
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef)
    (htr₁ : Matrix.trace ρ₁ = 1)
    (htr₂ : Matrix.trace ρ₂ = 1)
    (hidentity : ∀ phase,
      physicalPreparedHistory 1 ρ₁ phase =
        physicalPreparedHistory 1 ρ₂ phase)
    (hquarter : ∀ j phase,
      physicalPreparedHistory (quarterSpin j) ρ₁ phase =
        physicalPreparedHistory (quarterSpin j) ρ₂ phase) :
    ρ₁ = ρ₂ := by
  exact four_represented_unitary_histories_injective
    quarterAxes (fun _ => Real.pi / 2)
    quarter_axes_unit
    (by intro j; simp [Real.sin_pi_div_two])
    quarter_axes_independent quarterSpin
    quarter_spin_represents quarter_spin_unitary
    ρ₁ ρ₂ hρ₁ hρ₂ htr₁ htr₂ hidentity hquarter

end Continuance.SpinReadout
