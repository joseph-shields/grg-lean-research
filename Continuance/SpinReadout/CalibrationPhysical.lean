import Continuance.SpinReadout.CalibrationBound
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef

/-!
# PUB05 Theorem 7.1: physical-state coordinate radius

The Pauli-product expansion is a complete orthogonal basis in the exact
four-dimensional two-spin model. Positivity and unit trace bound purity
by one, yielding the source's sharp `sqrt 3` Bloch-coordinate radius.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder

/-- A positive two-spin matrix has trace of its square equal to the sum
of squares of its nonnegative eigenvalues. -/
theorem physical_trace_square_formula (ρ : PairOperator)
    (hρ : ρ.PosSemidef) :
    Matrix.trace (ρ * ρ) =
      (∑ i : PairIndex, (hρ.isHermitian.eigenvalues i) ^ 2 : ℝ) := by
  let U : Matrix PairIndex PairIndex ℂ := hρ.isHermitian.eigenvectorUnitary
  have hU : star U * U = 1 := by
    simp [U]
  let L : Matrix PairIndex PairIndex ℂ :=
    Matrix.diagonal (fun i => (hρ.isHermitian.eigenvalues i : ℂ))
  conv_lhs => rw [hρ.isHermitian.spectral_theorem]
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


/-- Purity does not exceed one for a positive unit-trace state. -/
theorem physical_trace_square_le_one (ρ : PairOperator)
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    (Matrix.trace (ρ * ρ)).re ≤ 1 := by
  have hsumC := hρ.isHermitian.trace_eq_sum_eigenvalues
  rw [htr] at hsumC
  have hsum : (∑ i : PairIndex, hρ.isHermitian.eigenvalues i) = (1 : ℝ) := by
    have hr := congrArg Complex.re hsumC
    simpa using hr.symm
  have h_eig_le (i : PairIndex) : hρ.isHermitian.eigenvalues i ≤ 1 := by
    have hi := Finset.single_le_sum
      (fun j hj => hρ.eigenvalues_nonneg j) (Finset.mem_univ i)
    rw [hsum] at hi
    exact hi
  have hsq (i : PairIndex) : (hρ.isHermitian.eigenvalues i) ^ 2 ≤
      hρ.isHermitian.eigenvalues i := by
    have hn := hρ.eigenvalues_nonneg i
    have hu := h_eig_le i
    nlinarith
  rw [physical_trace_square_formula ρ hρ]
  simp only [Complex.ofReal_re]
  calc
    (∑ i : PairIndex, (hρ.isHermitian.eigenvalues i) ^ 2) ≤
      ∑ i : PairIndex, hρ.isHermitian.eigenvalues i :=
        Finset.sum_le_sum (fun i hi => hsq i)
    _ = 1 := hsum


/-- The complete Pauli-product trace basis resolves the quadratic trace. -/
theorem trace_square_pauli_sum (M : PairOperator) :
    Matrix.trace (M * M) =
      (∑ p : PauliPairLabel, (Matrix.trace (M * pairBasis p)) ^ 2) / 4 := by
  conv_lhs =>
    arg 1
    arg 1
    rw [← pair_pauli_reconstruction M]
  simp only [Finset.sum_mul, Matrix.trace_sum, smul_mul_assoc, Matrix.trace_smul]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Matrix.trace_mul_comm (pairBasis p) M]
  simp only [smul_eq_mul]
  ring


/-- Every Pauli-product coefficient of the source's Bloch form is the
corresponding Bloch coordinate, including the identity coefficient. -/
theorem bloch_pair_trace (a b : Bloch3) (T : Correlation3)
    (p : PauliPairLabel) :
    Matrix.trace (blochDensity a b T * pairBasis p) =
      match p.1, p.2 with
      | none, none => (1 : ℂ)
      | some i, none => (a i : ℂ)
      | none, some j => (b j : ℂ)
      | some i, some j => (T i j : ℂ) := by
  rcases p with ⟨u,v⟩
  cases u with
  | none =>
      cases v with
      | none => simpa [pairBasis, spinBasis] using bloch_density_trace_one a b T
      | some j =>
          change Matrix.trace (blochDensity a b T * secondSlot (pauliAt j)) = _
          exact bloch_density_second_trace a b T j
  | some i =>
      cases v with
      | none =>
          change Matrix.trace (blochDensity a b T * firstSlot (pauliAt i)) = _
          exact bloch_density_first_trace a b T i
      | some j =>
          change Matrix.trace (blochDensity a b T * pairPauli i j) = _
          exact bloch_density_pair_trace a b T i j


/-- The fifteen coordinates are exactly the nonidentity Pauli coefficients. -/
theorem bloch_pauli_sum_coordinates (a b : Bloch3) (T : Correlation3) :
    (∑ p : PauliPairLabel,
      (Matrix.trace (blochDensity a b T * pairBasis p)) ^ 2) =
      (1 : ℂ) + ∑ i : Fin 15, (sourceStateCoordinates (a, b, T) i : ℂ) ^ 2 := by
  simp only [bloch_pair_trace]
  simp [PauliPairLabel, Fintype.sum_prod_type, Fin.sum_univ_succ,
    sourceStateCoordinates]
  ring


/-- Positivity and unit trace imply the squared fifteen-coordinate radius
is at most three. -/
theorem physical_bloch_coordinate_square_bound (ρ : PairOperator)
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    (∑ i : Fin 15, (sourceStateCoordinates
      (firstBlochOf ρ, secondBlochOf ρ, correlationBlochOf ρ) i) ^ 2) ≤ 3 := by
  let a := firstBlochOf ρ
  let b := secondBlochOf ρ
  let T := correlationBlochOf ρ
  have hexp : blochDensity a b T = ρ :=
    hermitian_trace_one_bloch_expansion ρ hρ.isHermitian htr
  have hsum := trace_square_pauli_sum (blochDensity a b T)
  rw [bloch_pauli_sum_coordinates a b T, hexp] at hsum
  have hreal := congrArg Complex.re hsum
  simp at hreal
  simp_rw [← Complex.ofReal_pow, Complex.ofReal_re] at hreal
  have hp := physical_trace_square_le_one ρ hρ htr
  nlinarith


/-- The exact physical-state radius used in the source's calibration bound. -/
theorem physical_state_coordinate_radius (ρ : PairOperator)
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    ‖(WithLp.toLp 2 (sourceStateCoordinates
      (firstBlochOf ρ, secondBlochOf ρ, correlationBlochOf ρ)) :
        EuclideanSpace ℝ (Fin 15))‖ ≤ Real.sqrt 3 := by
  let v : EuclideanSpace ℝ (Fin 15) := WithLp.toLp 2
    (sourceStateCoordinates (firstBlochOf ρ, secondBlochOf ρ,
      correlationBlochOf ρ))
  have hsq : ‖v‖ ^ 2 ≤ 3 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact physical_bloch_coordinate_square_bound ρ hρ htr
  have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [norm_nonneg v, Real.sqrt_nonneg (3 : ℝ)]

/-- The nominal calibration estimate with the physical radius hypothesis
discharged for an arbitrary positive unit-trace two-spin state. -/
theorem physical_nominal_readout_error_bound (ρ : PairOperator)
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    (e : EuclideanSpace ℝ (Fin 15))
    (D : EuclideanSpace ℝ (Fin 15) →L[ℝ]
      EuclideanSpace ℝ (Fin 15)) :
    let v : EuclideanSpace ℝ (Fin 15) := WithLp.toLp 2
      (sourceStateCoordinates (firstBlochOf ρ, secondBlochOf ρ,
        correlationBlochOf ρ))
    ‖sourceInverseOperator ((sourceReadoutOperator + D) v + e) - v‖ ≤
      ‖sourceInverseOperator‖ * (‖e‖ + Real.sqrt 3 * ‖D‖) := by
  exact nominal_readout_physical_radius_bound _ e D
    (physical_state_coordinate_radius ρ hρ htr)

end Continuance.SpinReadout
