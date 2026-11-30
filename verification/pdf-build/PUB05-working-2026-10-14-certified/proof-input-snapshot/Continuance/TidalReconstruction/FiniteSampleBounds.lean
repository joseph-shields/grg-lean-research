import Continuance.TidalReconstruction.JointBounds
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# Finite sampling and uniform-norm instability for PUB03 Proposition 9.1

The scalar family is the source's explicit high-frequency counterexample.
The finite-sample construction is a separate obligation.
-/

namespace Continuance.TidalReconstruction

open scoped MatrixOrder Matrix.Norms.L2Operator

variable {dimension : ℕ}

/-- The scalar form of the material pencil after whitening. -/
noncomputable def scalarReconstructedTide (gram first second : ℝ) : ℝ :=
  first ^ 2 / (4 * gram ^ 2) - second / (2 * gram)

/-- For a positive scalar Jacobi scale, the reconstructed tide is -s''/s. -/
theorem scalar_reconstructed_tide_of_scale
    (scale velocity acceleration : ℝ) (scale_ne : scale ≠ 0) :
    scalarReconstructedTide (scale ^ 2) (2 * scale * velocity)
      (2 * (velocity ^ 2 + scale * acceleration)) =
        -acceleration / scale := by
  unfold scalarReconstructedTide
  field_simp
  ring

/-- The paper's oscillating scale with a positive real frequency. -/
noncomputable def oscillatingScale (frequency time : ℝ) : ℝ :=
  1 + (1 - Real.cos (frequency * time)) / frequency

/-- The high-frequency family is smooth, including at zero frequency. -/
theorem oscillating_scale_smooth (frequency : ℝ) :
    ContDiff ℝ ⊤ (oscillatingScale frequency) := by
  have argument : ContDiff ℝ ⊤ (fun time : ℝ => frequency * time) :=
    contDiff_const.mul contDiff_id
  have cosine : ContDiff ℝ ⊤
      (fun time : ℝ => Real.cos (frequency * time)) :=
    Real.contDiff_cos.comp argument
  have numerator : ContDiff ℝ ⊤
      (fun time : ℝ => 1 - Real.cos (frequency * time)) :=
    contDiff_const.sub cosine
  have quotient : ContDiff ℝ ⊤
      (fun time : ℝ => (1 - Real.cos (frequency * time)) / frequency) := by
    simpa only [div_eq_mul_inv] using numerator.mul contDiff_const
  change ContDiff ℝ ⊤
    (fun time : ℝ => 1 + (1 - Real.cos (frequency * time)) / frequency)
  exact contDiff_const.add quotient

/-- The first derivative of the oscillating scale is its velocity record. -/
theorem oscillating_scale_hasDerivAt (frequency time : ℝ)
    (frequency_ne : frequency ≠ 0) :
    HasDerivAt (oscillatingScale frequency)
      (Real.sin (frequency * time)) time := by
  have argument : HasDerivAt (fun t : ℝ => frequency * t) frequency time := by
    convert (hasDerivAt_id time).const_mul frequency using 1 <;> simp
  have cosine := (Real.hasDerivAt_cos (frequency * time)).comp time argument
  have quotient := ((cosine.const_sub 1).div_const frequency).const_add 1
  convert quotient using 1
  · ext t; rfl
  · field_simp

/-- Its second derivative is frequency times cosine, as in the source. -/
theorem oscillating_velocity_hasDerivAt (frequency time : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (frequency * t))
      (frequency * Real.cos (frequency * time)) time := by
  have argument : HasDerivAt (fun t : ℝ => frequency * t) frequency time := by
    convert (hasDerivAt_id time).const_mul frequency using 1 <;> simp
  simpa only [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_sin (frequency * time)).comp time argument

/-- The frequency family stays positive at every time. -/
theorem oscillating_scale_ge_one (frequency time : ℝ)
    (frequency_positive : 0 < frequency) :
    1 ≤ oscillatingScale frequency time := by
  unfold oscillatingScale
  have numerator_nonnegative : 0 ≤ 1 - Real.cos (frequency * time) := by
    linarith [Real.cos_le_one (frequency * time)]
  have quotient_nonnegative :
      0 ≤ (1 - Real.cos (frequency * time)) / frequency :=
    div_nonneg numerator_nonnegative (le_of_lt frequency_positive)
  linarith

/-- The scalar Gram history differs from the constant history by at most
4/f+4/f² uniformly over the entire real line. -/
theorem oscillating_gram_uniform_bound (frequency time : ℝ)
    (frequency_positive : 0 < frequency) :
    |(oscillatingScale frequency time) ^ 2 - 1| ≤
      4 / frequency + 4 / frequency ^ 2 := by
  let increment := (1 - Real.cos (frequency * time)) / frequency
  have increment_nonnegative : 0 ≤ increment := by
    dsimp [increment]
    exact div_nonneg (by linarith [Real.cos_le_one (frequency * time)])
      (le_of_lt frequency_positive)
  have increment_upper : increment ≤ 2 / frequency := by
    dsimp [increment]
    apply (div_le_div_iff₀ frequency_positive frequency_positive).mpr
    nlinarith [Real.neg_one_le_cos (frequency * time)]
  have upper_nonnegative : 0 ≤ 2 / frequency := by positivity
  have square_upper : increment ^ 2 ≤ (2 / frequency) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr increment_upper)
      (add_nonneg upper_nonnegative increment_nonnegative)]
  have hscale : oscillatingScale frequency time = 1 + increment := rfl
  rw [hscale, abs_of_nonneg (by nlinarith [sq_nonneg increment])]
  have square_div : (2 / frequency) ^ 2 = 4 / frequency ^ 2 := by ring
  rw [square_div] at square_upper
  have linear_upper : 2 * increment ≤ 4 / frequency := by
    calc
      2 * increment ≤ 2 * (2 / frequency) := by gcongr
      _ = 4 / frequency := by ring
  nlinarith

/-- At time zero the family has the source's growing tidal value. -/
theorem oscillating_tide_at_zero (frequency : ℝ) :
    scalarReconstructedTide
      ((oscillatingScale frequency 0) ^ 2)
      (2 * oscillatingScale frequency 0 * 0)
      (2 * (0 ^ 2 + oscillatingScale frequency 0 * frequency)) =
        -frequency := by
  have scale_zero : oscillatingScale frequency 0 = 1 := by
    simp [oscillatingScale]
  rw [scale_zero]
  norm_num [scalarReconstructedTide]

/-- Arbitrarily small uniform Gram error coexists with a tidal error of
at least one at zero. This is the quantitative discontinuity witness. -/
theorem oscillating_gram_instability_witness (tolerance : ℝ)
    (tolerance_positive : 0 < tolerance) :
    ∃ frequency : ℝ, 1 ≤ frequency ∧
      (∀ time : ℝ,
        |(oscillatingScale frequency time) ^ 2 - 1| < tolerance) ∧
      1 ≤ |scalarReconstructedTide
        ((oscillatingScale frequency 0) ^ 2)
        (2 * oscillatingScale frequency 0 * 0)
        (2 * (0 ^ 2 + oscillatingScale frequency 0 * frequency))| := by
  let frequency := 1 + 8 / tolerance
  have frequency_ge_one : 1 ≤ frequency := by
    dsimp [frequency]
    have h : 0 ≤ 8 / tolerance := by positivity
    linarith
  have frequency_positive : 0 < frequency := by linarith
  have frequency_le_sq : frequency ≤ frequency ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr frequency_ge_one)
      (le_of_lt frequency_positive)]
  have inverse_square_le : 4 / frequency ^ 2 ≤ 4 / frequency :=
    div_le_div_of_nonneg_left (by norm_num) frequency_positive frequency_le_sq
  have total_small : 8 / frequency < tolerance := by
    apply (div_lt_iff₀ frequency_positive).mpr
    dsimp [frequency]
    have tolerance_ne : tolerance ≠ 0 := ne_of_gt tolerance_positive
    field_simp
    nlinarith
  refine ⟨frequency, frequency_ge_one, ?_, ?_⟩
  · intro time
    calc
      |(oscillatingScale frequency time) ^ 2 - 1| ≤
          4 / frequency + 4 / frequency ^ 2 :=
        oscillating_gram_uniform_bound frequency time frequency_positive
      _ ≤ 4 / frequency + 4 / frequency := by
        simpa only [add_comm] using add_le_add_left inverse_square_le (4 / frequency)
      _ = 8 / frequency := by ring
      _ < tolerance := total_small
  · rw [oscillating_tide_at_zero, abs_neg,
      abs_of_nonneg (le_of_lt frequency_positive)]
    exact frequency_ge_one

/-- No positive uniform Gram tolerance can force unit tidal accuracy even
within this smooth positive one-parameter family. -/
theorem oscillating_inverse_not_uniformly_stable :
    ¬ ∃ tolerance : ℝ, 0 < tolerance ∧
      ∀ frequency : ℝ, 1 ≤ frequency →
        (∀ time : ℝ,
          |(oscillatingScale frequency time) ^ 2 - 1| < tolerance) →
        |scalarReconstructedTide
          ((oscillatingScale frequency 0) ^ 2)
          (2 * oscillatingScale frequency 0 * 0)
          (2 * (0 ^ 2 + oscillatingScale frequency 0 * frequency))| < 1 := by
  rintro ⟨tolerance, tolerance_positive, stable⟩
  obtain ⟨frequency, frequency_ge_one, gram_close, tide_large⟩ :=
    oscillating_gram_instability_witness tolerance tolerance_positive
  exact (not_lt_of_ge tide_large) (stable frequency frequency_ge_one gram_close)

/-- A squared polynomial root kills the value and first derivative,
while the second derivative detects the remaining factor. -/
theorem squared_root_polynomial_jet (sample : ℝ) (remaining : Polynomial ℝ) :
    Polynomial.eval sample ((Polynomial.X - Polynomial.C sample) ^ 2 * remaining) = 0 ∧
    Polynomial.eval sample
      (Polynomial.derivative ((Polynomial.X - Polynomial.C sample) ^ 2 * remaining)) = 0 ∧
    Polynomial.eval sample
      (Polynomial.derivative
        (Polynomial.derivative ((Polynomial.X - Polynomial.C sample) ^ 2 * remaining))) =
        2 * Polynomial.eval sample remaining := by
  constructor
  · simp
  constructor
  · simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
  · simp [Polynomial.derivative_mul, Polynomial.derivative_pow]

/-- The squared sample polynomial used by the manuscript. -/
noncomputable def finiteSamplePolynomial (samples : Finset ℝ) : Polynomial ℝ := by
  classical
  exact ∏ time ∈ samples, (Polynomial.X - Polynomial.C time) ^ 2

/-- At each listed time the polynomial and its first derivative vanish,
but its second derivative is strictly positive. -/
theorem finite_sample_polynomial_jet (samples : Finset ℝ)
    (sample : ℝ) (member : sample ∈ samples) :
    Polynomial.eval sample (finiteSamplePolynomial samples) = 0 ∧
    Polynomial.eval sample (Polynomial.derivative (finiteSamplePolynomial samples)) = 0 ∧
    0 < Polynomial.eval sample
      (Polynomial.derivative (Polynomial.derivative (finiteSamplePolynomial samples))) := by
  classical
  let remaining : Polynomial ℝ :=
    ∏ time ∈ samples.erase sample, (Polynomial.X - Polynomial.C time) ^ 2
  have factor : finiteSamplePolynomial samples =
      (Polynomial.X - Polynomial.C sample) ^ 2 * remaining := by
    exact (Finset.mul_prod_erase samples
      (fun time : ℝ => (Polynomial.X - Polynomial.C time) ^ 2) member).symm
  have remaining_positive : 0 < Polynomial.eval sample remaining := by
    change 0 < Polynomial.eval sample
      (∏ time ∈ samples.erase sample,
        (Polynomial.X - Polynomial.C time) ^ 2)
    rw [Polynomial.eval_prod]
    apply Finset.prod_pos
    intro time in_erase
    have different : time ≠ sample := (Finset.mem_erase.mp in_erase).1
    simp only [Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm different))
  rw [factor]
  obtain ⟨value_zero, first_zero, second_value⟩ :=
    squared_root_polynomial_jet sample remaining
  exact ⟨value_zero, first_zero, by rw [second_value]; positivity⟩

/-- A smooth scalar scale that matches the constant history at every
chosen sample while changing its second derivative. -/
noncomputable def finiteSampleScale (samples : Finset ℝ) (amplitude time : ℝ) : ℝ :=
  1 + amplitude * Polynomial.eval time (finiteSamplePolynomial samples)

/-- The finite-sample scale is smooth on the whole real line. -/
theorem finite_sample_scale_smooth (samples : Finset ℝ) (amplitude : ℝ) :
    ContDiff ℝ ⊤ (finiteSampleScale samples amplitude) := by
  have polynomial_smooth : ContDiff ℝ ⊤
      (fun time : ℝ => Polynomial.eval time (finiteSamplePolynomial samples)) := by
    have h := (finiteSamplePolynomial samples).contDiff_aeval (𝕜 := ℝ) ⊤
    have heq : (fun time : ℝ => Polynomial.aeval time
        (finiteSamplePolynomial samples)) =
        (fun time : ℝ => Polynomial.eval time
          (finiteSamplePolynomial samples)) := by
      funext time
      exact congrFun (Polynomial.coe_aeval_eq_eval time) _
    rw [heq] at h
    exact h
  have scaled : ContDiff ℝ ⊤
      (fun time : ℝ => amplitude *
        Polynomial.eval time (finiteSamplePolynomial samples)) :=
    contDiff_const.mul polynomial_smooth
  change ContDiff ℝ ⊤
    (fun time : ℝ => 1 + amplitude *
      Polynomial.eval time (finiteSamplePolynomial samples))
  exact contDiff_const.add scaled

noncomputable def finiteSampleVelocity
    (samples : Finset ℝ) (amplitude time : ℝ) : ℝ :=
  amplitude * Polynomial.eval time (Polynomial.derivative (finiteSamplePolynomial samples))

noncomputable def finiteSampleAcceleration
    (samples : Finset ℝ) (amplitude time : ℝ) : ℝ :=
  amplitude * Polynomial.eval time
    (Polynomial.derivative (Polynomial.derivative (finiteSamplePolynomial samples)))

theorem finite_sample_scale_hasDerivAt (samples : Finset ℝ)
    (amplitude time : ℝ) :
    HasDerivAt (finiteSampleScale samples amplitude)
      (finiteSampleVelocity samples amplitude time) time := by
  have polynomial_derivative := (finiteSamplePolynomial samples).hasDerivAt time
  have scaled := polynomial_derivative.const_mul amplitude
  change HasDerivAt
    (fun x : ℝ => 1 + amplitude * Polynomial.eval x (finiteSamplePolynomial samples))
    (amplitude * Polynomial.eval time
      (Polynomial.derivative (finiteSamplePolynomial samples))) time
  exact scaled.const_add 1

theorem finite_sample_velocity_hasDerivAt (samples : Finset ℝ)
    (amplitude time : ℝ) :
    HasDerivAt (finiteSampleVelocity samples amplitude)
      (finiteSampleAcceleration samples amplitude time) time := by
  have polynomial_derivative :=
    ((finiteSamplePolynomial samples).derivative).hasDerivAt time
  change HasDerivAt
    (fun x : ℝ => amplitude * Polynomial.eval x
      (Polynomial.derivative (finiteSamplePolynomial samples)))
    (amplitude * Polynomial.eval time
      (Polynomial.derivative (Polynomial.derivative (finiteSamplePolynomial samples)))) time
  exact polynomial_derivative.const_mul amplitude

theorem finite_sample_scale_ge_one (samples : Finset ℝ)
    (amplitude time : ℝ) (amplitude_nonnegative : 0 ≤ amplitude) :
    1 ≤ finiteSampleScale samples amplitude time := by
  have polynomial_nonnegative :
      0 ≤ Polynomial.eval time (finiteSamplePolynomial samples) := by
    classical
    unfold finiteSamplePolynomial
    rw [Polynomial.eval_prod]
    apply Finset.prod_nonneg
    intro value member
    simp only [Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    exact sq_nonneg _
  unfold finiteSampleScale
  nlinarith [mul_nonneg amplitude_nonnegative polynomial_nonnegative]

/-- The sample data agree through first order, but the nonconstant scale
has positive second derivative at every chosen sample. -/
theorem finite_sample_scale_jet (samples : Finset ℝ) (sample amplitude : ℝ)
    (member : sample ∈ samples) (amplitude_positive : 0 < amplitude) :
    finiteSampleScale samples amplitude sample = 1 ∧
    finiteSampleVelocity samples amplitude sample = 0 ∧
    0 < finiteSampleAcceleration samples amplitude sample := by
  obtain ⟨value_zero, first_zero, second_positive⟩ :=
    finite_sample_polynomial_jet samples sample member
  refine ⟨?_, ?_, ?_⟩
  · simp [finiteSampleScale, value_zero]
  · simp [finiteSampleVelocity, first_zero]
  · exact mul_pos amplitude_positive second_positive

/-- Gram history and its two actual derivatives for the scalar scale. -/
noncomputable def finiteSampleGram (samples : Finset ℝ)
    (amplitude time : ℝ) : ℝ :=
  (finiteSampleScale samples amplitude time) ^ 2

noncomputable def finiteSampleGramFirst (samples : Finset ℝ)
    (amplitude time : ℝ) : ℝ :=
  2 * finiteSampleScale samples amplitude time *
    finiteSampleVelocity samples amplitude time

noncomputable def finiteSampleGramSecond (samples : Finset ℝ)
    (amplitude time : ℝ) : ℝ :=
  2 * (finiteSampleVelocity samples amplitude time ^ 2 +
    finiteSampleScale samples amplitude time *
      finiteSampleAcceleration samples amplitude time)

theorem finite_sample_gram_hasDerivAt (samples : Finset ℝ)
    (amplitude time : ℝ) :
    HasDerivAt (finiteSampleGram samples amplitude)
      (finiteSampleGramFirst samples amplitude time) time := by
  have h := (finite_sample_scale_hasDerivAt samples amplitude time).pow 2
  convert h using 1
  · rfl
  · unfold finiteSampleGramFirst
    ring

theorem finite_sample_gram_first_hasDerivAt (samples : Finset ℝ)
    (amplitude time : ℝ) :
    HasDerivAt (finiteSampleGramFirst samples amplitude)
      (finiteSampleGramSecond samples amplitude time) time := by
  have hs := finite_sample_scale_hasDerivAt samples amplitude time
  have hv := finite_sample_velocity_hasDerivAt samples amplitude time
  have hproduct := hs.mul hv
  have hscaled := hproduct.const_mul (2 : ℝ)
  convert hscaled using 1
  · ext t; simp [finiteSampleGramFirst, Pi.mul_apply]; ring
  · unfold finiteSampleGramSecond
    ring

/-- The scalar Gram histories are positive and agree with the constant
history through first order at every listed time, while their tidal values
differ strictly. -/
theorem finite_sample_scalar_ambiguity (samples : Finset ℝ)
    (amplitude : ℝ) (amplitude_positive : 0 < amplitude) :
    (∀ time : ℝ, 0 < finiteSampleGram samples amplitude time) ∧
    ∀ sample ∈ samples,
      finiteSampleGram samples amplitude sample = 1 ∧
      finiteSampleGramFirst samples amplitude sample = 0 ∧
      scalarReconstructedTide
        (finiteSampleGram samples amplitude sample)
        (finiteSampleGramFirst samples amplitude sample)
        (finiteSampleGramSecond samples amplitude sample) < 0 := by
  constructor
  · intro time
    unfold finiteSampleGram
    exact sq_pos_of_pos (lt_of_lt_of_le (by norm_num)
      (finite_sample_scale_ge_one samples amplitude time
        (le_of_lt amplitude_positive)))
  intro sample member
  obtain ⟨scale_one, velocity_zero, acceleration_positive⟩ :=
    finite_sample_scale_jet samples sample amplitude member amplitude_positive
  have tide_formula := scalar_reconstructed_tide_of_scale
    (finiteSampleScale samples amplitude sample)
    (finiteSampleVelocity samples amplitude sample)
    (finiteSampleAcceleration samples amplitude sample) (by rw [scale_one]; norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simp [finiteSampleGram, scale_one]
  · simp [finiteSampleGramFirst, velocity_zero]
  · change scalarReconstructedTide
      ((finiteSampleScale samples amplitude sample) ^ 2)
      (2 * finiteSampleScale samples amplitude sample *
        finiteSampleVelocity samples amplitude sample)
      (2 * (finiteSampleVelocity samples amplitude sample ^ 2 +
        finiteSampleScale samples amplitude sample *
          finiteSampleAcceleration samples amplitude sample)) < 0
    rw [tide_formula, scale_one]
    exact div_neg_of_neg_of_pos (by linarith) (by norm_num)

/-- At a sample with constant Gram value and first derivative, the
matrix reconstruction reads the second derivative directly. -/
theorem sampled_scalar_matrix_tide (acceleration : ℝ) :
    reconstructedTide (1 : Matrix (Fin dimension) (Fin dimension) ℝ)
      0 ((2 * acceleration) • (1 : Matrix (Fin dimension) (Fin dimension) ℝ)) 0 =
        (-acceleration) • (1 : Matrix (Fin dimension) (Fin dimension) ℝ) := by
  simp [reconstructedTide, positiveGramInverseSqrt, materialTidalForm,
    CFC.sqrt_one, smul_smul]

/-- Scalar identity-matrix motions have the stated Gram and zero skew
record, so the constructed histories are genuine Jacobi motion data. -/
theorem scalar_motion_gram_and_zero_skew (scale velocity : ℝ) :
    (scale • (1 : Matrix (Fin dimension) (Fin dimension) ℝ)).transpose *
        (scale • 1) = (scale ^ 2) • 1 ∧
    relativeMotionPairing
      (scale • (1 : Matrix (Fin dimension) (Fin dimension) ℝ))
      (velocity • 1) = 0 := by
  constructor
  · simp [Matrix.transpose_smul, pow_two, smul_smul]
  · simp [relativeMotionPairing, Matrix.transpose_smul, smul_smul,
      mul_comm velocity scale]

/-- Lift the scalar counterexample to any positive matrix dimension. -/
noncomputable def finiteSampleGramMatrix (samples : Finset ℝ)
    (amplitude time : ℝ) : Matrix (Fin dimension) (Fin dimension) ℝ :=
  (finiteSampleGram samples amplitude time) • 1

noncomputable def finiteSampleGramMatrixFirst (samples : Finset ℝ)
    (amplitude time : ℝ) : Matrix (Fin dimension) (Fin dimension) ℝ :=
  (finiteSampleGramFirst samples amplitude time) • 1

noncomputable def finiteSampleGramMatrixSecond (samples : Finset ℝ)
    (amplitude time : ℝ) : Matrix (Fin dimension) (Fin dimension) ℝ :=
  (finiteSampleGramSecond samples amplitude time) • 1

/-- The constructed matrix Gram history is smooth, not merely twice
differentiable. -/
theorem finite_sample_gram_matrix_smooth (samples : Finset ℝ)
    (amplitude : ℝ) :
    ContDiff ℝ ⊤ (finiteSampleGramMatrix (dimension := dimension) samples amplitude) := by
  have hs := finite_sample_scale_smooth samples amplitude
  have hg := hs.pow 2
  have hm := hg.smul
    (contDiff_const : ContDiff ℝ ⊤
      (fun _ : ℝ => (1 : Matrix (Fin dimension) (Fin dimension) ℝ)))
  exact hm

theorem finite_sample_gram_matrix_hasDerivAt (samples : Finset ℝ)
    (amplitude time : ℝ) :
    HasDerivAt (finiteSampleGramMatrix (dimension := dimension) samples amplitude)
      (finiteSampleGramMatrixFirst samples amplitude time) time := by
  exact (finite_sample_gram_hasDerivAt samples amplitude time).smul_const 1

theorem finite_sample_gram_matrix_first_hasDerivAt (samples : Finset ℝ)
    (amplitude time : ℝ) :
    HasDerivAt (finiteSampleGramMatrixFirst (dimension := dimension) samples amplitude)
      (finiteSampleGramMatrixSecond samples amplitude time) time := by
  exact (finite_sample_gram_first_hasDerivAt samples amplitude time).smul_const 1

theorem finite_sample_gram_matrix_posDef (samples : Finset ℝ)
    (amplitude time : ℝ) (amplitude_positive : 0 < amplitude) :
    (finiteSampleGramMatrix (dimension := dimension) samples amplitude time).PosDef := by
  unfold finiteSampleGramMatrix
  apply Matrix.PosDef.smul Matrix.PosDef.one
  exact (finite_sample_scalar_ambiguity samples amplitude amplitude_positive).1 time

/-- The source's finite-sample counterexample in every positive dimension:
both Gram jets agree, but the reconstructed tides differ at every sample. -/
theorem finite_sample_matrix_tides_differ [NeZero dimension]
    (samples : Finset ℝ) (amplitude : ℝ) (amplitude_positive : 0 < amplitude) :
    ∀ sample ∈ samples,
      finiteSampleGramMatrix (dimension := dimension) samples amplitude sample = 1 ∧
      finiteSampleGramMatrixFirst (dimension := dimension) samples amplitude sample = 0 ∧
      reconstructedTide
        (finiteSampleGramMatrix (dimension := dimension) samples amplitude sample)
        (finiteSampleGramMatrixFirst (dimension := dimension) samples amplitude sample)
        (finiteSampleGramMatrixSecond (dimension := dimension) samples amplitude sample)
        0 ≠ (0 : Matrix (Fin dimension) (Fin dimension) ℝ) := by
  intro sample member
  obtain ⟨scale_one, velocity_zero, acceleration_positive⟩ :=
    finite_sample_scale_jet samples sample amplitude member amplitude_positive
  let acceleration := finiteSampleAcceleration samples amplitude sample
  have gram_one : finiteSampleGramMatrix (dimension := dimension) samples amplitude sample = 1 := by
    simp [finiteSampleGramMatrix, finiteSampleGram, scale_one]
  have first_zero : finiteSampleGramMatrixFirst (dimension := dimension) samples amplitude sample = 0 := by
    simp [finiteSampleGramMatrixFirst, finiteSampleGramFirst, velocity_zero]
  have second_value : finiteSampleGramMatrixSecond (dimension := dimension) samples amplitude sample =
      (2 * acceleration) • (1 : Matrix (Fin dimension) (Fin dimension) ℝ) := by
    simp [finiteSampleGramMatrixSecond, finiteSampleGramSecond,
      acceleration, scale_one, velocity_zero]
  refine ⟨gram_one, first_zero, ?_⟩
  rw [gram_one, first_zero, second_value, sampled_scalar_matrix_tide]
  intro impossible
  let i : Fin dimension := Classical.choice inferInstance
  have diagonal := congrArg (fun M : Matrix (Fin dimension) (Fin dimension) ℝ => M i i)
    impossible
  simp at diagonal
  linarith

/-- Source-level finite-sample clause: the explicit smooth positive Gram
history and the constant history have equal values and first derivatives
at every listed time, but their reconstructed tides differ there. -/
theorem finite_sample_gram_history_ambiguity [NeZero dimension]
    (samples : Finset ℝ) :
    ContDiff ℝ ⊤ (finiteSampleGramMatrix (dimension := dimension) samples 1) ∧
    (∀ time : ℝ,
      (finiteSampleGramMatrix (dimension := dimension) samples 1 time).PosDef ∧
      HasDerivAt (finiteSampleGramMatrix (dimension := dimension) samples 1)
        (finiteSampleGramMatrixFirst samples 1 time) time ∧
      HasDerivAt (finiteSampleGramMatrixFirst (dimension := dimension) samples 1)
        (finiteSampleGramMatrixSecond samples 1 time) time) ∧
    ∀ sample ∈ samples,
      finiteSampleGramMatrix (dimension := dimension) samples 1 sample = 1 ∧
      finiteSampleGramMatrixFirst (dimension := dimension) samples 1 sample = 0 ∧
      reconstructedTide
        (finiteSampleGramMatrix (dimension := dimension) samples 1 sample)
        (finiteSampleGramMatrixFirst (dimension := dimension) samples 1 sample)
        (finiteSampleGramMatrixSecond (dimension := dimension) samples 1 sample)
        0 ≠ reconstructedTide
          (1 : Matrix (Fin dimension) (Fin dimension) ℝ) 0 0 0 := by
  refine ⟨finite_sample_gram_matrix_smooth samples 1, ?_, ?_⟩
  · intro time
    exact ⟨finite_sample_gram_matrix_posDef samples 1 time (by norm_num),
      finite_sample_gram_matrix_hasDerivAt samples 1 time,
      finite_sample_gram_matrix_first_hasDerivAt samples 1 time⟩
  · intro sample member
    obtain ⟨gram_one, first_zero, tide_nonzero⟩ :=
      finite_sample_matrix_tides_differ (dimension := dimension) samples 1
        (by norm_num) sample member
    refine ⟨gram_one, first_zero, ?_⟩
    simpa [reconstructedTide, positiveGramInverseSqrt, materialTidalForm,
      CFC.sqrt_one] using tide_nonzero

/-- Matrix Gram, first derivative and second derivative for the
oscillating family. -/
noncomputable def oscillatingGramMatrix (frequency time : ℝ) :
    Matrix (Fin dimension) (Fin dimension) ℝ :=
  ((oscillatingScale frequency time) ^ 2) • 1

noncomputable def oscillatingGramMatrixFirst (frequency time : ℝ) :
    Matrix (Fin dimension) (Fin dimension) ℝ :=
  (2 * oscillatingScale frequency time * Real.sin (frequency * time)) • 1

noncomputable def oscillatingGramMatrixSecond (frequency time : ℝ) :
    Matrix (Fin dimension) (Fin dimension) ℝ :=
  (2 * (Real.sin (frequency * time) ^ 2 +
    oscillatingScale frequency time *
      (frequency * Real.cos (frequency * time)))) • 1

/-- The oscillating matrix Gram history is smooth. -/
theorem oscillating_gram_matrix_smooth (frequency : ℝ) :
    ContDiff ℝ ⊤ (oscillatingGramMatrix (dimension := dimension) frequency) := by
  have hs := oscillating_scale_smooth frequency
  have hg := hs.pow 2
  have hm := hg.smul
    (contDiff_const : ContDiff ℝ ⊤
      (fun _ : ℝ => (1 : Matrix (Fin dimension) (Fin dimension) ℝ)))
  exact hm

theorem oscillating_gram_matrix_posDef (frequency time : ℝ)
    (frequency_positive : 0 < frequency) :
    (oscillatingGramMatrix (dimension := dimension) frequency time).PosDef := by
  unfold oscillatingGramMatrix
  apply Matrix.PosDef.smul Matrix.PosDef.one
  exact sq_pos_of_pos (lt_of_lt_of_le (by norm_num)
    (oscillating_scale_ge_one frequency time frequency_positive))

theorem oscillating_gram_matrix_hasDerivAt (frequency time : ℝ)
    (frequency_ne : frequency ≠ 0) :
    HasDerivAt (oscillatingGramMatrix (dimension := dimension) frequency)
      (oscillatingGramMatrixFirst frequency time) time := by
  have h := (oscillating_scale_hasDerivAt frequency time frequency_ne).pow 2
  have hs := h.smul_const (1 : Matrix (Fin dimension) (Fin dimension) ℝ)
  convert hs using 1
  · rfl
  · unfold oscillatingGramMatrixFirst
    congr 1
    ring

theorem oscillating_gram_matrix_first_hasDerivAt (frequency time : ℝ)
    (frequency_ne : frequency ≠ 0) :
    HasDerivAt (oscillatingGramMatrixFirst (dimension := dimension) frequency)
      (oscillatingGramMatrixSecond frequency time) time := by
  have hs := oscillating_scale_hasDerivAt frequency time frequency_ne
  have hv := oscillating_velocity_hasDerivAt frequency time
  have h := (hs.mul hv).const_mul (2 : ℝ)
  have hm := h.smul_const (1 : Matrix (Fin dimension) (Fin dimension) ℝ)
  change HasDerivAt
    (fun y => (2 * oscillatingScale frequency y * Real.sin (frequency * y)) •
      (1 : Matrix (Fin dimension) (Fin dimension) ℝ))
    ((2 * (Real.sin (frequency * time) ^ 2 +
      oscillatingScale frequency time *
        (frequency * Real.cos (frequency * time)))) • 1) time
  simpa only [Pi.mul_apply, pow_two, mul_assoc] using hm

/-- The paper's uniform Gram estimate is an operator-norm estimate
for scalar identity matrices in every positive dimension. -/
theorem oscillating_gram_matrix_norm_eq [NeZero dimension]
    (frequency time : ℝ) :
    ‖oscillatingGramMatrix (dimension := dimension) frequency time - 1‖ =
      |(oscillatingScale frequency time) ^ 2 - 1| := by
  have equality : oscillatingGramMatrix (dimension := dimension) frequency time - 1 =
      ((oscillatingScale frequency time) ^ 2 - 1) •
        (1 : Matrix (Fin dimension) (Fin dimension) ℝ) := by
    simp [oscillatingGramMatrix, sub_smul]
  rw [equality, norm_smul, norm_one, mul_one, Real.norm_eq_abs]

theorem oscillating_gram_matrix_uniform_bound
    [NeZero dimension] (frequency time : ℝ) (frequency_positive : 0 < frequency) :
    ‖oscillatingGramMatrix (dimension := dimension) frequency time - 1‖ ≤
      4 / frequency + 4 / frequency ^ 2 := by
  rw [oscillating_gram_matrix_norm_eq]
  exact oscillating_gram_uniform_bound frequency time frequency_positive

/-- At zero the matrix reconstruction has operator norm equal to the
frequency, while the reference tide vanishes. -/
theorem oscillating_matrix_tide_at_zero [NeZero dimension] (frequency : ℝ)
    (frequency_positive : 0 < frequency) :
    ‖reconstructedTide
      (oscillatingGramMatrix (dimension := dimension) frequency 0)
      (oscillatingGramMatrixFirst (dimension := dimension) frequency 0)
      (oscillatingGramMatrixSecond (dimension := dimension) frequency 0) 0‖ =
        frequency := by
  have scale_zero : oscillatingScale frequency 0 = 1 := by
    simp [oscillatingScale]
  have gram_zero : oscillatingGramMatrix (dimension := dimension) frequency 0 = 1 := by
    simp [oscillatingGramMatrix, scale_zero]
  have first_zero : oscillatingGramMatrixFirst (dimension := dimension) frequency 0 = 0 := by
    simp [oscillatingGramMatrixFirst]
  have second_zero : oscillatingGramMatrixSecond (dimension := dimension) frequency 0 =
      (2 * frequency) • (1 : Matrix (Fin dimension) (Fin dimension) ℝ) := by
    simp [oscillatingGramMatrixSecond, scale_zero]
  rw [gram_zero, first_zero, second_zero, sampled_scalar_matrix_tide,
    norm_smul, norm_one, mul_one, Real.norm_eq_abs,
    abs_neg, abs_of_pos frequency_positive]

/-- The uniform-norm instability witness for positive matrix Gram
histories in every positive dimension. -/
theorem oscillating_matrix_instability_witness [NeZero dimension]
    (tolerance : ℝ) (tolerance_positive : 0 < tolerance) :
    ∃ frequency : ℝ, 1 ≤ frequency ∧
      (∀ time : ℝ,
        ‖oscillatingGramMatrix (dimension := dimension) frequency time - 1‖ <
          tolerance) ∧
      1 ≤ ‖reconstructedTide
        (oscillatingGramMatrix (dimension := dimension) frequency 0)
        (oscillatingGramMatrixFirst (dimension := dimension) frequency 0)
        (oscillatingGramMatrixSecond (dimension := dimension) frequency 0) 0‖ := by
  obtain ⟨frequency, frequency_ge_one, gram_close, _⟩ :=
    oscillating_gram_instability_witness tolerance tolerance_positive
  have frequency_positive : 0 < frequency := by linarith
  refine ⟨frequency, frequency_ge_one, ?_, ?_⟩
  · intro time
    rw [oscillating_gram_matrix_norm_eq]
    exact gram_close time
  · rw [oscillating_matrix_tide_at_zero frequency frequency_positive]
    exact frequency_ge_one

/-- No positive uniform matrix-Gram tolerance forces unit tidal
accuracy for these smooth positive histories. -/
theorem matrix_inverse_not_uniformly_stable [NeZero dimension] :
    ¬ ∃ tolerance : ℝ, 0 < tolerance ∧
      ∀ frequency : ℝ, 1 ≤ frequency →
        (∀ time : ℝ,
          ‖oscillatingGramMatrix (dimension := dimension) frequency time - 1‖ <
            tolerance) →
        ‖reconstructedTide
          (oscillatingGramMatrix (dimension := dimension) frequency 0)
          (oscillatingGramMatrixFirst (dimension := dimension) frequency 0)
          (oscillatingGramMatrixSecond (dimension := dimension) frequency 0) 0‖ < 1 := by
  rintro ⟨tolerance, tolerance_positive, stable⟩
  obtain ⟨frequency, frequency_ge_one, gram_close, tide_large⟩ :=
    oscillating_matrix_instability_witness (dimension := dimension)
      tolerance tolerance_positive
  exact (not_lt_of_ge tide_large) (stable frequency frequency_ge_one gram_close)

/-- Source-level uniform-norm discontinuity clause on admissible smooth,
positive-definite Gram histories with their actual first and second
derivatives. The constant history has zero tide; no input tolerance can
force unit tidal accuracy even on this explicit subfamily. -/
theorem smooth_positive_gram_inverse_not_uniformly_continuous
    [NeZero dimension] :
    ¬ ∃ tolerance : ℝ, 0 < tolerance ∧
      ∀ frequency : ℝ, 1 ≤ frequency →
        ContDiff ℝ ⊤ (oscillatingGramMatrix (dimension := dimension) frequency) →
        (∀ time : ℝ,
          (oscillatingGramMatrix (dimension := dimension) frequency time).PosDef ∧
          HasDerivAt (oscillatingGramMatrix (dimension := dimension) frequency)
            (oscillatingGramMatrixFirst frequency time) time ∧
          HasDerivAt (oscillatingGramMatrixFirst (dimension := dimension) frequency)
            (oscillatingGramMatrixSecond frequency time) time) →
        (∀ time : ℝ,
          ‖oscillatingGramMatrix (dimension := dimension) frequency time - 1‖ <
            tolerance) →
        ‖reconstructedTide
          (oscillatingGramMatrix (dimension := dimension) frequency 0)
          (oscillatingGramMatrixFirst (dimension := dimension) frequency 0)
          (oscillatingGramMatrixSecond (dimension := dimension) frequency 0) 0‖ <
            1 := by
  rintro ⟨tolerance, tolerance_positive, stable⟩
  obtain ⟨frequency, frequency_ge_one, gram_close, tide_large⟩ :=
    oscillating_matrix_instability_witness (dimension := dimension)
      tolerance tolerance_positive
  have frequency_positive : 0 < frequency := by linarith
  have admissible : ∀ time : ℝ,
      (oscillatingGramMatrix (dimension := dimension) frequency time).PosDef ∧
      HasDerivAt (oscillatingGramMatrix (dimension := dimension) frequency)
        (oscillatingGramMatrixFirst frequency time) time ∧
      HasDerivAt (oscillatingGramMatrixFirst (dimension := dimension) frequency)
        (oscillatingGramMatrixSecond frequency time) time := by
    intro time
    exact ⟨oscillating_gram_matrix_posDef frequency time frequency_positive,
      oscillating_gram_matrix_hasDerivAt frequency time
        (ne_of_gt frequency_positive),
      oscillating_gram_matrix_first_hasDerivAt frequency time
        (ne_of_gt frequency_positive)⟩
  exact (not_lt_of_ge tide_large) (stable frequency frequency_ge_one
    (oscillating_gram_matrix_smooth frequency) admissible gram_close)

end Continuance.TidalReconstruction
