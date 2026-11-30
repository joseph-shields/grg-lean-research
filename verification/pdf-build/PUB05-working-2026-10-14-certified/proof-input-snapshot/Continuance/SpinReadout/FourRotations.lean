import Continuance.SpinReadout.GeneralAxis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# PUB05 Theorem 4.2: four pre-rotations

The source's four-setting statement combines the free-history kernel,
the angle-resolved single-axis kernel, geometric obstruction for at
most two relative axes, and a three-axis inverse. These pieces are
kept distinct so the physical and rank claims can be audited.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder

/-- Put three axis vectors in the columns of a real three-by-three
matrix. A nonzero determinant expresses their linear independence. -/
def axisFrame (axes : Fin 3 → Bloch3) : Correlation3 :=
  fun i j => axes j i

theorem mul_axis_frame_apply (S : Correlation3)
    (axes : Fin 3 → Bloch3) (i j : Fin 3) :
    (S * axisFrame axes) i j = S.mulVec (axes j) i := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, axisFrame]

theorem axis_frame_det_ne_zero_of_independent
    (axes : Fin 3 → Bloch3)
    (hind : LinearIndependent ℝ axes) :
    (axisFrame axes).det ≠ 0 := by
  have hcol : LinearIndependent ℝ (axisFrame axes).col := by
    have hcolEq : (axisFrame axes).col = axes := by
      funext j i
      rfl
    rw [hcolEq]
    exact hind
  have hunit : IsUnit (axisFrame axes) :=
    Matrix.linearIndependent_cols_iff_isUnit.mp hcol
  exact isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det (axisFrame axes)).mp hunit)

/-- Three independent axes satisfying the source's nonzero-sine
hidden condition force the entire correlation difference to vanish.
The trace constraint rules out the otherwise possible scalar matrix. -/
theorem three_independent_axes_force_zero
    (S : Correlation3) (axes : Fin 3 → Bloch3)
    (hind : (axisFrame axes).det ≠ 0)
    (haxis : ∀ j, S.mulVec (axes j) =
      fun i => S.trace * axes j i) :
    S = 0 := by
  let F := axisFrame axes
  have hF : IsUnit F.det := isUnit_iff_ne_zero.mpr hind
  have hSF : S * F = S.trace • F := by
    ext i j
    have hj := congrArg (fun v : Bloch3 => v i) (haxis j)
    simpa [F, mul_axis_frame_apply, axisFrame] using hj
  have hSscalar : S = S.trace • (1 : Correlation3) := by
    calc
      S = S * (F * F⁻¹) := by rw [Matrix.mul_nonsing_inv F hF, mul_one]
      _ = (S * F) * F⁻¹ := by rw [Matrix.mul_assoc]
      _ = (S.trace • F) * F⁻¹ := by rw [hSF]
      _ = S.trace • (F * F⁻¹) := by rw [smul_mul_assoc]
      _ = S.trace • (1 : Correlation3) := by rw [Matrix.mul_nonsing_inv F hF]
  have ht := congrArg Matrix.trace hSscalar
  rw [Matrix.trace_smul, Matrix.trace_one] at ht
  have htzero : S.trace = 0 := by norm_num at ht ⊢; linarith
  simpa [htzero] using hSscalar

/-- The exact Bloch-coordinate measurement contract after a fixed
first-spin pre-rotation. -/
noncomputable def preparedHistory
    (R : Correlation3) (a b : Bloch3) (T : Correlation3)
    (phase : ℝ) : Bloch3 :=
  freeHistory (R.mulVec a) b (R * T) phase

theorem prepared_history_equal_iff
    (R : Correlation3) (a₁ b₁ a₂ b₂ : Bloch3)
    (T₁ T₂ : Correlation3) :
    (∀ phase, preparedHistory R a₁ b₁ T₁ phase =
        preparedHistory R a₂ b₂ T₂ phase) ↔
      R.mulVec a₁ = R.mulVec a₂ ∧ b₁ = b₂ ∧
        orientedCorrelation (R * T₁) = orientedCorrelation (R * T₂) :=
  free_history_equal_iff _ _ _ _ _ _

theorem prepared_history_identity
    (a b : Bloch3) (T : Correlation3) (phase : ℝ) :
    preparedHistory 1 a b T phase = freeHistory a b T phase := by
  simp [preparedHistory, Matrix.one_mulVec]

/-- Identity plus three independent nondegenerate Rodrigues
pre-rotations determine all Bloch coordinates from their complete
first-spin vector histories. -/
theorem four_prepared_histories_injective
    (axes : Fin 3 → Bloch3) (angles : Fin 3 → ℝ)
    (hunit : ∀ j, squaredLength3 (axes j) = 1)
    (hsin : ∀ j, Real.sin (angles j) ≠ 0)
    (hind : LinearIndependent ℝ axes)
    (a₁ b₁ a₂ b₂ : Bloch3) (T₁ T₂ : Correlation3)
    (hidentity : ∀ phase,
      preparedHistory 1 a₁ b₁ T₁ phase =
        preparedHistory 1 a₂ b₂ T₂ phase)
    (hrotated : ∀ j phase,
      preparedHistory (rotationAbout (angles j) (axes j))
        a₁ b₁ T₁ phase =
      preparedHistory (rotationAbout (angles j) (axes j))
        a₂ b₂ T₂ phase) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ T₁ = T₂ := by
  have hfree : ∀ phase, freeHistory a₁ b₁ T₁ phase =
      freeHistory a₂ b₂ T₂ phase := by
    intro phase
    simpa only [prepared_history_identity] using hidentity phase
  obtain ⟨ha, hb, hS⟩ :=
    (free_history_equal_iff_symmetric_difference a₁ b₁ a₂ b₂ T₁ T₂).mp hfree
  let S := T₁ - T₂
  have haxes : ∀ j, S.mulVec (axes j) =
      fun i => S.trace * axes j i := by
    intro j
    have hc := (prepared_history_equal_iff
      (rotationAbout (angles j) (axes j)) a₁ b₁ a₂ b₂ T₁ T₂).mp
        (hrotated j)
    have hc0 : orientedCorrelation
        (rotationAbout (angles j) (axes j) * S) = 0 := by
      rw [show S = T₁ - T₂ from rfl, Matrix.mul_sub,
        oriented_correlation_sub]
      exact sub_eq_zero.mpr hc.2.2
    exact (angle_resolved_hidden_iff (angles j) (axes j) S
      (hunit j) hS (hsin j)).mp hc0
  have hzero : S = 0 :=
    three_independent_axes_force_zero S axes
      (axis_frame_det_ne_zero_of_independent axes hind) haxes
  exact ⟨ha, hb, sub_eq_zero.mp hzero⟩

/-- Physical-state sufficiency under the manuscript's stated Bloch
pre-rotation measurement law. Positivity supplies Hermiticity and the
Pauli-product basis turns coefficient equality into matrix equality. -/
theorem four_prepared_physical_states_injective
    (axes : Fin 3 → Bloch3) (angles : Fin 3 → ℝ)
    (hunit : ∀ j, squaredLength3 (axes j) = 1)
    (hsin : ∀ j, Real.sin (angles j) ≠ 0)
    (hind : LinearIndependent ℝ axes)
    (ρ₁ ρ₂ : PairOperator)
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef)
    (htr₁ : Matrix.trace ρ₁ = 1)
    (htr₂ : Matrix.trace ρ₂ = 1)
    (hidentity : ∀ phase,
      preparedHistory 1
        (firstBlochOf ρ₁) (secondBlochOf ρ₁)
        (correlationBlochOf ρ₁) phase =
      preparedHistory 1
        (firstBlochOf ρ₂) (secondBlochOf ρ₂)
        (correlationBlochOf ρ₂) phase)
    (hrotated : ∀ j phase,
      preparedHistory (rotationAbout (angles j) (axes j))
        (firstBlochOf ρ₁) (secondBlochOf ρ₁)
        (correlationBlochOf ρ₁) phase =
      preparedHistory (rotationAbout (angles j) (axes j))
        (firstBlochOf ρ₂) (secondBlochOf ρ₂)
        (correlationBlochOf ρ₂) phase) :
    ρ₁ = ρ₂ := by
  obtain ⟨ha, hb, hT⟩ :=
    four_prepared_histories_injective axes angles hunit hsin hind
      (firstBlochOf ρ₁) (secondBlochOf ρ₁)
      (firstBlochOf ρ₂) (secondBlochOf ρ₂)
      (correlationBlochOf ρ₁) (correlationBlochOf ρ₂)
      hidentity hrotated
  calc
    ρ₁ = blochDensity (firstBlochOf ρ₁) (secondBlochOf ρ₁)
          (correlationBlochOf ρ₁) :=
        (hermitian_trace_one_bloch_expansion ρ₁ hρ₁.isHermitian htr₁).symm
    _ = blochDensity (firstBlochOf ρ₂) (secondBlochOf ρ₂)
          (correlationBlochOf ρ₂) := by rw [ha, hb, hT]
    _ = ρ₂ := hermitian_trace_one_bloch_expansion ρ₂ hρ₂.isHermitian htr₂

/-- Dot products with two proposed relative rotation axes. The map
has a nontrivial kernel because it sends three real coordinates to two. -/
def twoAxisDotMap (n₁ n₂ : Bloch3) :
    Bloch3 →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun k := ![dot3 k n₁, dot3 k n₂]
  map_add' := by
    intro k l
    funext i
    fin_cases i <;>
      simp [dot3, Fin.sum_univ_three] <;>
      ring
  map_smul' := by
    intro r k
    funext i
    fin_cases i <;>
      simp [dot3, Fin.sum_univ_three] <;>
      ring

/-- Any two real three-dimensional axes have a common nonzero
orthogonal direction, including dependent and zero axes. -/
theorem exists_nonzero_common_normal (n₁ n₂ : Bloch3) :
    ∃ k : Bloch3, k ≠ 0 ∧ dot3 k n₁ = 0 ∧ dot3 k n₂ = 0 := by
  have hdim : Module.finrank ℝ (Fin 2 → ℝ) <
      Module.finrank ℝ Bloch3 := by
    norm_num [Bloch3, Module.finrank_fin_fun]
  have hker : LinearMap.ker (twoAxisDotMap n₁ n₂) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt hdim
  obtain ⟨k, hk, hk0⟩ :=
    (Submodule.ne_bot_iff (LinearMap.ker (twoAxisDotMap n₁ n₂))).mp hker
  have hdot : twoAxisDotMap n₁ n₂ k = 0 :=
    LinearMap.mem_ker.mp hk
  have h₁ : dot3 k n₁ = 0 := by
    have h := congrArg (fun p : Fin 2 → ℝ => p 0) hdot
    simpa [twoAxisDotMap] using h
  have h₂ : dot3 k n₂ = 0 := by
    have h := congrArg (fun p : Fin 2 → ℝ => p 1) hdot
    simpa [twoAxisDotMap] using h
  exact ⟨k, hk0, h₁, h₂⟩

/-- The source obstruction scaled to avoid normalizing the common
normal. For unit `k` this is exactly `I₃ - 2kkᵀ`. -/
def twoAxisWitness (k : Bloch3) : Correlation3 :=
  fun i j => dot3 k k * (if i = j then 1 else 0) - 2 * k i * k j

theorem two_axis_witness_symmetric (k : Bloch3) :
    (twoAxisWitness k).transpose = twoAxisWitness k := by
  ext i j
  simp [twoAxisWitness, Matrix.transpose_apply, eq_comm]
  ring

theorem two_axis_witness_trace (k : Bloch3) :
    (twoAxisWitness k).trace = dot3 k k := by
  rw [Matrix.trace_fin_three]
  simp [twoAxisWitness, dot3, Fin.sum_univ_three]
  ring

theorem two_axis_witness_mulVec (k n : Bloch3) :
    (twoAxisWitness k).mulVec n =
      fun i => dot3 k k * n i - 2 * dot3 k n * k i := by
  funext i
  fin_cases i <;>
    simp [twoAxisWitness, Matrix.mulVec, dotProduct,
      dot3, Fin.sum_univ_three] <;>
    ring

theorem two_axis_witness_eigenvector
    (k n : Bloch3) (horth : dot3 k n = 0) :
    (twoAxisWitness k).mulVec n =
      fun i => (twoAxisWitness k).trace * n i := by
  rw [two_axis_witness_mulVec, two_axis_witness_trace, horth]
  funext i
  ring

theorem two_axis_witness_nonzero (k : Bloch3) (hk : k ≠ 0) :
    twoAxisWitness k ≠ 0 := by
  have hnorm_nonzero : dot3 k k ≠ 0 := by
    intro hzero
    have hlen : squaredLength3 k = 0 := by
      simpa [dot3, squaredLength3, Fin.sum_univ_three, pow_two] using hzero
    exact hk ((squared_length3_eq_zero_iff k).mp hlen)
  intro hzero
  have ht := congrArg Matrix.trace hzero
  rw [two_axis_witness_trace] at ht
  simp only [Matrix.trace_zero] at ht
  exact hnorm_nonzero ht

/-- The source eigenvector condition hides a symmetric direction at
every rotation angle. At sine-zero endpoints the proof selects the
identity or half-turn clause without division. -/
theorem angle_hidden_of_trace_axis
    (θ : ℝ) (n : Bloch3) (S : Correlation3)
    (hunit : squaredLength3 n = 1) (hS : S.transpose = S)
    (haxis : S.mulVec n = fun i => S.trace * n i) :
    orientedCorrelation (rotationAbout θ n * S) = 0 := by
  by_cases hsin : Real.sin θ = 0
  · have hcos2 : (Real.cos θ) ^ 2 = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hprod : (Real.cos θ - 1) * (Real.cos θ + 1) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hprod with hpos | hneg
    · exact angle_resolved_identity θ n S hS hsin (by linarith)
    · exact (angle_resolved_half_turn θ n S hunit hS hsin
        (by linarith)).mpr ⟨S.trace, haxis⟩
  · exact (angle_resolved_hidden_iff θ n S hunit hS hsin).mpr haxis

/-- Identity and any two axis rotations have a common nonzero
symmetric correlation direction hidden by all three full histories.
The axes may coincide; the angles may include both endpoint types. -/
theorem two_axis_hidden_obstruction
    (n₁ n₂ : Bloch3) (θ₁ θ₂ : ℝ)
    (hunit₁ : squaredLength3 n₁ = 1)
    (hunit₂ : squaredLength3 n₂ = 1) :
    ∃ S : Correlation3, S ≠ 0 ∧ S.transpose = S ∧
      orientedCorrelation S = 0 ∧
      orientedCorrelation (rotationAbout θ₁ n₁ * S) = 0 ∧
      orientedCorrelation (rotationAbout θ₂ n₂ * S) = 0 := by
  obtain ⟨k, hk, hk₁, hk₂⟩ := exists_nonzero_common_normal n₁ n₂
  refine ⟨twoAxisWitness k, two_axis_witness_nonzero k hk,
    two_axis_witness_symmetric k, ?_, ?_, ?_⟩
  · exact (oriented_correlation_zero_iff_symmetric _).2
      (two_axis_witness_symmetric k)
  · exact angle_hidden_of_trace_axis θ₁ n₁ (twoAxisWitness k)
      hunit₁ (two_axis_witness_symmetric k)
      (two_axis_witness_eigenvector k n₁ hk₁)
  · exact angle_hidden_of_trace_axis θ₂ n₂ (twoAxisWitness k)
      hunit₂ (two_axis_witness_symmetric k)
      (two_axis_witness_eigenvector k n₂ hk₂)

theorem oriented_correlation_smul (r : ℝ) (T : Correlation3) :
    orientedCorrelation (r • T) = r • orientedCorrelation T := by
  funext i
  fin_cases i <;>
    simp [orientedCorrelation, Matrix.smul_apply] <;>
    ring

theorem prepared_history_zero_equal_of_hidden
    (R S : Correlation3)
    (hhidden : orientedCorrelation (R * S) = 0) :
    ∀ phase, preparedHistory R 0 0 0 phase =
      preparedHistory R 0 0 S phase := by
  apply (prepared_history_equal_iff R 0 0 0 0 0 S).mpr
  have hrecord0 : orientedCorrelation (0 : Correlation3) = 0 :=
    (oriented_correlation_zero_iff_symmetric _).2 (by simp)
  exact ⟨rfl, rfl, by simp [hrecord0, hhidden]⟩

/-- Identity plus any two axis rotations leave a distinct Bloch
correlation array with exactly the same complete prepared histories.
The physical-state lift is a separate theorem. -/
theorem two_axis_histories_noninjective_coordinates
    (n₁ n₂ : Bloch3) (θ₁ θ₂ : ℝ)
    (hunit₁ : squaredLength3 n₁ = 1)
    (hunit₂ : squaredLength3 n₂ = 1) :
    ∃ S : Correlation3, S ≠ 0 ∧
      (∀ phase, preparedHistory 1 0 0 0 phase =
        preparedHistory 1 0 0 S phase) ∧
      (∀ phase,
        preparedHistory (rotationAbout θ₁ n₁) 0 0 0 phase =
        preparedHistory (rotationAbout θ₁ n₁) 0 0 S phase) ∧
      (∀ phase,
        preparedHistory (rotationAbout θ₂ n₂) 0 0 0 phase =
        preparedHistory (rotationAbout θ₂ n₂) 0 0 S phase) := by
  obtain ⟨S, hne, _, h0, h1, h2⟩ :=
    two_axis_hidden_obstruction n₁ n₂ θ₁ θ₂ hunit₁ hunit₂
  refine ⟨S, hne, ?_, ?_, ?_⟩
  · apply prepared_history_zero_equal_of_hidden
    simpa using h0
  · exact prepared_history_zero_equal_of_hidden _ _ h1
  · exact prepared_history_zero_equal_of_hidden _ _ h2

@[simp] theorem first_bloch_of_bloch_density
    (a b : Bloch3) (T : Correlation3) :
    firstBlochOf (blochDensity a b T) = a := by
  funext i
  simp [firstBlochOf, bloch_density_first_trace]

@[simp] theorem second_bloch_of_bloch_density
    (a b : Bloch3) (T : Correlation3) :
    secondBlochOf (blochDensity a b T) = b := by
  funext i
  simp [secondBlochOf, bloch_density_second_trace]

@[simp] theorem correlation_bloch_of_bloch_density
    (a b : Bloch3) (T : Correlation3) :
    correlationBlochOf (blochDensity a b T) = T := by
  ext i j
  simp [correlationBlochOf, bloch_density_pair_trace]

/-- Two distinct positive unit-trace density matrices realize the
three-setting obstruction under the source's Bloch pre-rotation
contract. Their prepared histories agree at every phase. -/
theorem two_axis_hidden_physical_witnesses
    (n₁ n₂ : Bloch3) (θ₁ θ₂ : ℝ)
    (hunit₁ : squaredLength3 n₁ = 1)
    (hunit₂ : squaredLength3 n₂ = 1) :
    ∃ ρ₀ ρ₁ : PairOperator,
      ρ₀.PosSemidef ∧ ρ₁.PosSemidef ∧
      Matrix.trace ρ₀ = 1 ∧ Matrix.trace ρ₁ = 1 ∧
      ρ₀ ≠ ρ₁ ∧
      (∀ phase,
        preparedHistory 1 (firstBlochOf ρ₀) (secondBlochOf ρ₀)
          (correlationBlochOf ρ₀) phase =
        preparedHistory 1 (firstBlochOf ρ₁) (secondBlochOf ρ₁)
          (correlationBlochOf ρ₁) phase) ∧
      (∀ phase,
        preparedHistory (rotationAbout θ₁ n₁)
          (firstBlochOf ρ₀) (secondBlochOf ρ₀)
          (correlationBlochOf ρ₀) phase =
        preparedHistory (rotationAbout θ₁ n₁)
          (firstBlochOf ρ₁) (secondBlochOf ρ₁)
          (correlationBlochOf ρ₁) phase) ∧
      (∀ phase,
        preparedHistory (rotationAbout θ₂ n₂)
          (firstBlochOf ρ₀) (secondBlochOf ρ₀)
          (correlationBlochOf ρ₀) phase =
        preparedHistory (rotationAbout θ₂ n₂)
          (firstBlochOf ρ₁) (secondBlochOf ρ₁)
          (correlationBlochOf ρ₁) phase) := by
  obtain ⟨S, hSnonzero, _, h0, h1, h2⟩ :=
    two_axis_hidden_obstruction n₁ n₂ θ₁ θ₂ hunit₁ hunit₂
  let ε := correlationWitnessScale S
  let E : Correlation3 := ε • S
  have hEnonzero : E ≠ 0 := scaled_correlation_ne_zero S hSnonzero
  have hscaled (R : Correlation3)
      (hhidden : orientedCorrelation (R * S) = 0) :
      orientedCorrelation (R * E) = 0 := by
    dsimp [E]
    rw [Matrix.mul_smul, oriented_correlation_smul, hhidden]
    simp
  let ρ₀ := blochDensity 0 0 0
  let ρ₁ := blochDensity 0 0 E
  refine ⟨ρ₀, ρ₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bloch_density_zero_marginals_posSemidef 0 (by simp)
  · exact scaled_correlation_density_posSemidef S
  · exact bloch_density_trace_one 0 0 0
  · exact bloch_density_trace_one 0 0 E
  · intro heq
    have hcorr := bloch_density_zero_marginals_injective 0 E heq
    exact hEnonzero hcorr.symm
  · simpa [ρ₀, ρ₁] using prepared_history_zero_equal_of_hidden 1 E
      (by simpa using hscaled 1 (by simpa using h0))
  · simpa [ρ₀, ρ₁] using prepared_history_zero_equal_of_hidden
      (rotationAbout θ₁ n₁) E (hscaled _ h1)
  · simpa [ρ₀, ρ₁] using prepared_history_zero_equal_of_hidden
      (rotationAbout θ₂ n₂) E (hscaled _ h2)

/-- The lower-bound obstruction transported through an arbitrary
first preparation. The two remaining relative rotations are supplied
in axis-angle form, as in the source proof. -/
theorem three_relative_preparations_noninjective_coordinates
    (R₀ R₁ R₂ : Correlation3)
    (hR₀ : R₀ * R₀.transpose = 1)
    (n₁ n₂ : Bloch3) (θ₁ θ₂ : ℝ)
    (hunit₁ : squaredLength3 n₁ = 1)
    (hunit₂ : squaredLength3 n₂ = 1)
    (hrel₁ : R₁ = rotationAbout θ₁ n₁ * R₀)
    (hrel₂ : R₂ = rotationAbout θ₂ n₂ * R₀) :
    ∃ T : Correlation3, T ≠ 0 ∧
      (∀ phase, preparedHistory R₀ 0 0 0 phase =
        preparedHistory R₀ 0 0 T phase) ∧
      (∀ phase, preparedHistory R₁ 0 0 0 phase =
        preparedHistory R₁ 0 0 T phase) ∧
      (∀ phase, preparedHistory R₂ 0 0 0 phase =
        preparedHistory R₂ 0 0 T phase) := by
  obtain ⟨S, hSne, _, hS0, hS1, hS2⟩ :=
    two_axis_hidden_obstruction n₁ n₂ θ₁ θ₂ hunit₁ hunit₂
  let T := R₀.transpose * S
  have hfirst : R₀ * T = S := by
    simp [T, ← Matrix.mul_assoc, hR₀]
  have hsecond : R₁ * T = rotationAbout θ₁ n₁ * S := by
    rw [hrel₁, Matrix.mul_assoc, hfirst]
  have hthird : R₂ * T = rotationAbout θ₂ n₂ * S := by
    rw [hrel₂, Matrix.mul_assoc, hfirst]
  have hTne : T ≠ 0 := by
    intro hzero
    apply hSne
    rw [← hfirst, hzero, mul_zero]
  refine ⟨T, hTne, ?_, ?_, ?_⟩
  · exact prepared_history_zero_equal_of_hidden R₀ T (by rw [hfirst]; exact hS0)
  · exact prepared_history_zero_equal_of_hidden R₁ T (by rw [hsecond]; exact hS1)
  · exact prepared_history_zero_equal_of_hidden R₂ T (by rw [hthird]; exact hS2)

/-- Any nonzero correlation direction hidden by three specified
preparations can be scaled into two distinct positive trace-one
states with identical complete histories under those preparations. -/
theorem three_hidden_directions_have_physical_witnesses
    (R₀ R₁ R₂ T : Correlation3)
    (hT : T ≠ 0)
    (h₀ : orientedCorrelation (R₀ * T) = 0)
    (h₁ : orientedCorrelation (R₁ * T) = 0)
    (h₂ : orientedCorrelation (R₂ * T) = 0) :
    ∃ ρ₀ ρ₁ : PairOperator,
      ρ₀.PosSemidef ∧ ρ₁.PosSemidef ∧
      Matrix.trace ρ₀ = 1 ∧ Matrix.trace ρ₁ = 1 ∧
      ρ₀ ≠ ρ₁ ∧
      (∀ phase,
        preparedHistory R₀ (firstBlochOf ρ₀) (secondBlochOf ρ₀)
          (correlationBlochOf ρ₀) phase =
        preparedHistory R₀ (firstBlochOf ρ₁) (secondBlochOf ρ₁)
          (correlationBlochOf ρ₁) phase) ∧
      (∀ phase,
        preparedHistory R₁ (firstBlochOf ρ₀) (secondBlochOf ρ₀)
          (correlationBlochOf ρ₀) phase =
        preparedHistory R₁ (firstBlochOf ρ₁) (secondBlochOf ρ₁)
          (correlationBlochOf ρ₁) phase) ∧
      (∀ phase,
        preparedHistory R₂ (firstBlochOf ρ₀) (secondBlochOf ρ₀)
          (correlationBlochOf ρ₀) phase =
        preparedHistory R₂ (firstBlochOf ρ₁) (secondBlochOf ρ₁)
          (correlationBlochOf ρ₁) phase) := by
  let E : Correlation3 := correlationWitnessScale T • T
  have hE : E ≠ 0 := scaled_correlation_ne_zero T hT
  have hscaled (R : Correlation3)
      (hhidden : orientedCorrelation (R * T) = 0) :
      orientedCorrelation (R * E) = 0 := by
    dsimp [E]
    rw [Matrix.mul_smul, oriented_correlation_smul, hhidden]
    simp
  let ρ₀ := blochDensity 0 0 0
  let ρ₁ := blochDensity 0 0 E
  refine ⟨ρ₀, ρ₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bloch_density_zero_marginals_posSemidef 0 (by simp)
  · exact scaled_correlation_density_posSemidef T
  · exact bloch_density_trace_one 0 0 0
  · exact bloch_density_trace_one 0 0 E
  · intro heq
    have hcorr := bloch_density_zero_marginals_injective 0 E heq
    exact hE hcorr.symm
  · simpa [ρ₀, ρ₁] using
      prepared_history_zero_equal_of_hidden R₀ E (hscaled R₀ h₀)
  · simpa [ρ₀, ρ₁] using
      prepared_history_zero_equal_of_hidden R₁ E (hscaled R₁ h₁)
  · simpa [ρ₀, ρ₁] using
      prepared_history_zero_equal_of_hidden R₂ E (hscaled R₂ h₂)

/-- Three arbitrary prepared settings fail to distinguish positive
states once their two relative rotations are expressed in the
Rodrigues axis-angle form. -/
theorem three_relative_preparations_noninjective_physical
    (R₀ R₁ R₂ : Correlation3)
    (hR₀ : R₀ * R₀.transpose = 1)
    (n₁ n₂ : Bloch3) (θ₁ θ₂ : ℝ)
    (hunit₁ : squaredLength3 n₁ = 1)
    (hunit₂ : squaredLength3 n₂ = 1)
    (hrel₁ : R₁ = rotationAbout θ₁ n₁ * R₀)
    (hrel₂ : R₂ = rotationAbout θ₂ n₂ * R₀) :
    ∃ ρ₀ ρ₁ : PairOperator,
      ρ₀.PosSemidef ∧ ρ₁.PosSemidef ∧
      Matrix.trace ρ₀ = 1 ∧ Matrix.trace ρ₁ = 1 ∧
      ρ₀ ≠ ρ₁ ∧
      (∀ phase,
        preparedHistory R₀ (firstBlochOf ρ₀) (secondBlochOf ρ₀)
          (correlationBlochOf ρ₀) phase =
        preparedHistory R₀ (firstBlochOf ρ₁) (secondBlochOf ρ₁)
          (correlationBlochOf ρ₁) phase) ∧
      (∀ phase,
        preparedHistory R₁ (firstBlochOf ρ₀) (secondBlochOf ρ₀)
          (correlationBlochOf ρ₀) phase =
        preparedHistory R₁ (firstBlochOf ρ₁) (secondBlochOf ρ₁)
          (correlationBlochOf ρ₁) phase) ∧
      (∀ phase,
        preparedHistory R₂ (firstBlochOf ρ₀) (secondBlochOf ρ₀)
          (correlationBlochOf ρ₀) phase =
        preparedHistory R₂ (firstBlochOf ρ₁) (secondBlochOf ρ₁)
          (correlationBlochOf ρ₁) phase) := by
  obtain ⟨S, hSne, _, hS0, hS1, hS2⟩ :=
    two_axis_hidden_obstruction n₁ n₂ θ₁ θ₂ hunit₁ hunit₂
  let T := R₀.transpose * S
  have hfirst : R₀ * T = S := by
    simp [T, ← Matrix.mul_assoc, hR₀]
  have hsecond : R₁ * T = rotationAbout θ₁ n₁ * S := by
    rw [hrel₁, Matrix.mul_assoc, hfirst]
  have hthird : R₂ * T = rotationAbout θ₂ n₂ * S := by
    rw [hrel₂, Matrix.mul_assoc, hfirst]
  have hT : T ≠ 0 := by
    intro hzero
    apply hSne
    rw [← hfirst, hzero, mul_zero]
  apply three_hidden_directions_have_physical_witnesses R₀ R₁ R₂ T hT
  · rw [hfirst]; exact hS0
  · rw [hsecond]; exact hS1
  · rw [hthird]; exact hS2

/-- Coordinate axes used for the manuscript's quarter-turn rank ladder. -/
def axisX : Bloch3 := ![1, 0, 0]
def axisY : Bloch3 := ![0, 1, 0]
def axisZ : Bloch3 := ![0, 0, 1]

theorem x_axis_quarter_turn_hidden_iff
    (x y z u v w : ℝ) :
    orientedCorrelation
      (rotationAbout (Real.pi / 2) axisX *
        symmetricCorrelation x y z u v w) = 0 ↔
      y = 0 ∧ u = 0 ∧ z + w = 0 := by
  have hunit : squaredLength3 axisX = 1 := by
    simp [axisX, squaredLength3, Fin.sum_univ_three]
  have hsin : Real.sin (Real.pi / 2) ≠ 0 := by
    simp
  rw [angle_resolved_hidden_iff (Real.pi / 2) axisX
    (symmetricCorrelation x y z u v w) hunit
      (symmetric_correlation_transpose x y z u v w) hsin]
  have htrace : (symmetricCorrelation x y z u v w).trace = x + z + w := by
    rw [Matrix.trace_fin_three]
    simp [symmetricCorrelation]
  constructor
  · intro h
    have h0 := congrArg (fun p : Bloch3 => p 0) h
    have h1 := congrArg (fun p : Bloch3 => p 1) h
    have h2 := congrArg (fun p : Bloch3 => p 2) h
    rw [htrace] at h0 h1 h2
    simp [axisX, symmetricCorrelation, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] at h0 h1 h2
    constructor
    · exact h1
    constructor
    · exact h2
    · linarith
  · rintro ⟨hy, hu, hzw⟩
    rw [htrace]
    funext i
    fin_cases i <;>
      simp [axisX, symmetricCorrelation, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, hy, hu]
    all_goals linarith

theorem y_axis_quarter_turn_hidden_iff
    (x y z u v w : ℝ) :
    orientedCorrelation
      (rotationAbout (Real.pi / 2) axisY *
        symmetricCorrelation x y z u v w) = 0 ↔
      y = 0 ∧ v = 0 ∧ x + w = 0 := by
  have hunit : squaredLength3 axisY = 1 := by
    simp [axisY, squaredLength3, Fin.sum_univ_three]
  have hsin : Real.sin (Real.pi / 2) ≠ 0 := by simp
  rw [angle_resolved_hidden_iff (Real.pi / 2) axisY
    (symmetricCorrelation x y z u v w) hunit
      (symmetric_correlation_transpose x y z u v w) hsin]
  have htrace : (symmetricCorrelation x y z u v w).trace = x + z + w := by
    rw [Matrix.trace_fin_three]
    simp [symmetricCorrelation]
  constructor
  · intro h
    have h0 := congrArg (fun p : Bloch3 => p 0) h
    have h1 := congrArg (fun p : Bloch3 => p 1) h
    have h2 := congrArg (fun p : Bloch3 => p 2) h
    rw [htrace] at h0 h1 h2
    simp [axisY, symmetricCorrelation, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] at h0 h1 h2
    exact ⟨h0, h2, by linarith⟩
  · rintro ⟨hy, hv, hxw⟩
    rw [htrace]
    funext i
    fin_cases i <;>
      simp [axisY, symmetricCorrelation, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, hy, hv]
    all_goals linarith

theorem z_axis_quarter_turn_hidden_iff
    (x y z u v w : ℝ) :
    orientedCorrelation
      (rotationAbout (Real.pi / 2) axisZ *
        symmetricCorrelation x y z u v w) = 0 ↔
      u = 0 ∧ v = 0 ∧ x + z = 0 := by
  have hunit : squaredLength3 axisZ = 1 := by
    simp [axisZ, squaredLength3, Fin.sum_univ_three]
  have hsin : Real.sin (Real.pi / 2) ≠ 0 := by simp
  rw [angle_resolved_hidden_iff (Real.pi / 2) axisZ
    (symmetricCorrelation x y z u v w) hunit
      (symmetric_correlation_transpose x y z u v w) hsin]
  have htrace : (symmetricCorrelation x y z u v w).trace = x + z + w := by
    rw [Matrix.trace_fin_three]
    simp [symmetricCorrelation]
  constructor
  · intro h
    have h0 := congrArg (fun p : Bloch3 => p 0) h
    have h1 := congrArg (fun p : Bloch3 => p 1) h
    have h2 := congrArg (fun p : Bloch3 => p 2) h
    rw [htrace] at h0 h1 h2
    simp [axisZ, symmetricCorrelation, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] at h0 h1 h2
    exact ⟨h0, h1, by linarith⟩
  · rintro ⟨hu, hv, hxz⟩
    rw [htrace]
    funext i
    fin_cases i <;>
      simp [axisZ, symmetricCorrelation, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, hu, hv]
    all_goals linarith

/-- After the identity record, a quarter-turn about `x` leaves
exactly three freely chosen symmetric correlation coordinates. -/
theorem x_quarter_turn_hidden_normal_form
    (S : Correlation3) (hS : S.transpose = S) :
    orientedCorrelation (rotationAbout (Real.pi / 2) axisX * S) = 0 ↔
      ∃ t p q : ℝ, S = symmetricCorrelation t 0 p 0 q (-p) := by
  constructor
  · intro hhidden
    have heq := symmetric_correlation_coordinates S hS
    rw [heq] at hhidden
    obtain ⟨hy, hu, hzw⟩ :=
      (x_axis_quarter_turn_hidden_iff
        (S 0 0) (S 0 1) (S 1 1) (S 0 2) (S 1 2) (S 2 2)).mp hhidden
    refine ⟨S 0 0, S 1 1, S 1 2, ?_⟩
    calc
      S = symmetricCorrelation (S 0 0) (S 0 1) (S 1 1)
            (S 0 2) (S 1 2) (S 2 2) := heq
      _ = symmetricCorrelation (S 0 0) 0 (S 1 1) 0
            (S 1 2) (-(S 1 1)) := by
        rw [hy, hu, show S 2 2 = -(S 1 1) by linarith]
  · rintro ⟨t, p, q, rfl⟩
    exact (x_axis_quarter_turn_hidden_iff t 0 p 0 q (-p)).mpr
      ⟨rfl, rfl, by ring⟩

/-- The three parameters in the one-axis normal form are uniquely
recoverable from its matrix entries. -/
theorem x_quarter_turn_normal_form_injective :
    Function.Injective (fun p : Fin 3 → ℝ =>
      symmetricCorrelation (p 0) 0 (p 1) 0 (p 2) (-(p 1))) := by
  intro p q h
  funext i
  fin_cases i
  · have hi := congrArg (fun M : Correlation3 => M 0 0) h
    simpa [symmetricCorrelation] using hi
  · have hi := congrArg (fun M : Correlation3 => M 1 1) h
    simpa [symmetricCorrelation] using hi
  · have hi := congrArg (fun M : Correlation3 => M 1 2) h
    simpa [symmetricCorrelation] using hi

/-- After independent quarter-turns about `x` and `y`, the remaining
symmetric kernel has one explicit real parameter. -/
theorem xy_quarter_turns_hidden_normal_form
    (S : Correlation3) (hS : S.transpose = S) :
    (orientedCorrelation (rotationAbout (Real.pi / 2) axisX * S) = 0 ∧
      orientedCorrelation (rotationAbout (Real.pi / 2) axisY * S) = 0) ↔
      ∃ t : ℝ, S = symmetricCorrelation t 0 t 0 0 (-t) := by
  constructor
  · rintro ⟨hx, hy⟩
    obtain ⟨t, p, q, hform⟩ :=
      (x_quarter_turn_hidden_normal_form S hS).mp hx
    rw [hform] at hy
    obtain ⟨_, hq, htp⟩ :=
      (y_axis_quarter_turn_hidden_iff t 0 p 0 q (-p)).mp hy
    refine ⟨t, ?_⟩
    rw [hform, hq, show p = t by linarith]
  · rintro ⟨t, rfl⟩
    constructor
    · exact (x_axis_quarter_turn_hidden_iff t 0 t 0 0 (-t)).mpr
        ⟨rfl, rfl, by ring⟩
    · exact (y_axis_quarter_turn_hidden_iff t 0 t 0 0 (-t)).mpr
        ⟨rfl, rfl, by ring⟩

/-- The one remaining parameter after two axes is unique. -/
theorem xy_quarter_turn_normal_form_injective :
    Function.Injective (fun t : ℝ =>
      symmetricCorrelation t 0 t 0 0 (-t)) := by
  intro t u h
  have hi := congrArg (fun M : Correlation3 => M 0 0) h
  simpa [symmetricCorrelation] using hi

/-- The third independent quarter-turn removes the final symmetric
correlation direction. -/
theorem xyz_quarter_turns_hidden_zero
    (S : Correlation3) (hS : S.transpose = S)
    (hx : orientedCorrelation
      (rotationAbout (Real.pi / 2) axisX * S) = 0)
    (hy : orientedCorrelation
      (rotationAbout (Real.pi / 2) axisY * S) = 0)
    (hz : orientedCorrelation
      (rotationAbout (Real.pi / 2) axisZ * S) = 0) :
    S = 0 := by
  obtain ⟨t, hform⟩ :=
    (xy_quarter_turns_hidden_normal_form S hS).mp ⟨hx, hy⟩
  rw [hform] at hz
  obtain ⟨_, _, ht⟩ :=
    (z_axis_quarter_turn_hidden_iff t 0 t 0 0 (-t)).mp hz
  have htzero : t = 0 := by linarith
  rw [hform, htzero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symmetricCorrelation]

end Continuance.SpinReadout
