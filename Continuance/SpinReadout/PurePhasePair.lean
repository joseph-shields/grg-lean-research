import Continuance.SpinReadout.OpeningPair
import Continuance.SpinReadout.SingletPreparation

/-!
# PUB05 pure complex-phase pair

The exact source examples (|01⟩ ± i|10⟩)/√2 are represented by
half the rank-one projectors of the unnormalized numerator vectors.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def purePhaseKet (z : ℂ) : PairIndex → ℂ :=
  fun p => if p = (0, 1) then 1 else if p = (1, 0) then z else 0

noncomputable def normalizedPurePhaseKet (z : ℂ) : PairIndex → ℂ :=
  (1 / Real.sqrt 2 : ℝ) • purePhaseKet z

theorem normalized_pure_phase_density (z : ℂ) :
    pairPureDensity (normalizedPurePhaseKet z) =
      (1 / 2 : ℝ) • pairPureDensity (purePhaseKet z) := by
  ext p q
  simp only [pairPureDensity, Matrix.vecMulVec_apply,
    normalizedPurePhaseKet, Matrix.smul_apply,
    Pi.star_apply, Pi.smul_apply]
  rw [star_smul]
  simp only [star_trivial, Complex.real_smul]
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, hsqrt]
  have hcc : ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 = ((1 / 2 : ℝ) : ℂ) := by
    exact_mod_cast hc
  calc
    _ = ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 *
        (purePhaseKet z p * star (purePhaseKet z q)) := by ring
    _ = _ := by rw [hcc]

noncomputable def purePhasePlus : PairOperator :=
  (1 / 2 : ℝ) • pairPureDensity (purePhaseKet Complex.I)

noncomputable def purePhaseMinus : PairOperator :=
  (1 / 2 : ℝ) • pairPureDensity (purePhaseKet (-Complex.I))

theorem pure_phase_plus_normalized_ket :
    purePhasePlus = pairPureDensity (normalizedPurePhaseKet Complex.I) :=
  (normalized_pure_phase_density Complex.I).symm

theorem pure_phase_minus_normalized_ket :
    purePhaseMinus = pairPureDensity (normalizedPurePhaseKet (-Complex.I)) :=
  (normalized_pure_phase_density (-Complex.I)).symm

theorem pure_phase_plus_posSemidef : purePhasePlus.PosSemidef := by
  exact (pair_pure_density_posSemidef _).smul (by norm_num)

theorem pure_phase_minus_posSemidef : purePhaseMinus.PosSemidef := by
  exact (pair_pure_density_posSemidef _).smul (by norm_num)

private theorem pure_phase_raw_norm (z : ℂ) (hz : Complex.normSq z = 1) :
    Matrix.trace (pairPureDensity (purePhaseKet z)) = 2 := by
  simp [pairPureDensity, Matrix.trace_vecMulVec, purePhaseKet,
    dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Complex.normSq_apply] at hz ⊢
  apply Complex.ext <;> simp_all [Complex.mul_re, Complex.mul_im] <;> nlinarith

theorem pure_phase_plus_trace_one : Matrix.trace purePhasePlus = 1 := by
  simp [purePhasePlus, Matrix.trace_smul,
    pure_phase_raw_norm Complex.I (by norm_num)]

theorem pure_phase_minus_trace_one : Matrix.trace purePhaseMinus = 1 := by
  simp [purePhaseMinus, Matrix.trace_smul,
    pure_phase_raw_norm (-Complex.I) (by norm_num)]

/- The numerator ket has support only on |01⟩ and |10⟩. This four-entry
   expectation identity keeps later calculations independent of a full
   four-by-four matrix expansion. -/
private theorem phase_ket_expectation (z : ℂ) (O : PairOperator) :
    Matrix.trace (pairPureDensity (purePhaseKet z) * O) =
      O (0, 1) (0, 1) + z * O (0, 1) (1, 0) +
      star z * O (1, 0) (0, 1) + star z * z * O (1, 0) (1, 0) := by
  rw [Matrix.trace_mul_comm, pairPureDensity,
    Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
  simp [dotProduct, Matrix.mulVec, purePhaseKet,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private theorem first_slot_entry (M : SpinOperator) (p q : PairIndex) :
    firstSlot M p q = M p.1 q.1 * (1 : SpinOperator) p.2 q.2 := by rfl

private theorem pure_phase_first_marginal (z : ℂ)
    (hz : z = Complex.I ∨ z = -Complex.I) :
    firstBlochOf ((1 / 2 : ℝ) • pairPureDensity (purePhaseKet z)) = 0 := by
  rcases hz with rfl | rfl
  all_goals
    funext i
    simp only [firstBlochOf, Pi.zero_apply, smul_mul_assoc,
      Matrix.trace_smul, Complex.real_smul]
    rw [phase_ket_expectation]
    simp only [first_slot_entry]
    simp [Matrix.one_apply, Complex.conj_I]
    have h := congrArg Complex.re (pauli_trace_zero i)
    simpa [Matrix.trace_fin_two] using h

theorem pure_phase_plus_first_marginal : firstBlochOf purePhasePlus = 0 := by
  exact pure_phase_first_marginal Complex.I (Or.inl rfl)

theorem pure_phase_minus_first_marginal : firstBlochOf purePhaseMinus = 0 := by
  exact pure_phase_first_marginal (-Complex.I) (Or.inr rfl)

private theorem second_slot_entry (M : SpinOperator) (p q : PairIndex) :
    secondSlot M p q = (1 : SpinOperator) p.1 q.1 * M p.2 q.2 := by rfl

private theorem pure_phase_second_marginal (z : ℂ)
    (hz : z = Complex.I ∨ z = -Complex.I) :
    secondBlochOf ((1 / 2 : ℝ) • pairPureDensity (purePhaseKet z)) = 0 := by
  rcases hz with rfl | rfl
  all_goals
    funext i
    simp only [secondBlochOf, Pi.zero_apply, smul_mul_assoc,
      Matrix.trace_smul, Complex.real_smul]
    rw [phase_ket_expectation]
    simp only [second_slot_entry]
    simp [Matrix.one_apply, Complex.conj_I]
    have h := congrArg Complex.re (pauli_trace_zero i)
    simpa [Matrix.trace_fin_two, add_comm] using h

theorem pure_phase_plus_second_marginal : secondBlochOf purePhasePlus = 0 := by
  exact pure_phase_second_marginal Complex.I (Or.inl rfl)

theorem pure_phase_minus_second_marginal : secondBlochOf purePhaseMinus = 0 := by
  exact pure_phase_second_marginal (-Complex.I) (Or.inr rfl)

def purePhaseTPlus : Correlation3 :=
  ![![0, -1, 0], ![1, 0, 0], ![0, 0, -1]]

def purePhaseTMinus : Correlation3 :=
  ![![0, 1, 0], ![-1, 0, 0], ![0, 0, -1]]

private theorem pair_pauli_entry (i j : Fin 3) (p q : PairIndex) :
    pairPauli i j p q = pauliAt i p.1 q.1 * pauliAt j p.2 q.2 := by rfl
private theorem pe_0_0_0 (h : 0 < 3) : pauliAt ⟨0, h⟩ 0 0 = 0 := by rfl
private theorem pe_0_0_1 (h : 0 < 3) : pauliAt ⟨0, h⟩ 0 1 = 1 := by rfl
private theorem pe_0_1_0 (h : 0 < 3) : pauliAt ⟨0, h⟩ 1 0 = 1 := by rfl
private theorem pe_0_1_1 (h : 0 < 3) : pauliAt ⟨0, h⟩ 1 1 = 0 := by rfl
private theorem pe_1_0_0 (h : 1 < 3) : pauliAt ⟨1, h⟩ 0 0 = 0 := by rfl
private theorem pe_1_0_1 (h : 1 < 3) : pauliAt ⟨1, h⟩ 0 1 = -Complex.I := by rfl
private theorem pe_1_1_0 (h : 1 < 3) : pauliAt ⟨1, h⟩ 1 0 = Complex.I := by rfl
private theorem pe_1_1_1 (h : 1 < 3) : pauliAt ⟨1, h⟩ 1 1 = 0 := by rfl
private theorem pe_2_0_0 (h : 2 < 3) : pauliAt ⟨2, h⟩ 0 0 = 1 := by rfl
private theorem pe_2_0_1 (h : 2 < 3) : pauliAt ⟨2, h⟩ 0 1 = 0 := by rfl
private theorem pe_2_1_0 (h : 2 < 3) : pauliAt ⟨2, h⟩ 1 0 = 0 := by rfl
private theorem pe_2_1_1 (h : 2 < 3) : pauliAt ⟨2, h⟩ 1 1 = -1 := by rfl
theorem pure_phase_plus_correlation : correlationBlochOf purePhasePlus = purePhaseTPlus := by
  ext i j
  simp only [correlationBlochOf, purePhasePlus, smul_mul_assoc,
    Matrix.trace_smul, Complex.real_smul]
  rw [phase_ket_expectation]
  simp only [pair_pauli_entry]
  fin_cases i <;> fin_cases j <;>
    simp only [purePhaseTPlus, pe_0_0_0, pe_0_0_1, pe_0_1_0, pe_0_1_1,
      pe_1_0_0, pe_1_0_1, pe_1_1_0, pe_1_1_1,
      pe_2_0_0, pe_2_0_1, pe_2_1_0, pe_2_1_1] <;>
    norm_num [Complex.conj_I, Complex.I_mul_I, Complex.I_sq]
theorem pure_phase_minus_correlation : correlationBlochOf purePhaseMinus = purePhaseTMinus := by
  ext i j
  simp only [correlationBlochOf, purePhaseMinus, smul_mul_assoc,
    Matrix.trace_smul, Complex.real_smul]
  rw [phase_ket_expectation]
  simp only [pair_pauli_entry]
  fin_cases i <;> fin_cases j <;>
    simp only [purePhaseTMinus, pe_0_0_0, pe_0_0_1, pe_0_1_0, pe_0_1_1,
      pe_1_0_0, pe_1_0_1, pe_1_1_0, pe_1_1_1,
      pe_2_0_0, pe_2_0_1, pe_2_1_0, pe_2_1_1] <;>
    norm_num [Complex.conj_I, Complex.I_mul_I, Complex.I_sq]
theorem pure_phase_plus_bloch_density :
    purePhasePlus = blochDensity 0 0 purePhaseTPlus := by
  simpa only [pure_phase_plus_first_marginal,
    pure_phase_plus_second_marginal,
    pure_phase_plus_correlation] using
      (hermitian_trace_one_bloch_expansion purePhasePlus
        pure_phase_plus_posSemidef.isHermitian pure_phase_plus_trace_one).symm

theorem pure_phase_minus_bloch_density :
    purePhaseMinus = blochDensity 0 0 purePhaseTMinus := by
  simpa only [pure_phase_minus_first_marginal,
    pure_phase_minus_second_marginal,
    pure_phase_minus_correlation] using
      (hermitian_trace_one_bloch_expansion purePhaseMinus
        pure_phase_minus_posSemidef.isHermitian pure_phase_minus_trace_one).symm

private theorem pure_phase_swap_mean (z : ℂ)
    (hz : z = Complex.I ∨ z = -Complex.I) :
    Matrix.trace (((1 / 2 : ℝ) • pairPureDensity (purePhaseKet z)) * slotSwap) = 0 := by
  rcases hz with rfl | rfl
  all_goals
    rw [smul_mul_assoc, Matrix.trace_smul, Matrix.trace_mul_comm,
      pairPureDensity, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
      slot_swap_vector]
    simp [purePhaseKet, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, Complex.conj_I]

theorem pure_phase_plus_swap_mean :
    Matrix.trace (purePhasePlus * slotSwap) = 0 := by
  exact pure_phase_swap_mean Complex.I (Or.inl rfl)

theorem pure_phase_minus_swap_mean :
    Matrix.trace (purePhaseMinus * slotSwap) = 0 := by
  exact pure_phase_swap_mean (-Complex.I) (Or.inr rfl)

theorem pure_phase_plus_energy (A : ℝ) :
    Matrix.trace (purePhasePlus * exchangeHamiltonian A) = -((A : ℂ) / 4) := by
  rw [exchange_hamiltonian_eq_swap]
  simp [Matrix.mul_sub, mul_smul_comm, Matrix.trace_sub,
    Matrix.trace_smul, pure_phase_plus_swap_mean,
    pure_phase_plus_trace_one]

theorem pure_phase_minus_energy (A : ℝ) :
    Matrix.trace (purePhaseMinus * exchangeHamiltonian A) = -((A : ℂ) / 4) := by
  rw [exchange_hamiltonian_eq_swap]
  simp [Matrix.mul_sub, mul_smul_comm, Matrix.trace_sub,
    Matrix.trace_smul, pure_phase_minus_swap_mean,
    pure_phase_minus_trace_one]

noncomputable def sourceTripletProjector : PairOperator :=
  (1 : PairOperator) - sourceSingletProjector

theorem pure_phase_plus_singlet_population :
    Matrix.trace (purePhasePlus * sourceSingletProjector) = 1 / 2 := by
  rw [sourceSingletProjector]
  simp [mul_smul_comm, Matrix.trace_smul, Matrix.mul_sub,
    Matrix.trace_sub, pure_phase_plus_swap_mean,
    pure_phase_plus_trace_one]

theorem pure_phase_minus_singlet_population :
    Matrix.trace (purePhaseMinus * sourceSingletProjector) = 1 / 2 := by
  rw [sourceSingletProjector]
  simp [mul_smul_comm, Matrix.trace_smul, Matrix.mul_sub,
    Matrix.trace_sub, pure_phase_minus_swap_mean,
    pure_phase_minus_trace_one]

theorem pure_phase_plus_triplet_population :
    Matrix.trace (purePhasePlus * sourceTripletProjector) = 1 / 2 := by
  simp [sourceTripletProjector, Matrix.mul_sub, Matrix.trace_sub,
    pure_phase_plus_trace_one, pure_phase_plus_singlet_population]
  <;> norm_num

theorem pure_phase_minus_triplet_population :
    Matrix.trace (purePhaseMinus * sourceTripletProjector) = 1 / 2 := by
  simp [sourceTripletProjector, Matrix.mul_sub, Matrix.trace_sub,
    pure_phase_minus_trace_one, pure_phase_minus_singlet_population]
  <;> norm_num

theorem pure_phase_plus_oriented :
    orientedCorrelation purePhaseTPlus = ![0, 0, 1] := by
  funext i
  fin_cases i <;> norm_num [orientedCorrelation, purePhaseTPlus]

theorem pure_phase_minus_oriented :
    orientedCorrelation purePhaseTMinus = ![0, 0, -1] := by
  funext i
  fin_cases i <;> norm_num [orientedCorrelation, purePhaseTMinus]

theorem pure_phase_plus_physical_history (phase : ℝ) :
    physicalPreparedHistory 1 purePhasePlus phase =
      ![0, 0, Real.sin phase] := by
  rw [physical_prepared_history_eq 1 1 identity_pauli_represents (by simp)
    purePhasePlus pure_phase_plus_posSemidef pure_phase_plus_trace_one phase]
  rw [pure_phase_plus_first_marginal, pure_phase_plus_second_marginal,
    pure_phase_plus_correlation]
  funext i
  fin_cases i <;>
    simp [preparedHistory, freeHistory, pure_phase_plus_oriented]

theorem pure_phase_minus_physical_history (phase : ℝ) :
    physicalPreparedHistory 1 purePhaseMinus phase =
      ![0, 0, -Real.sin phase] := by
  rw [physical_prepared_history_eq 1 1 identity_pauli_represents (by simp)
    purePhaseMinus pure_phase_minus_posSemidef pure_phase_minus_trace_one phase]
  rw [pure_phase_minus_first_marginal, pure_phase_minus_second_marginal,
    pure_phase_minus_correlation]
  funext i
  fin_cases i <;>
    simp [preparedHistory, freeHistory, pure_phase_minus_oriented]

private theorem swap_conjugates_second_slot (M : SpinOperator) :
    slotSwap * secondSlot M * slotSwap = firstSlot M := by
  rw [← swap_conjugates_first_slot M]
  calc
    _ = slotSwap * slotSwap * firstSlot M * slotSwap * slotSwap := by
      simp only [Matrix.mul_assoc]
    _ = firstSlot M := by
      rw [slot_swap_square, Matrix.one_mul,
        Matrix.mul_assoc, slot_swap_square, Matrix.mul_one]

private theorem swap_commutes_total_slot (M : SpinOperator) :
    slotSwap * (firstSlot M + secondSlot M) =
      (firstSlot M + secondSlot M) * slotSwap := by
  have h : slotSwap * (firstSlot M + secondSlot M) * slotSwap =
      firstSlot M + secondSlot M := by
    rw [Matrix.mul_add, Matrix.add_mul,
      swap_conjugates_first_slot,
      swap_conjugates_second_slot]
    exact add_comm _ _
  calc
    slotSwap * (firstSlot M + secondSlot M) =
        (slotSwap * (firstSlot M + secondSlot M) * slotSwap) * slotSwap := by
          rw [Matrix.mul_assoc, slot_swap_square, Matrix.mul_one]
    _ = (firstSlot M + secondSlot M) * slotSwap := by rw [h]

private theorem total_slot_commutes_evolution (M : SpinOperator) (θ : ℝ) :
    (firstSlot M + secondSlot M) * swapEvolution θ =
      swapEvolution θ * (firstSlot M + secondSlot M) := by
  rw [swapEvolution]
  simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm,
    smul_mul_assoc, Matrix.mul_one, Matrix.one_mul]
  rw [← swap_commutes_total_slot M]

theorem total_slot_conserved (M : SpinOperator) (θ : ℝ) :
    (swapEvolution θ).conjTranspose *
      (firstSlot M + secondSlot M) * swapEvolution θ =
        firstSlot M + secondSlot M := by
  calc
    _ = (swapEvolution θ).conjTranspose *
        ((firstSlot M + secondSlot M) * swapEvolution θ) := by
          rw [Matrix.mul_assoc]
    _ = (swapEvolution θ).conjTranspose *
        (swapEvolution θ * (firstSlot M + secondSlot M)) := by
          rw [total_slot_commutes_evolution]
    _ = ((swapEvolution θ).conjTranspose * swapEvolution θ) *
        (firstSlot M + secondSlot M) := by rw [Matrix.mul_assoc]
    _ = firstSlot M + secondSlot M := by
          rw [swap_evolution_unitary, Matrix.one_mul]

noncomputable def physicalSecondHistory (ρ : PairOperator)
    (phase : ℝ) : Bloch3 :=
  fun i => (Matrix.trace (ρ *
    ((swapEvolution (phase / 2)).conjTranspose *
      secondSlot (pauliAt i) * swapEvolution (phase / 2)))).re

theorem physical_total_spin_history (ρ : PairOperator)
    (phase : ℝ) (i : Fin 3) :
    physicalPreparedHistory 1 ρ phase i + physicalSecondHistory ρ phase i =
      firstBlochOf ρ i + secondBlochOf ρ i := by
  have hprep : firstSpinPrepared 1 ρ = ρ := by
    simp [firstSpinPrepared, firstSlot, Matrix.one_kronecker_one]
  simp only [physicalPreparedHistory, physicalSecondHistory,
    hprep, firstBlochOf, secondBlochOf]
  rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add]
  have hsum :
      (swapEvolution (phase / 2)).conjTranspose * firstSlot (pauliAt i) *
          swapEvolution (phase / 2) +
        (swapEvolution (phase / 2)).conjTranspose * secondSlot (pauliAt i) *
          swapEvolution (phase / 2) =
        (swapEvolution (phase / 2)).conjTranspose *
          (firstSlot (pauliAt i) + secondSlot (pauliAt i)) *
            swapEvolution (phase / 2) := by
    simp [Matrix.mul_add, Matrix.add_mul]
  rw [hsum]
  rw [total_slot_conserved]
  simp [Matrix.mul_add, Matrix.trace_add]

theorem pure_phase_plus_second_z_history (phase : ℝ) :
    physicalSecondHistory purePhasePlus phase 2 = -Real.sin phase := by
  have h := physical_total_spin_history purePhasePlus phase 2
  rw [pure_phase_plus_first_marginal, pure_phase_plus_second_marginal] at h
  have hf := congrArg (fun v : Bloch3 => v 2)
    (pure_phase_plus_physical_history phase)
  simp at h hf
  linarith

theorem pure_phase_minus_second_z_history (phase : ℝ) :
    physicalSecondHistory purePhaseMinus phase 2 = Real.sin phase := by
  have h := physical_total_spin_history purePhaseMinus phase 2
  rw [pure_phase_minus_first_marginal, pure_phase_minus_second_marginal] at h
  have hf := congrArg (fun v : Bloch3 => v 2)
    (pure_phase_minus_physical_history phase)
  simp at h hf
  linarith

end Continuance.SpinReadout
