import Continuance.SpinReadout.PreparationUnitary
import Continuance.SpinReadout.SwapExponential
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# PUB05 Section 9: product stationarity and singlet preparation

The pure tensor-product density is defined from arbitrary complex spinor
entries. The identical product lies in the symmetric swap sector and is
stationary under the actual exchange Hamiltonian exponential. The explicit
unitary z gate agrees with the source cosine/sine Pauli formula; its physical
prepared density has singlet weight `2 u r sin²(θ/2)`. The overlap formula,
half-turn case and golden-population decimal interval are checked separately.
-/

namespace Continuance.SpinReadout
open scoped ComplexOrder

noncomputable def spinProductVector (a b : SpinIndex → ℂ) : PairIndex → ℂ :=
  fun p => a p.1 * b p.2

noncomputable def pairPureDensity (ψ : PairIndex → ℂ) : PairOperator :=
  Matrix.vecMulVec ψ (star ψ)

theorem pair_pure_density_posSemidef (ψ : PairIndex → ℂ) :
    (pairPureDensity ψ).PosSemidef := Matrix.posSemidef_vecMulVec_self_star ψ

noncomputable def sourceSingletProjector : PairOperator :=
  (1/2 : ℂ) • ((1 : PairOperator) - slotSwap)

theorem slot_swap_vector (ψ : PairIndex → ℂ) :
    slotSwap.mulVec ψ = fun p => ψ (p.2,p.1) := by
  funext p
  rcases p with ⟨p₁,p₂⟩
  fin_cases p₁ <;> fin_cases p₂ <;>
    simp [slotSwap, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two]

theorem identical_product_swap_vector (a : SpinIndex → ℂ) :
    slotSwap.mulVec (spinProductVector a a) = spinProductVector a a := by
  rw [slot_swap_vector]
  funext p
  simp [spinProductVector, mul_comm]

theorem identical_product_density_swap_left (a : SpinIndex → ℂ) :
    slotSwap * pairPureDensity (spinProductVector a a) =
      pairPureDensity (spinProductVector a a) := by
  rw [pairPureDensity, Matrix.mul_vecMulVec, identical_product_swap_vector]

theorem identical_product_density_swap_right (a : SpinIndex → ℂ) :
    pairPureDensity (spinProductVector a a) * slotSwap =
      pairPureDensity (spinProductVector a a) := by
  have h := congrArg Matrix.conjTranspose (identical_product_density_swap_left a)
  simpa only [Matrix.conjTranspose_mul, slot_swap_conjTranspose,
    (pair_pure_density_posSemidef _).isHermitian.eq] using h

theorem product_singlet_weight (a b : SpinIndex → ℂ) :
    (Matrix.trace (pairPureDensity (spinProductVector a b) * sourceSingletProjector)).re =
      Complex.normSq (a 0 * b 1 - a 1 * b 0) / 2 := by
  rw [Matrix.trace_mul_comm, pairPureDensity, Matrix.mul_vecMulVec,
    Matrix.trace_vecMulVec]
  simp only [sourceSingletProjector, Matrix.smul_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, slot_swap_vector]
  simp [spinProductVector, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem source_singlet_projector_hermitian : sourceSingletProjector.IsHermitian := by
  change sourceSingletProjector.conjTranspose = sourceSingletProjector
  simp [sourceSingletProjector, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub, slot_swap_conjTranspose]

theorem source_singlet_projector_idempotent :
    sourceSingletProjector * sourceSingletProjector = sourceSingletProjector := by
  have h : ((1 : PairOperator) - slotSwap) * (1 - slotSwap) =
      (2 : ℂ) • ((1 : PairOperator) - slotSwap) := by
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, slot_swap_square]
    module
  unfold sourceSingletProjector
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, h, smul_smul]
  norm_num

theorem identical_product_singlet_zero (a : SpinIndex → ℂ) :
    sourceSingletProjector.mulVec (spinProductVector a a) = 0 := by
  simp [sourceSingletProjector, Matrix.smul_mulVec, Matrix.sub_mulVec,
    identical_product_swap_vector]

theorem identical_product_density_stationary (a : SpinIndex → ℂ) (θ : ℝ) :
    swapEvolution θ * pairPureDensity (spinProductVector a a) *
      (swapEvolution θ).conjTranspose = pairPureDensity (spinProductVector a a) := by
  have hphase : ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) *
      ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) = 1 := by
    have ht : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    calc
      _ = (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 := by
        ring_nf
        simp [Complex.I_sq]
      _ = 1 := ht
  calc
    _ = (((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) *
      ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)) •
        pairPureDensity (spinProductVector a a) := by
          rw [swap_evolution_adjoint, swapEvolution]
          simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm,
            Matrix.one_mul, Matrix.mul_one, identical_product_density_swap_left,
            identical_product_density_swap_right]
          module
    _ = _ := by rw [hphase, one_smul]

theorem pair_pure_density_conjugation (U : PairOperator) (ψ : PairIndex → ℂ) :
    U * pairPureDensity ψ * U.conjTranspose = pairPureDensity (U.mulVec ψ) := by
  unfold pairPureDensity
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMul_conjTranspose, star_star]

theorem first_slot_product_vector (V : SpinOperator) (a b : SpinIndex → ℂ) :
    (firstSlot V).mulVec (spinProductVector a b) =
      spinProductVector (V.mulVec a) b := by
  funext p
  rcases p with ⟨p₁,p₂⟩
  fin_cases p₁ <;> fin_cases p₂ <;>
    simp [firstSlot, spinProductVector, Matrix.mulVec, dotProduct,
      Matrix.kroneckerMap, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply] <;> ring

theorem first_spin_prepared_product_density (V : SpinOperator) (a b : SpinIndex → ℂ) :
    firstSpinPrepared V (pairPureDensity (spinProductVector a b)) =
      pairPureDensity (spinProductVector (V.mulVec a) b) := by
  have h : firstSlot V.conjTranspose = (firstSlot V).conjTranspose := by
    simp [firstSlot, Matrix.conjTranspose_kronecker]
  rw [firstSpinPrepared, h, pair_pure_density_conjugation, first_slot_product_vector]

noncomputable def sourceZSpin (θ : ℝ) : SpinOperator :=
  Matrix.diagonal ![(Real.cos (θ/2) : ℂ) - (Real.sin (θ/2) : ℂ) * Complex.I,
    (Real.cos (θ/2) : ℂ) + (Real.sin (θ/2) : ℂ) * Complex.I]

theorem source_z_spin_generator_form (θ : ℝ) :
    sourceZSpin θ = (Real.cos (θ/2) : ℂ) • (1 : SpinOperator) -
      ((Real.sin (θ/2) : ℂ) * Complex.I) • pauliZ := by
  apply Matrix.ext
  intro i j
  change sourceZSpin θ i j = (Real.cos (θ/2) : ℂ) * (1 : SpinOperator) i j -
    ((Real.sin (θ/2) : ℂ) * Complex.I) * pauliZ i j
  fin_cases i <;> fin_cases j <;>
    simp [sourceZSpin, pauliZ]

theorem source_local_z_singlet_weight (a : SpinIndex → ℂ) (θ : ℝ) :
    (Matrix.trace (firstSpinPrepared (sourceZSpin θ)
      (pairPureDensity (spinProductVector a a)) * sourceSingletProjector)).re =
      2 * Complex.normSq (a 0) * Complex.normSq (a 1) * Real.sin (θ/2) ^ 2 := by
  rw [first_spin_prepared_product_density, product_singlet_weight]
  have hd : (sourceZSpin θ).mulVec a 0 * a 1 -
      (sourceZSpin θ).mulVec a 1 * a 0 =
      (-2 * Complex.I * (Real.sin (θ/2) : ℂ)) * (a 0 * a 1) := by
    simp only [sourceZSpin, Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hd]
  simp only [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofNat,
    Complex.normSq_I, Complex.normSq_ofReal]
  ring

theorem spin_product_density_trace (a b : SpinIndex → ℂ) :
    Matrix.trace (pairPureDensity (spinProductVector a b)) =
      ((Complex.normSq (a 0) + Complex.normSq (a 1)) *
        (Complex.normSq (b 0) + Complex.normSq (b 1)) : ℝ) := by
  apply Complex.ext <;>
    simp [pairPureDensity, spinProductVector, Matrix.trace_vecMulVec,
      dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

noncomputable def sourcePreparationSpinor (u r γ : ℝ) : SpinIndex → ℂ :=
  ![(Real.sqrt u : ℂ), Complex.exp ((γ : ℂ) * Complex.I) * (Real.sqrt r : ℂ)]

theorem source_preparation_spinor_norms (u r γ : ℝ) (hu : 0 ≤ u) (hr : 0 ≤ r) :
    Complex.normSq (sourcePreparationSpinor u r γ 0) = u ∧
    Complex.normSq (sourcePreparationSpinor u r γ 1) = r := by
  have he : Complex.normSq (Complex.exp ((γ : ℂ) * Complex.I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  simp only [sourcePreparationSpinor, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.normSq_mul, Complex.normSq_ofReal, he, one_mul]
  constructor
  · nlinarith [Real.sq_sqrt hu]
  · nlinarith [Real.sq_sqrt hr]

theorem source_preparation_product_physical (u r γ : ℝ)
    (hu : 0 ≤ u) (hr : 0 ≤ r) (hn : u + r = 1) :
    (pairPureDensity (spinProductVector (sourcePreparationSpinor u r γ)
      (sourcePreparationSpinor u r γ))).PosSemidef ∧
    Matrix.trace (pairPureDensity (spinProductVector (sourcePreparationSpinor u r γ)
      (sourcePreparationSpinor u r γ))) = 1 := by
  refine ⟨pair_pure_density_posSemidef _, ?_⟩
  rw [spin_product_density_trace]
  rcases source_preparation_spinor_norms u r γ hu hr with ⟨h0,h1⟩
  simp only [h0,h1,hn]
  norm_num

theorem source_preparation_singlet_formula (u r γ θ : ℝ) (hu : 0 ≤ u) (hr : 0 ≤ r) :
    (Matrix.trace (firstSpinPrepared (sourceZSpin θ)
      (pairPureDensity (spinProductVector (sourcePreparationSpinor u r γ)
        (sourcePreparationSpinor u r γ))) * sourceSingletProjector)).re =
      2 * u * r * Real.sin (θ/2) ^ 2 := by
  rw [source_local_z_singlet_weight]
  rcases source_preparation_spinor_norms u r γ hu hr with ⟨h0,h1⟩
  rw [h0,h1]

theorem source_preparation_half_turn (u r γ : ℝ) (hu : 0 ≤ u) (hr : 0 ≤ r) :
    (Matrix.trace (firstSpinPrepared (sourceZSpin Real.pi)
      (pairPureDensity (spinProductVector (sourcePreparationSpinor u r γ)
        (sourcePreparationSpinor u r γ))) * sourceSingletProjector)).re = 2*u*r := by
  rw [source_preparation_singlet_formula u r γ Real.pi hu hr]
  simp

theorem product_singlet_overlap (a b : SpinIndex → ℂ) :
    (Matrix.trace (pairPureDensity (spinProductVector a b) * sourceSingletProjector)).re =
      ((Complex.normSq (a 0) + Complex.normSq (a 1)) *
        (Complex.normSq (b 0) + Complex.normSq (b 1)) -
        Complex.normSq (star (b 0) * a 0 + star (b 1) * a 1)) / 2 := by
  rw [product_singlet_weight]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem source_z_spin_phase_norm (θ : ℝ) :
    Complex.normSq ((Real.cos (θ/2) : ℂ) - (Real.sin (θ/2) : ℂ) * Complex.I) = 1 ∧
    Complex.normSq ((Real.cos (θ/2) : ℂ) + (Real.sin (θ/2) : ℂ) * Complex.I) = 1 := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  constructor <;> nlinarith [Real.cos_sq_add_sin_sq (θ/2)]

theorem source_z_spin_preserves_norm (a : SpinIndex → ℂ) (θ : ℝ) :
    Complex.normSq ((sourceZSpin θ).mulVec a 0) +
      Complex.normSq ((sourceZSpin θ).mulVec a 1) =
    Complex.normSq (a 0) + Complex.normSq (a 1) := by
  simp only [sourceZSpin, Matrix.mulVec_diagonal,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_mul]
  rw [(source_z_spin_phase_norm θ).1, (source_z_spin_phase_norm θ).2]
  simp

theorem source_z_spin_unitary (θ : ℝ) :
    (sourceZSpin θ).conjTranspose * sourceZSpin θ = 1 := by
  simp only [sourceZSpin, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have h (i : Fin 2) :
      star (![(Real.cos (θ/2) : ℂ) - (Real.sin (θ/2) : ℂ) * Complex.I,
        (Real.cos (θ/2) : ℂ) + (Real.sin (θ/2) : ℂ) * Complex.I] i) *
      (![(Real.cos (θ/2) : ℂ) - (Real.sin (θ/2) : ℂ) * Complex.I,
        (Real.cos (θ/2) : ℂ) + (Real.sin (θ/2) : ℂ) * Complex.I] i) = 1 := by
    fin_cases i
    · change star ((Real.cos (θ/2) : ℂ) - (Real.sin (θ/2) : ℂ) * Complex.I) *
        ((Real.cos (θ/2) : ℂ) - (Real.sin (θ/2) : ℂ) * Complex.I) = 1
      simpa only [Complex.normSq_eq_conj_mul_self, Complex.ofReal_one, Complex.star_def]
        using congrArg Complex.ofReal (source_z_spin_phase_norm θ).1
    · change star ((Real.cos (θ/2) : ℂ) + (Real.sin (θ/2) : ℂ) * Complex.I) *
        ((Real.cos (θ/2) : ℂ) + (Real.sin (θ/2) : ℂ) * Complex.I) = 1
      simpa only [Complex.normSq_eq_conj_mul_self, Complex.ofReal_one, Complex.star_def]
        using congrArg Complex.ofReal (source_z_spin_phase_norm θ).2
  simp only [Pi.star_apply, h]
  exact Matrix.diagonal_one

theorem source_preparation_overlap_formula (u r γ θ : ℝ)
    (hu : 0 ≤ u) (hr : 0 ≤ r) (hn : u+r=1) :
    (Matrix.trace (firstSpinPrepared (sourceZSpin θ)
      (pairPureDensity (spinProductVector (sourcePreparationSpinor u r γ)
        (sourcePreparationSpinor u r γ))) * sourceSingletProjector)).re =
      (1 - Complex.normSq (star (sourcePreparationSpinor u r γ 0) *
        (sourceZSpin θ).mulVec (sourcePreparationSpinor u r γ) 0 +
        star (sourcePreparationSpinor u r γ 1) *
        (sourceZSpin θ).mulVec (sourcePreparationSpinor u r γ) 1)) / 2 := by
  rw [first_spin_prepared_product_density, product_singlet_overlap,
    source_z_spin_preserves_norm]
  rcases source_preparation_spinor_norms u r γ hu hr with ⟨h0,h1⟩
  rw [h0,h1,hn]
  ring

theorem source_prepared_product_physical (u r γ θ : ℝ)
    (hu : 0 ≤ u) (hr : 0 ≤ r) (hn : u+r=1) :
    (firstSpinPrepared (sourceZSpin θ)
      (pairPureDensity (spinProductVector (sourcePreparationSpinor u r γ)
        (sourcePreparationSpinor u r γ)))).PosSemidef ∧
    Matrix.trace (firstSpinPrepared (sourceZSpin θ)
      (pairPureDensity (spinProductVector (sourcePreparationSpinor u r γ)
        (sourcePreparationSpinor u r γ)))) = 1 := by
  rcases source_preparation_product_physical u r γ hu hr hn with ⟨hp,ht⟩
  exact ⟨first_spin_prepared_posSemidef _ _ hp,
    first_spin_prepared_trace_one _ (source_z_spin_unitary θ) _ ht⟩

theorem identical_product_hamiltonian_stationary (a : SpinIndex → ℂ) (A t ℏ : ℝ) :
    let U := NormedSpace.exp (((-((t/ℏ : ℝ) : ℂ)) * Complex.I) • exchangeHamiltonian A)
    U * pairPureDensity (spinProductVector a a) * U.conjTranspose =
      pairPureDensity (spinProductVector a a) := by
  dsimp only
  rw [exchange_hamiltonian_exponential_physical]
  simp only [Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hp : Complex.exp ((((A*t/ℏ : ℝ) : ℂ) / 4) * Complex.I) *
      star (Complex.exp ((((A*t/ℏ : ℝ) : ℂ) / 4) * Complex.I)) = 1 := by
    have hn : Complex.normSq (Complex.exp ((((A*t/ℏ : ℝ) : ℂ) / 4) * Complex.I)) = 1 := by
      rw [Complex.normSq_eq_norm_sq]
      have he : (((A*t/ℏ : ℝ) : ℂ) / 4) = ((A*t/ℏ/4 : ℝ) : ℂ) := by push_cast; rfl
      rw [he, Complex.norm_exp_ofReal_mul_I]
      norm_num
    simpa only [Complex.star_def, Complex.mul_conj, Complex.ofReal_one]
      using congrArg Complex.ofReal hn
  have hp' : star (Complex.exp ((((A*t/ℏ : ℝ) : ℂ) / 4) * Complex.I)) *
      Complex.exp ((((A*t/ℏ : ℝ) : ℂ) / 4) * Complex.I) = 1 := by
    simpa only [mul_comm] using hp
  rw [hp', one_smul, identical_product_density_stationary]

noncomputable def sourceGoldenPopulation : ℝ := 1 / (2 * Real.goldenRatio)

theorem source_golden_population_eq : sourceGoldenPopulation = (Real.sqrt 5 - 1)/4 := by
  unfold sourceGoldenPopulation Real.goldenRatio
  have h0 : 1 + Real.sqrt 5 ≠ 0 := ne_of_gt (by positivity)
  field_simp [h0]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem source_golden_population_physical :
    0 ≤ sourceGoldenPopulation ∧ 0 ≤ 1-sourceGoldenPopulation := by
  have hp : 0 < sourceGoldenPopulation := by
    unfold sourceGoldenPopulation
    positivity
  have hle : sourceGoldenPopulation ≤ 1 := by
    unfold sourceGoldenPopulation
    apply (div_le_one (by positivity : (0 : ℝ) < 2*Real.goldenRatio)).mpr
    linarith [Real.one_lt_goldenRatio]
  exact ⟨le_of_lt hp, by linarith⟩

theorem source_golden_half_turn_value :
    2 * (1-sourceGoldenPopulation) * sourceGoldenPopulation = (3*Real.sqrt 5-5)/4 := by
  rw [source_golden_population_eq]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem source_golden_half_turn_decimal :
    (42705098305/100000000000 : ℝ) < 2*(1-sourceGoldenPopulation)*sourceGoldenPopulation ∧
    2*(1-sourceGoldenPopulation)*sourceGoldenPopulation < (42705098315/100000000000 : ℝ) := by
  rw [source_golden_half_turn_value]
  have hlo : (223606797749/100000000000 : ℝ) < Real.sqrt 5 := by
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt 5 < (223606797750/100000000000 : ℝ) := by
    exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  constructor <;> linarith

theorem source_singlet_projector_posSemidef : sourceSingletProjector.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self sourceSingletProjector
  rw [source_singlet_projector_hermitian.eq, source_singlet_projector_idempotent] at h
  exact h

theorem source_golden_preparation_half_turn (γ : ℝ) :
    (Matrix.trace (firstSpinPrepared (sourceZSpin Real.pi)
      (pairPureDensity (spinProductVector
        (sourcePreparationSpinor (1-sourceGoldenPopulation) sourceGoldenPopulation γ)
        (sourcePreparationSpinor (1-sourceGoldenPopulation) sourceGoldenPopulation γ))) *
        sourceSingletProjector)).re = (3*Real.sqrt 5-5)/4 := by
  rw [source_preparation_half_turn _ _ γ source_golden_population_physical.2
    source_golden_population_physical.1]
  exact source_golden_half_turn_value

theorem source_singlet_preparation_theorem (u r γ θ : ℝ)
    (hu : 0 ≤ u) (hr : 0 ≤ r) (hn : u+r=1) :
    let a := sourcePreparationSpinor u r γ
    let ρ := pairPureDensity (spinProductVector a a)
    ρ.PosSemidef ∧ Matrix.trace ρ = 1 ∧
    sourceSingletProjector.IsHermitian ∧
    sourceSingletProjector * sourceSingletProjector = sourceSingletProjector ∧
    (∀ A t ℏ : ℝ,
      let U := NormedSpace.exp (((-((t/ℏ : ℝ) : ℂ)) * Complex.I) • exchangeHamiltonian A)
      U * ρ * U.conjTranspose = ρ) ∧
    (firstSpinPrepared (sourceZSpin θ) ρ).PosSemidef ∧
    Matrix.trace (firstSpinPrepared (sourceZSpin θ) ρ) = 1 ∧
    (Matrix.trace (firstSpinPrepared (sourceZSpin θ) ρ * sourceSingletProjector)).re =
      2*u*r*Real.sin (θ/2)^2 := by
  rcases source_preparation_product_physical u r γ hu hr hn with ⟨hp,ht⟩
  rcases source_prepared_product_physical u r γ θ hu hr hn with ⟨hpr,htr⟩
  exact ⟨hp,ht,source_singlet_projector_hermitian,source_singlet_projector_idempotent,
    fun A t ℏ => identical_product_hamiltonian_stationary _ A t ℏ,
    hpr,htr,source_preparation_singlet_formula u r γ θ hu hr⟩

theorem source_preparation_singlet_bounds (u r γ θ : ℝ)
    (hu : 0 ≤ u) (hr : 0 ≤ r) (hn : u+r=1) :
    0 ≤ (Matrix.trace (firstSpinPrepared (sourceZSpin θ)
      (pairPureDensity (spinProductVector (sourcePreparationSpinor u r γ)
        (sourcePreparationSpinor u r γ))) * sourceSingletProjector)).re ∧
    (Matrix.trace (firstSpinPrepared (sourceZSpin θ)
      (pairPureDensity (spinProductVector (sourcePreparationSpinor u r γ)
        (sourcePreparationSpinor u r γ))) * sourceSingletProjector)).re ≤ 1/2 := by
  rw [source_preparation_singlet_formula u r γ θ hu hr]
  have hp : 0 ≤ 2*u*r := by positivity
  have hb : 2*u*r ≤ 1/2 := by nlinarith [sq_nonneg (u-r)]
  constructor
  · positivity
  · calc
      2*u*r*Real.sin (θ/2)^2 ≤ 2*u*r*1 :=
        mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) hp
      _ = 2*u*r := by ring
      _ ≤ 1/2 := hb

end Continuance.SpinReadout
