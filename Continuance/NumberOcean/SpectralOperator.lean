import Continuance.NumberOcean.SpectralTransfer
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
# Euclidean norm and singular-value bounds for the sliding-word operator

Source: PUB01, Theorem 9. The signal space is the complete length-`L`
periodic sequence, equipped with its actual complex Euclidean norm.
-/

namespace Continuance.NumberOcean

variable {length : ℕ} [NeZero length]

abbrev CycleEuclidean (length : ℕ) := EuclideanSpace ℂ (ZMod length)

/-- Circular coordinate shift on the complete periodic signal. -/
noncomputable def cycleShift (shift : ZMod length) :
    CycleEuclidean length →ₗ[ℂ] CycleEuclidean length where
  toFun signal := WithLp.toLp 2 (fun index => signal (index + shift))
  map_add' := by
    intro first second
    ext index
    rfl
  map_smul' := by
    intro scalar signal
    ext index
    rfl

/-- A circular coordinate shift preserves the complex Euclidean norm. -/
theorem cycle_shift_norm (shift : ZMod length)
    (signal : CycleEuclidean length) :
    ‖cycleShift shift signal‖ = ‖signal‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simpa only [cycleShift, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply] using
    (Fintype.sum_equiv (Equiv.addRight shift)
      (fun index : ZMod length => ‖signal (index + shift)‖ ^ 2)
      (fun index : ZMod length => ‖signal index‖ ^ 2)
      (by intro index; rfl))

/-- The source linear map from all periodic remainder signals to sliding-word signals. -/
noncomputable def slidingTransfer (modulus base width : ℕ) :
    CycleEuclidean length →ₗ[ℂ] CycleEuclidean length where
  toFun signal := WithLp.toLp 2 (fun index =>
    ((base ^ width : ℂ) * signal index -
      signal (index + (width : ZMod length))) / (modulus : ℂ))
  map_add' := by
    intro first second
    ext index
    simp only [PiLp.add_apply]
    ring
  map_smul' := by
    intro scalar signal
    ext index
    simp only [PiLp.smul_apply, RingHom.id_apply]
    ring

omit [NeZero length] in
/-- The coordinate definition is exactly a scalar multiple of identity minus shift. -/
theorem sliding_transfer_vector (modulus base width : ℕ)
    (signal : CycleEuclidean length) :
    slidingTransfer (length := length) modulus base width signal =
      (modulus : ℂ)⁻¹ •
        ((base ^ width : ℂ) • signal -
          cycleShift (width : ZMod length) signal) := by
  ext index
  simp only [slidingTransfer, cycleShift, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, PiLp.smul_apply, PiLp.sub_apply]
  ring

/-- Full-space Euclidean operator bounds, from shift isometry and both triangle inequalities. -/
theorem sliding_transfer_norm_bounds (modulus base width : ℕ)
    [NeZero modulus] (signal : CycleEuclidean length) :
    (((base ^ width : ℝ) - 1) / (modulus : ℝ)) * ‖signal‖ ≤
      ‖slidingTransfer modulus base width signal‖ ∧
      ‖slidingTransfer modulus base width signal‖ ≤
        (((base ^ width : ℝ) + 1) / (modulus : ℝ)) * ‖signal‖ := by
  let shifted := cycleShift (width : ZMod length) signal
  have hshift : ‖shifted‖ = ‖signal‖ := cycle_shift_norm _ _
  have hbaseNorm : ‖(base ^ width : ℂ)‖ = (base ^ width : ℝ) := by simp
  have hqNorm : ‖(modulus : ℂ)⁻¹‖ = (modulus : ℝ)⁻¹ := by simp
  have hq : (0 : ℝ) < modulus := by exact_mod_cast (NeZero.pos modulus)
  have hmul : ‖(base ^ width : ℂ) • signal‖ =
      (base ^ width : ℝ) * ‖signal‖ := by rw [norm_smul, hbaseNorm]
  have hlower : ((base ^ width : ℝ) - 1) * ‖signal‖ ≤
      ‖(base ^ width : ℂ) • signal - shifted‖ := by
    have h := norm_sub_norm_le ((base ^ width : ℂ) • signal) shifted
    rw [hmul, hshift] at h
    nlinarith
  have hupper : ‖(base ^ width : ℂ) • signal - shifted‖ ≤
      ((base ^ width : ℝ) + 1) * ‖signal‖ := by
    have h := norm_sub_le ((base ^ width : ℂ) • signal) shifted
    rw [hmul, hshift] at h
    nlinarith
  rw [sliding_transfer_vector, norm_smul, hqNorm]
  constructor
  · rw [div_mul_eq_mul_div]
    simpa [div_eq_mul_inv, mul_comm, shifted] using
      (div_le_div_of_nonneg_right hlower hq.le)
  · rw [div_mul_eq_mul_div]
    simpa [div_eq_mul_inv, mul_comm, shifted] using
      (div_le_div_of_nonneg_right hupper hq.le)

/-- The lower Euclidean bound makes the full periodic signal map injective. -/
theorem sliding_transfer_injective (modulus base width : ℕ)
    [NeZero modulus] (hbase : 1 < base) (hwidth : 0 < width) :
    Function.Injective (slidingTransfer (length := length) modulus base width) := by
  have hpower : 1 < base ^ width := Nat.one_lt_pow hwidth.ne' hbase
  have hq : (0 : ℝ) < modulus := by exact_mod_cast (NeZero.pos modulus)
  have hpowerR : (1 : ℝ) < (base ^ width : ℝ) := by exact_mod_cast hpower
  have hgain : 0 < ((base ^ width : ℝ) - 1) / (modulus : ℝ) :=
    div_pos (sub_pos.mpr hpowerR) hq
  intro first second heq
  have hzero : slidingTransfer modulus base width (first - second) = 0 := by
    rw [map_sub, heq, sub_self]
  have hbound := (sliding_transfer_norm_bounds modulus base width (first - second)).1
  rw [hzero, norm_zero] at hbound
  have hnorm : ‖first - second‖ = 0 := by
    have hn := norm_nonneg (first - second)
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- The full periodic signal map is a linear equivalence at every positive word width. -/
noncomputable def slidingTransferEquiv (modulus base width : ℕ)
    [NeZero modulus] (hbase : 1 < base) (hwidth : 0 < width) :
    CycleEuclidean length ≃ₗ[ℂ] CycleEuclidean length :=
  let map := slidingTransfer (length := length) modulus base width
  LinearEquiv.ofBijective map
    ⟨sliding_transfer_injective modulus base width hbase hwidth,
      LinearMap.injective_iff_surjective.mp
        (sliding_transfer_injective modulus base width hbase hwidth)⟩

/-- The inverse recovers a complete periodic signal with a certified Euclidean gain. -/
theorem sliding_transfer_inverse_norm_bound (modulus base width : ℕ)
    [NeZero modulus] (hbase : 1 < base) (hwidth : 0 < width)
    (output : CycleEuclidean length) :
    ‖(slidingTransferEquiv modulus base width hbase hwidth).symm output‖ ≤
      ((modulus : ℝ) / ((base ^ width : ℝ) - 1)) * ‖output‖ := by
  let input := (slidingTransferEquiv modulus base width hbase hwidth).symm output
  have hinverse : slidingTransfer modulus base width input = output := by
    exact (slidingTransferEquiv modulus base width hbase hwidth).apply_symm_apply output
  have hbound := (sliding_transfer_norm_bounds modulus base width input).1
  rw [hinverse] at hbound
  have hq : (0 : ℝ) < modulus := by exact_mod_cast (NeZero.pos modulus)
  have hpower : 1 < base ^ width := Nat.one_lt_pow hwidth.ne' hbase
  have hpowerR : (1 : ℝ) < (base ^ width : ℝ) := by exact_mod_cast hpower
  have hpositive : (0 : ℝ) < (base ^ width : ℝ) - 1 := sub_pos.mpr hpowerR
  have hbound' : (((base ^ width : ℝ) - 1) * ‖input‖) /
      (modulus : ℝ) ≤ ‖output‖ := by
    simpa only [div_mul_eq_mul_div] using hbound
  have hprod := (div_le_iff₀ hq).mp hbound'
  have htarget : ‖input‖ ≤
      ((modulus : ℝ) * ‖output‖) / ((base ^ width : ℝ) - 1) :=
    (le_div_iff₀ hpositive).mpr (by nlinarith)
  simpa [input, div_mul_eq_mul_div, mul_comm] using htarget

/-- The actual Euclidean condition number of the complete periodic signal map. -/
theorem sliding_transfer_condition_bound (modulus base width : ℕ)
    [NeZero modulus] (hbase : 1 < base) (hwidth : 0 < width) :
    ‖(slidingTransfer (length := length) modulus base width).toContinuousLinearMap‖ *
        ‖((slidingTransferEquiv (length := length) modulus base width hbase hwidth).symm.toLinearMap
          ).toContinuousLinearMap‖ ≤
      ((base ^ width : ℝ) + 1) / ((base ^ width : ℝ) - 1) := by
  let forward :=
    (slidingTransfer (length := length) modulus base width).toContinuousLinearMap
  let inverse :=
    ((slidingTransferEquiv (length := length) modulus base width hbase hwidth).symm.toLinearMap
      ).toContinuousLinearMap
  have hq : (0 : ℝ) < modulus := by exact_mod_cast (NeZero.pos modulus)
  have hpower : 1 < base ^ width := Nat.one_lt_pow hwidth.ne' hbase
  have hpowerR : (1 : ℝ) < (base ^ width : ℝ) := by exact_mod_cast hpower
  have hpositive : (0 : ℝ) < (base ^ width : ℝ) - 1 := sub_pos.mpr hpowerR
  have hupper : 0 ≤ ((base ^ width : ℝ) + 1) / (modulus : ℝ) := by positivity
  have hinverse : 0 ≤ (modulus : ℝ) / ((base ^ width : ℝ) - 1) := by positivity
  have hforward : ‖forward‖ ≤ ((base ^ width : ℝ) + 1) / (modulus : ℝ) :=
    ContinuousLinearMap.opNorm_le_bound forward hupper
      (fun signal => (sliding_transfer_norm_bounds modulus base width signal).2)
  have hbackward : ‖inverse‖ ≤
      (modulus : ℝ) / ((base ^ width : ℝ) - 1) :=
    ContinuousLinearMap.opNorm_le_bound inverse hinverse
      (fun output => sliding_transfer_inverse_norm_bound modulus base width
        hbase hwidth output)
  change ‖forward‖ * ‖inverse‖ ≤ _
  calc
    ‖forward‖ * ‖inverse‖ ≤
        (((base ^ width : ℝ) + 1) / (modulus : ℝ)) * ‖inverse‖ :=
      mul_le_mul_of_nonneg_right hforward (norm_nonneg _)
    _ ≤ (((base ^ width : ℝ) + 1) / (modulus : ℝ)) *
        ((modulus : ℝ) / ((base ^ width : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hbackward hupper
    _ = ((base ^ width : ℝ) + 1) / ((base ^ width : ℝ) - 1) := by
      field_simp

/-- Every one of the `length` singular values obeys the source's spectral interval. -/
theorem sliding_transfer_singular_value_bounds (modulus base width : ℕ)
    [NeZero modulus] (index : ℕ) (hindex : index < length) :
    ((base ^ width : ℝ) - 1) / (modulus : ℝ) ≤
      (slidingTransfer (length := length) modulus base width).singularValues index ∧
      (slidingTransfer (length := length) modulus base width).singularValues index ≤
        ((base ^ width : ℝ) + 1) / (modulus : ℝ) := by
  let transfer := slidingTransfer (length := length) modulus base width
  have hfinrank : Module.finrank ℂ (CycleEuclidean length) = length := by
    simp [CycleEuclidean, ZMod.card]
  obtain ⟨signal, hsignal⟩ :=
    (transfer.hasEigenvalue_adjoint_comp_self_sq_singularValues
      (hfinrank.symm ▸ hindex)).exists_hasEigenvector
  have hnonzero : signal ≠ 0 := hsignal.2
  have hsquare : ‖transfer signal‖ ^ 2 =
      (transfer.singularValues index) ^ 2 * ‖signal‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    have hadjoint := LinearMap.adjoint_inner_right transfer signal (transfer signal)
    rw [← hadjoint]
    change RCLike.re (inner ℂ signal ((transfer.adjoint ∘ₗ transfer) signal)) = _
    rw [hsignal.apply_eq_smul, inner_smul_right]
    simp
    norm_cast
    ring
  have hnorm : ‖transfer signal‖ =
      transfer.singularValues index * ‖signal‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _)
      (mul_nonneg (transfer.singularValues_nonneg index) (norm_nonneg _))).mp
    nlinarith [hsquare]
  have hpositive : 0 < ‖signal‖ := norm_pos_iff.mpr hnonzero
  have hb := sliding_transfer_norm_bounds modulus base width signal
  change _ ≤ ‖transfer signal‖ ∧ ‖transfer signal‖ ≤ _ at hb
  rw [hnorm] at hb
  constructor
  · exact le_of_mul_le_mul_right hb.1 hpositive
  · exact le_of_mul_le_mul_right hb.2 hpositive

omit [NeZero length] in
/-- The full-space operator acts on the actual periodic remainder cycle as its sliding-word signal. -/
theorem sliding_transfer_on_cycle (modulus base width : ℕ)
    [NeZero modulus] (states : ZMod length → Fin modulus)
    (hcycle : IsDigitCycle base states) :
    slidingTransfer modulus base width (WithLp.toLp 2 (remainderSignal states)) =
      WithLp.toLp 2 (slidingWordSignal base width states) := by
  ext index
  have hbalance := sliding_word_pointwise_balance base width states
    (digit_cycle_is_block_cycle base width states hcycle) index
  simp only [slidingTransfer, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply] at ⊢
  have hq : (modulus : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne modulus)
  apply (div_eq_iff hq).2
  linear_combination -hbalance

/-- Theorem 9: actual cycle Fourier transfer and complete-signal spectral stability. -/
theorem invertible_sliding_word_transfer (modulus base width : ℕ)
    [NeZero modulus] (hbase : 1 < base) (hwidth : 0 < width)
    (states : ZMod length → Fin modulus) (hcycle : IsDigitCycle base states) :
    (∀ harmonic : ZMod length,
      cycleDFT (slidingWordSignal base width states) harmonic =
        (((base ^ width : ℂ) -
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((width * harmonic.val : ℕ) : ℂ) / (length : ℂ))) / (modulus : ℂ)) *
          cycleDFT (remainderSignal states) harmonic ∧
      (cycleDFT (slidingWordSignal base width states) harmonic = 0 ↔
        cycleDFT (remainderSignal states) harmonic = 0)) ∧
    (∀ index < length,
      ((base ^ width : ℝ) - 1) / (modulus : ℝ) ≤
        (slidingTransfer (length := length) modulus base width).singularValues index ∧
      (slidingTransfer (length := length) modulus base width).singularValues index ≤
        ((base ^ width : ℝ) + 1) / (modulus : ℝ)) ∧
    ‖(slidingTransfer (length := length) modulus base width).toContinuousLinearMap‖ *
        ‖((slidingTransferEquiv (length := length) modulus base width hbase hwidth).symm.toLinearMap
          ).toContinuousLinearMap‖ ≤
      ((base ^ width : ℝ) + 1) / ((base ^ width : ℝ) - 1) := by
  refine ⟨?_, ?_, sliding_transfer_condition_bound modulus base width hbase hwidth⟩
  · intro harmonic
    exact ⟨sliding_word_source_dft_formula base width states hcycle harmonic,
      sliding_word_dft_zero_iff base width hbase hwidth states
        (digit_cycle_is_block_cycle base width states hcycle) harmonic⟩
  · intro index hindex
    exact sliding_transfer_singular_value_bounds modulus base width index hindex

end Continuance.NumberOcean
