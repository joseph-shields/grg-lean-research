import Continuance.SourcePairFiltering.RootPinningConcrete

/-!
# PUB04 pinning endpoint profiles

For the actual 240-root resolvent, the normalized entrywise-square profile
converges entrywise to the uniform matrix as the positive pinning depth tends
to zero, and to the identity matrix as the depth tends to infinity. The proofs
scale the resolvent and its common square-diagonal normalizer before taking
the limits; the unscaled resolvent itself diverges at zero depth.
-/

namespace Continuance.SourcePairFiltering
open Filter
open scoped Topology

private theorem scaledResolventCoeff_zero (eigen : ℝ) (heigen : 0 < eigen) :
    Tendsto (fun a : ℝ => a / (eigen + a)) (𝓝[>] 0) (𝓝 0) := by
  have hn : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun a : ℝ => eigen + a) (𝓝[>] 0) (𝓝 eigen) := by
    simpa using tendsto_const_nhds.add hn
  have h := hn.div hd heigen.ne'
  convert h using 1
  simp

private theorem scaledResolventCoeff_top (eigen : ℝ) :
    Tendsto (fun a : ℝ => a / (eigen + a)) atTop (𝓝 1) := by
  have hInv : Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hd : Tendsto (fun a : ℝ => 1 + eigen * a⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hInv.const_mul eigen)
  have h : Tendsto (fun a : ℝ => (1 : ℝ) / (1 + eigen * a⁻¹)) atTop (𝓝 1) := by
    convert (tendsto_const_nhds.div hd (by norm_num : (1 : ℝ) ≠ 0)) using 1
    simp
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  have hne : a ≠ 0 := ne_of_gt ha
  field_simp [hne]
  ring

private theorem scaledResolventCoeff_zeroMode :
    Tendsto (fun a : ℝ => a / (rootLaplacianEigenvalue 0 + a))
      (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hap : 0 < a := ha
  simp [rootLaplacianEigenvalue, ne_of_gt hap]

private theorem scaledResolventCoeff_zero_all (l : Fin 5) :
    Tendsto (fun a : ℝ => a / (rootLaplacianEigenvalue l + a))
      (𝓝[>] 0) (𝓝 (if l = 0 then 1 else 0)) := by
  by_cases hl : l = 0
  · subst l
    simpa using scaledResolventCoeff_zeroMode
  · have he : 0 < rootLaplacianEigenvalue l := by
      fin_cases l <;> simp_all [rootLaplacianEigenvalue]
    simpa [hl] using scaledResolventCoeff_zero
      (rootLaplacianEigenvalue l) he

private theorem scaledRootResolvent_formula (a : ℝ) (i j : Fin 240) :
    a * rootSpectralResolvent a i j =
      ∑ l : Fin 5, (a / (rootLaplacianEigenvalue l + a)) *
        rootTableProjector l i j := by
  simp only [rootSpectralResolvent, spectralResolvent, spectralKernel,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem scaledRootResolvent_zero (i j : Fin 240) :
    Tendsto (fun a : ℝ => a * rootSpectralResolvent a i j)
      (𝓝[>] 0) (𝓝 (1 / 240)) := by
  have h : Tendsto
      (fun a : ℝ => ∑ l : Fin 5,
        (a / (rootLaplacianEigenvalue l + a)) * rootTableProjector l i j)
      (𝓝[>] 0)
      (𝓝 (∑ l : Fin 5,
        (if l = 0 then (1 : ℝ) else 0) * rootTableProjector l i j)) := by
    apply tendsto_finsetSum
    intro l _
    exact (scaledResolventCoeff_zero_all l).mul tendsto_const_nhds
  have heq : (∑ l : Fin 5,
      (if l = 0 then (1 : ℝ) else 0) * rootTableProjector l i j) = 1 / 240 := by
    simp [root_table_projector_zero_constant]
  rw [heq] at h
  simpa only [← scaledRootResolvent_formula] using h


private theorem scaledRootResolvent_top (i j : Fin 240) :
    Tendsto (fun a : ℝ => a * rootSpectralResolvent a i j)
      atTop (𝓝 ((1 : Matrix (Fin 240) (Fin 240) ℝ) i j)) := by
  have h : Tendsto
      (fun a : ℝ => ∑ l : Fin 5,
        (a / (rootLaplacianEigenvalue l + a)) * rootTableProjector l i j)
      atTop
      (𝓝 (∑ l : Fin 5, rootTableProjector l i j)) := by
    apply tendsto_finsetSum
    intro l _
    simpa using (scaledResolventCoeff_top (rootLaplacianEigenvalue l)).mul
      (tendsto_const_nhds (x := rootTableProjector l i j))
  have heq : (∑ l : Fin 5, rootTableProjector l i j) =
      (1 : Matrix (Fin 240) (Fin 240) ℝ) i j := by
    simpa only [Matrix.sum_apply] using
      congrArg (fun M : Matrix (Fin 240) (Fin 240) ℝ => M i j)
        root_table_projector_complete
  rw [heq] at h
  simpa only [← scaledRootResolvent_formula] using h


private theorem scaledRootNormalizer_formula (a : ℝ) (i : Fin 240) :
    a ^ 2 * rootPinningNormalizer a =
      ∑ j : Fin 240, (a * rootSpectralResolvent a i j) ^ 2 := by
  rw [← root_spectral_resolvent_square_diagonal a i,
    Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hs := congrArg (fun M : Matrix (Fin 240) (Fin 240) ℝ => M j i)
    (root_spectral_resolvent_symmetric a)
  simp only [Matrix.transpose_apply] at hs
  rw [hs]
  ring

private theorem scaledRootNormalizer_zero :
    Tendsto (fun a : ℝ => a ^ 2 * rootPinningNormalizer a)
      (𝓝[>] 0) (𝓝 (1 / 240)) := by
  have h : Tendsto
      (fun a : ℝ => ∑ j : Fin 240,
        (a * rootSpectralResolvent a (0 : Fin 240) j) ^ 2)
      (𝓝[>] 0) (𝓝 (∑ _j : Fin 240, (1 / 240 : ℝ) ^ 2)) := by
    apply tendsto_finsetSum
    intro j _
    exact (scaledRootResolvent_zero 0 j).pow 2
  have heq : (∑ _j : Fin 240, (1 / 240 : ℝ) ^ 2) = 1 / 240 := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    norm_num
  rw [heq] at h
  simpa only [← scaledRootNormalizer_formula] using h

private theorem scaledRootNormalizer_top :
    Tendsto (fun a : ℝ => a ^ 2 * rootPinningNormalizer a)
      atTop (𝓝 1) := by
  have h : Tendsto
      (fun a : ℝ => ∑ j : Fin 240,
        (a * rootSpectralResolvent a (0 : Fin 240) j) ^ 2)
      atTop
      (𝓝 (∑ j : Fin 240,
        ((1 : Matrix (Fin 240) (Fin 240) ℝ) 0 j) ^ 2)) := by
    apply tendsto_finsetSum
    intro j _
    exact (scaledRootResolvent_top 0 j).pow 2
  have heq : (∑ j : Fin 240,
      ((1 : Matrix (Fin 240) (Fin 240) ℝ) 0 j) ^ 2) = 1 := by
    simp [Matrix.one_apply]
  rw [heq] at h
  simpa only [← scaledRootNormalizer_formula] using h


private theorem rootPinningProfile_scaled_formula (a : ℝ) (ha : 0 < a)
    (i j : Fin 240) :
    rootPinningProfile a i j =
      (a * rootSpectralResolvent a i j) ^ 2 /
        (a ^ 2 * rootPinningNormalizer a) := by
  rw [rootPinningProfile, pinning_profile_source_formula]
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hn0 : rootPinningNormalizer a ≠ 0 :=
    ne_of_gt (root_pinning_normalizer_positive a ha)
  field_simp

theorem root_pinning_profile_zero_limit (i j : Fin 240) :
    Tendsto (fun a : ℝ => rootPinningProfile a i j)
      (𝓝[>] 0) (𝓝 (1 / 240)) := by
  have hnum := (scaledRootResolvent_zero i j).pow 2
  have hden := scaledRootNormalizer_zero
  have h : Tendsto
      (fun a : ℝ => (a * rootSpectralResolvent a i j) ^ 2 /
        (a ^ 2 * rootPinningNormalizer a))
      (𝓝[>] 0) (𝓝 (1 / 240)) := by
    convert hnum.div hden (by norm_num : (1 / 240 : ℝ) ≠ 0) using 1
    norm_num
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (rootPinningProfile_scaled_formula a ha i j).symm

theorem root_pinning_profile_top_limit (i j : Fin 240) :
    Tendsto (fun a : ℝ => rootPinningProfile a i j)
      atTop (𝓝 ((1 : Matrix (Fin 240) (Fin 240) ℝ) i j)) := by
  have hnum := (scaledRootResolvent_top i j).pow 2
  have hden := scaledRootNormalizer_top
  have h : Tendsto
      (fun a : ℝ => (a * rootSpectralResolvent a i j) ^ 2 /
        (a ^ 2 * rootPinningNormalizer a))
      atTop (𝓝 (((1 : Matrix (Fin 240) (Fin 240) ℝ) i j) ^ 2 / 1)) := by
    exact hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
  have hs : ((1 : Matrix (Fin 240) (Fin 240) ℝ) i j) ^ 2 / 1 =
      (1 : Matrix (Fin 240) (Fin 240) ℝ) i j := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [hs] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  exact (rootPinningProfile_scaled_formula a ha i j).symm

private theorem scaledRootClassValue_formula (a : ℝ) (s : Fin 5) :
    a * rootResolventClassValue a s =
      ∑ l : Fin 5,
        (a / (rootLaplacianEigenvalue l + a)) *
          (rootClassCoefficient l s / 240) := by
  simp only [rootResolventClassValue, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem scaledRootClassValue_zero (s : Fin 5) :
    Tendsto (fun a : ℝ => a * rootResolventClassValue a s)
      (𝓝[>] 0) (𝓝 (1 / 240)) := by
  have h : Tendsto
      (fun a : ℝ => ∑ l : Fin 5,
        (a / (rootLaplacianEigenvalue l + a)) *
          (rootClassCoefficient l s / 240))
      (𝓝[>] 0)
      (𝓝 (∑ l : Fin 5,
        (if l = 0 then (1 : ℝ) else 0) *
          (rootClassCoefficient l s / 240))) := by
    apply tendsto_finsetSum
    intro l _
    exact (scaledResolventCoeff_zero_all l).mul tendsto_const_nhds
  have heq : (∑ l : Fin 5,
      (if l = 0 then (1 : ℝ) else 0) *
        (rootClassCoefficient l s / 240)) = 1 / 240 := by
    have h0 : rootClassCoefficient 0 s = 1 := by
      fin_cases s <;> norm_num [rootClassCoefficient]
    simp [h0]
  rw [heq] at h
  simpa only [← scaledRootClassValue_formula] using h

private theorem rootPinningClassValue_scaled_formula (a : ℝ) (ha : 0 < a)
    (s : Fin 5) :
    rootPinningClassValue a s =
      (a * rootResolventClassValue a s) ^ 2 /
        (a ^ 2 * rootPinningNormalizer a) := by
  rw [rootPinningClassValue]
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hn0 : rootPinningNormalizer a ≠ 0 :=
    ne_of_gt (root_pinning_normalizer_positive a ha)
  field_simp

private theorem rootPinningClassValue_zero (s : Fin 5) :
    Tendsto (fun a : ℝ => rootPinningClassValue a s)
      (𝓝[>] 0) (𝓝 (1 / 240)) := by
  have hnum := (scaledRootClassValue_zero s).pow 2
  have hden := scaledRootNormalizer_zero
  have h : Tendsto
      (fun a : ℝ => (a * rootResolventClassValue a s) ^ 2 /
        (a ^ 2 * rootPinningNormalizer a))
      (𝓝[>] 0) (𝓝 (1 / 240)) := by
    convert hnum.div hden (by norm_num : (1 / 240 : ℝ) ≠ 0) using 1
    norm_num
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (rootPinningClassValue_scaled_formula a ha s).symm

/-- Every screened root sector's pinning eigenvalue vanishes at zero depth. -/
theorem root_pinning_screened_factor_zero_limit
    (l : Fin 5) (hl : l ≠ 0) :
    Tendsto (fun a : ℝ => rootPinningFactor a l) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto
      (fun a : ℝ => ∑ s : Fin 5,
        classInverseWeight rootClassWeight rootSectorRank
          rootClassCoefficient l s * (240 * rootPinningClassValue a s))
      (𝓝[>] 0)
      (𝓝 (∑ s : Fin 5,
        classInverseWeight rootClassWeight rootSectorRank
          rootClassCoefficient l s * (240 * (1 / 240 : ℝ)))) := by
    apply tendsto_finsetSum
    intro s _
    exact tendsto_const_nhds.mul
      (tendsto_const_nhds.mul (rootPinningClassValue_zero s))
  have heq : (∑ s : Fin 5,
      classInverseWeight rootClassWeight rootSectorRank
        rootClassCoefficient l s * (240 * (1 / 240 : ℝ))) = 0 := by
    fin_cases l <;> norm_num [classInverseWeight, rootClassWeight,
      rootClassPopulation, rootSectorRank, rootClassCoefficient,
      Fin.sum_univ_five] at *
  rw [heq] at h
  simpa only [rootPinningFactor] using h

/-- With a fixed linear response, filtering both sides at vanishing depth
removes every positive graph sector. -/
theorem root_screened_response_zero_limit
    (response : Fin 5 → ℝ) (l : Fin 5) (hl : l ≠ 0) :
    Tendsto
      (fun a : ℝ => rootSectorTraceFilter l
        (rootPinningProfile a *
          spectralKernel rootTableProjector response *
            rootPinningProfile a))
      (𝓝[>] 0) (𝓝 0) := by
  have hf := root_pinning_screened_factor_zero_limit l hl
  have h : Tendsto
      (fun a : ℝ => rootPinningFactor a l * response l * rootPinningFactor a l)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hf.mul (tendsto_const_nhds (x := response l))).mul hf
  simpa only [root_trace_filter_pinning_response] using h

end Continuance.SourcePairFiltering
