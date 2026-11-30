import Continuance.SpinReadout.ShotProbability

/-!
# PUB05 confidence: exact finite-shot simultaneous mean bound

Independent centered binary coordinates have sub-Gaussian parameter one.
Their N-shot configuration sum has parameter N, giving both sample-mean
tails. The fifteen-event union bound yields the source factor thirty.
The explicit epsilon formula makes that failure bound exactly delta,
and the closed simultaneous event has probability at least 1 - delta.
-/

namespace Continuance.SpinReadout
open MeasureTheory ProbabilityTheory

abbrev EqualShotIndex (N : ℕ) := sourceShotIndex (fun _ => N)

noncomputable def sourceEqualShotPMF (N : ℕ) (y : Fin 15 → ℝ)
    (hy : ∀ i, |y i| ≤ 1) : PMF (EqualShotIndex N → Bool) :=
  jointShotPMF (fun s => y s.1) (fun s => hy s.1)

theorem source_batch_subgaussian (N : ℕ) (y : Fin 15 → ℝ)
    (hy : ∀ i, |y i| ≤ 1) (i : Fin 15) :
    HasSubgaussianMGF (fun ω : EqualShotIndex N → Bool =>
      ∑ j : Fin N, (binaryValue (ω ⟨i,j⟩) - y i)) (N : NNReal)
        (sourceEqualShotPMF N y hy).toMeasure := by
  classical
  have hinj : Function.Injective (fun j : Fin N => (⟨i,j⟩ : EqualShotIndex N)) := by
    intro j k h
    cases h
    rfl
  have hi := (joint_shot_centered_coordinates_independent
    (fun s : EqualShotIndex N => y s.1) (fun s => hy s.1)).precomp hinj
  have hs (j : Fin N) :
      HasSubgaussianMGF (fun ω : EqualShotIndex N → Bool =>
        binaryValue (ω ⟨i,j⟩) - y i) 1 (sourceEqualShotPMF N y hy).toMeasure :=
    joint_shot_coordinate_subgaussian (fun s : EqualShotIndex N => y s.1)
      (fun s => hy s.1) (⟨i,j⟩ : EqualShotIndex N)
  have h := HasSubgaussianMGF.sum_of_iIndepFun hi
    (s := Finset.univ) (c := fun _ : Fin N => (1 : NNReal)) (fun j _ => hs j)
  simpa [sourceEqualShotPMF] using h

theorem source_mean_right_tail (N : ℕ) (hN : 0 < N) (y : Fin 15 → ℝ)
    (hy : ∀ i, |y i| ≤ 1) (i : Fin 15) (ε : ℝ) (hε : 0 ≤ ε) :
    (sourceEqualShotPMF N y hy).toMeasure.real
      {ω | ε ≤ sourceShotMeans (fun _ => N) ω i - y i} ≤
        Real.exp (-(N : ℝ) * ε^2 / 2) := by
  have h := (source_batch_subgaussian N y hy i).measure_ge_le
    (ε := (N : ℝ) * ε) (mul_nonneg (Nat.cast_nonneg N) hε)
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have he : {ω : EqualShotIndex N → Bool | ε ≤ sourceShotMeans (fun _ => N) ω i - y i} =
      {ω | (N : ℝ)*ε ≤ ∑ j : Fin N, (binaryValue (ω ⟨i,j⟩) - y i)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [source_shot_mean_centered (fun _ => N) (fun _ => hN) y ω i]
    simpa only [mul_comm] using (le_div_iff₀ hn)
  rw [he]
  have ha : -((N : ℝ)*ε)^2 / (2*(N : ℝ)) = -(N : ℝ)*ε^2/2 := by
    field_simp
  simpa only [NNReal.coe_natCast, ha] using h

theorem source_mean_left_tail (N : ℕ) (hN : 0 < N) (y : Fin 15 → ℝ)
    (hy : ∀ i, |y i| ≤ 1) (i : Fin 15) (ε : ℝ) (hε : 0 ≤ ε) :
    (sourceEqualShotPMF N y hy).toMeasure.real
      {ω | ε ≤ -(sourceShotMeans (fun _ => N) ω i - y i)} ≤
        Real.exp (-(N : ℝ) * ε^2 / 2) := by
  have h := (source_batch_subgaussian N y hy i).neg.measure_ge_le
    (ε := (N : ℝ) * ε) (mul_nonneg (Nat.cast_nonneg N) hε)
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have he : {ω : EqualShotIndex N → Bool | ε ≤ -(sourceShotMeans (fun _ => N) ω i - y i)} =
      {ω | (N : ℝ)*ε ≤ -(∑ j : Fin N, (binaryValue (ω ⟨i,j⟩) - y i))} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [source_shot_mean_centered (fun _ => N) (fun _ => hN) y ω i, ← neg_div]
    simpa only [mul_comm] using (le_div_iff₀ hn)
  rw [he]
  have ha : -((N : ℝ)*ε)^2 / (2*(N : ℝ)) = -(N : ℝ)*ε^2/2 := by field_simp
  simpa only [Pi.neg_apply, NNReal.coe_natCast, ha] using h

theorem source_mean_two_tail (N : ℕ) (hN : 0 < N) (y : Fin 15 → ℝ)
    (hy : ∀ i, |y i| ≤ 1) (i : Fin 15) (ε : ℝ) (hε : 0 ≤ ε) :
    (sourceEqualShotPMF N y hy).toMeasure.real
      {ω | ε ≤ |sourceShotMeans (fun _ => N) ω i - y i|} ≤
        2 * Real.exp (-(N : ℝ)*ε^2/2) := by
  have he : {ω : EqualShotIndex N → Bool | ε ≤ |sourceShotMeans (fun _ => N) ω i - y i|} =
      {ω | ε ≤ sourceShotMeans (fun _ => N) ω i - y i} ∪
      {ω | ε ≤ -(sourceShotMeans (fun _ => N) ω i - y i)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
  rw [he]
  calc
    _ ≤ (sourceEqualShotPMF N y hy).toMeasure.real
        {ω | ε ≤ sourceShotMeans (fun _ => N) ω i - y i} +
      (sourceEqualShotPMF N y hy).toMeasure.real
        {ω | ε ≤ -(sourceShotMeans (fun _ => N) ω i - y i)} :=
      measureReal_union_le _ _
    _ ≤ _ := by
      have hr := source_mean_right_tail N hN y hy i ε hε
      have hl := source_mean_left_tail N hN y hy i ε hε
      linarith

theorem source_fifteen_mean_union_bound (N : ℕ) (hN : 0 < N) (y : Fin 15 → ℝ)
    (hy : ∀ i, |y i| ≤ 1) (ε : ℝ) (hε : 0 ≤ ε) :
    (sourceEqualShotPMF N y hy).toMeasure.real
      {ω | ∃ i : Fin 15, ε ≤ |sourceShotMeans (fun _ => N) ω i - y i|} ≤
        30 * Real.exp (-(N : ℝ)*ε^2/2) := by
  have he : {ω : EqualShotIndex N → Bool |
      ∃ i : Fin 15, ε ≤ |sourceShotMeans (fun _ => N) ω i - y i|} =
      ⋃ i : Fin 15, {ω | ε ≤ |sourceShotMeans (fun _ => N) ω i - y i|} := by
    ext ω
    simp
  rw [he]
  calc
    _ ≤ ∑ i : Fin 15, (sourceEqualShotPMF N y hy).toMeasure.real
      {ω | ε ≤ |sourceShotMeans (fun _ => N) ω i - y i|} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ i : Fin 15, 2 * Real.exp (-(N : ℝ)*ε^2/2) := by
      apply Finset.sum_le_sum
      intro i hi
      exact source_mean_two_tail N hN y hy i ε hε
    _ = _ := by simp; ring

noncomputable def sourceConfidenceEpsilon (N : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log (30/δ) / (N : ℝ))

theorem source_confidence_epsilon_pos (N : ℕ) (hN : 0 < N)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) : 0 < sourceConfidenceEpsilon N δ := by
  have hl : 0 < Real.log (30/δ) := by
    apply Real.log_pos
    apply (lt_div_iff₀ hδ).mpr
    linarith
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  unfold sourceConfidenceEpsilon
  apply Real.sqrt_pos.mpr
  positivity

theorem source_confidence_failure_expression (N : ℕ) (hN : 0 < N)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    30 * Real.exp (-(N : ℝ)*(sourceConfidenceEpsilon N δ)^2/2) = δ := by
  have hl : 0 < Real.log (30/δ) := by
    apply Real.log_pos
    apply (lt_div_iff₀ hδ).mpr
    linarith
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : (sourceConfidenceEpsilon N δ)^2 = 2*Real.log (30/δ)/(N : ℝ) :=
    Real.sq_sqrt (by positivity)
  rw [hs]
  have ha : -(N : ℝ)*(2*Real.log (30/δ)/(N : ℝ))/2 = -Real.log (30/δ) := by
    field_simp
  rw [ha, Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 30/δ)]
  field_simp

noncomputable def sourceMeanConfidenceEvent (N : ℕ) (y : Fin 15 → ℝ) (δ : ℝ) :
    Set (EqualShotIndex N → Bool) :=
  {ω | ∀ i : Fin 15, |sourceShotMeans (fun _ => N) ω i - y i| ≤ sourceConfidenceEpsilon N δ}

theorem source_mean_simultaneous_confidence (N : ℕ) (hN : 0 < N)
    (y : Fin 15 → ℝ) (hy : ∀ i, |y i| ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    1-δ ≤ (sourceEqualShotPMF N y hy).toMeasure.real (sourceMeanConfidenceEvent N y δ) := by
  classical
  have hf := source_fifteen_mean_union_bound N hN y hy (sourceConfidenceEpsilon N δ)
    (le_of_lt (source_confidence_epsilon_pos N hN δ hδ hδ1))
  rw [source_confidence_failure_expression N hN δ hδ hδ1] at hf
  have hsub : (sourceMeanConfidenceEvent N y δ)ᶜ ⊆
      {ω | ∃ i : Fin 15, sourceConfidenceEpsilon N δ ≤
        |sourceShotMeans (fun _ => N) ω i - y i|} := by
    intro ω hω
    simp only [sourceMeanConfidenceEvent, Set.mem_compl_iff, Set.mem_ofPred_eq,
      not_forall, not_le] at hω
    obtain ⟨i, hi⟩ := hω
    exact ⟨i, le_of_lt hi⟩
  have hc : (sourceEqualShotPMF N y hy).toMeasure.real (sourceMeanConfidenceEvent N y δ)ᶜ ≤ δ :=
    (measureReal_mono hsub).trans hf
  have hm : MeasurableSet (sourceMeanConfidenceEvent N y δ) := MeasurableSet.of_discrete
  rw [measureReal_compl hm] at hc
  rw [probReal_univ] at hc
  linarith

noncomputable def sourceMaxMeanDeviation (N : ℕ) (y : Fin 15 → ℝ)
    (ω : EqualShotIndex N → Bool) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 15 =>
    |sourceShotMeans (fun _ => N) ω i - y i|)

theorem source_mean_event_iff_max (N : ℕ) (y : Fin 15 → ℝ) (δ : ℝ)
    (ω : EqualShotIndex N → Bool) :
    ω ∈ sourceMeanConfidenceEvent N y δ ↔ sourceMaxMeanDeviation N y ω ≤ sourceConfidenceEpsilon N δ := by
  simp [sourceMeanConfidenceEvent, sourceMaxMeanDeviation, Finset.sup'_le_iff]

end Continuance.SpinReadout
