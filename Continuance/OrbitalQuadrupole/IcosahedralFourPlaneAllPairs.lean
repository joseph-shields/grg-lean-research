import Continuance.OrbitalQuadrupole.IcosahedralFourPlaneCross

/-!
# PUB06 Corollary 5.2: symmetry transfer for two-axis erasures

The exact first cross-family certificate is carried along spatial-coordinate
cycles and a coordinate sign flip. These operations preserve the physical
plane energies and the STF Frobenius norm.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

theorem ico_cycle_reverse_coordinates (q : Fin 5 → ℝ) :
    icoCycleCoordinates (icoReverseCycleCoordinates q) = q := by
  funext k
  fin_cases k <;> simp [icoCycleCoordinates, icoReverseCycleCoordinates]
  ring

theorem ico_flip_involutive_coordinates (q : Fin 5 → ℝ) :
    icoFlipZCoordinates (icoFlipZCoordinates q) = q := by
  funext k
  fin_cases k <;> simp [icoFlipZCoordinates]

/-- Cyclic relabeling carries any erased-pair defect to the corresponding
physical source-axis pair. -/
theorem ico_cycle_any_pair_defect (i j : Fin 6) (q : Fin 5 → ℝ) :
    q ⬝ᵥ (icoFourRetainedDefect (icoCycleIndex i) (icoCycleIndex j) *ᵥ q) =
      icoCycleCoordinates q ⬝ᵥ
        (icoFourRetainedDefect i j *ᵥ icoCycleCoordinates q) := by
  rw [ico_four_retained_defect_source,
    ico_four_retained_defect_source]
  rw [← ico_plane_coordinate_energy_eq_readout (icoCycleIndex i) q,
    ← ico_plane_coordinate_energy_eq_readout (icoCycleIndex j) q,
    ← ico_plane_coordinate_energy_eq_readout i (icoCycleCoordinates q),
    ← ico_plane_coordinate_energy_eq_readout j (icoCycleCoordinates q),
    ico_cycle_frobenius,
    ico_cycle_plane_energy i q,
    ico_cycle_plane_energy j q]

/-- The sign flip carries any erased-pair defect to the corresponding
physical source-axis pair. -/
theorem ico_flip_any_pair_defect (i j : Fin 6) (q : Fin 5 → ℝ) :
    q ⬝ᵥ (icoFourRetainedDefect (icoFlipZIndex i) (icoFlipZIndex j) *ᵥ q) =
      icoFlipZCoordinates q ⬝ᵥ
        (icoFourRetainedDefect i j *ᵥ icoFlipZCoordinates q) := by
  rw [ico_four_retained_defect_source,
    ico_four_retained_defect_source]
  rw [← ico_plane_coordinate_energy_eq_readout (icoFlipZIndex i) q,
    ← ico_plane_coordinate_energy_eq_readout (icoFlipZIndex j) q,
    ← ico_plane_coordinate_energy_eq_readout i (icoFlipZCoordinates q),
    ← ico_plane_coordinate_energy_eq_readout j (icoFlipZCoordinates q),
    ico_flip_z_frobenius,
    ico_flip_z_plane_energy i q,
    ico_flip_z_plane_energy j q]

def icoFourPairCertificate (i j : Fin 6) : Prop :=
  (∀ q : Fin 5 → ℝ,
    0 ≤ q ⬝ᵥ (icoFourRetainedDefect i j *ᵥ q)) ∧
  (∃ q : Fin 5 → ℝ,
    q ⬝ᵥ (icoFourRetainedDefect i j *ᵥ q) = 0 ∧
    0 < (stfMatrix q * stfMatrix q).trace)

private theorem ico_swap_defect (i j : Fin 6) :
    icoFourRetainedDefect i j = icoFourRetainedDefect j i := by
  simp only [icoFourRetainedDefect]
  abel

theorem ico_pair_certificate_swap (i j : Fin 6)
    (h : icoFourPairCertificate i j) :
    icoFourPairCertificate j i := by
  simpa only [icoFourPairCertificate, ico_swap_defect] using h

theorem ico_pair_certificate_cycle (i j : Fin 6)
    (h : icoFourPairCertificate i j) :
    icoFourPairCertificate (icoCycleIndex i) (icoCycleIndex j) := by
  rcases h with ⟨hn, ⟨w, hw, hp⟩⟩
  constructor
  · intro q
    rw [ico_cycle_any_pair_defect]
    exact hn _
  · refine ⟨icoReverseCycleCoordinates w, ?_, ?_⟩
    · rw [ico_cycle_any_pair_defect, ico_cycle_reverse_coordinates]
      exact hw
    · have ht := ico_cycle_frobenius (icoReverseCycleCoordinates w)
      rw [ico_cycle_reverse_coordinates] at ht
      rw [← ht]
      exact hp

theorem ico_pair_certificate_flip (i j : Fin 6)
    (h : icoFourPairCertificate i j) :
    icoFourPairCertificate (icoFlipZIndex i) (icoFlipZIndex j) := by
  rcases h with ⟨hn, ⟨w, hw, hp⟩⟩
  constructor
  · intro q
    rw [ico_flip_any_pair_defect]
    exact hn _
  · refine ⟨icoFlipZCoordinates w, ?_, ?_⟩
    · rw [ico_flip_any_pair_defect, ico_flip_involutive_coordinates]
      exact hw
    · have ht := ico_flip_z_frobenius (icoFlipZCoordinates w)
      rw [ico_flip_involutive_coordinates] at ht
      rw [← ht]
      exact hp


/-- Every ordered pair of distinct printed axes has a nonnegative defect
and a positive-norm tensor attaining zero defect. -/
theorem ico_all_distinct_pair_certificate (i j : Fin 6) (hij : i ≠ j) :
    icoFourPairCertificate i j := by
  have h01 : icoFourPairCertificate 0 1 :=
    ⟨ico_first_erased_pair_defect_nonneg,
      ⟨![0,1,0,0,0], ico_first_erased_pair_defect_zero_witness.1,
        ico_first_erased_pair_defect_zero_witness.2⟩⟩
  have h23 : icoFourPairCertificate 2 3 :=
    ⟨fun q => (ico_same_family_pair_defect_nonneg q).1,
      ⟨![1,-1,0,0,0], ico_second_erased_pair_zero_witness.1,
        ico_second_erased_pair_zero_witness.2⟩⟩
  have h45 : icoFourPairCertificate 4 5 :=
    ⟨fun q => (ico_same_family_pair_defect_nonneg q).2,
      ⟨![1,0,0,0,0], ico_third_erased_pair_zero_witness.1,
        ico_third_erased_pair_zero_witness.2⟩⟩
  have h02 : icoFourPairCertificate 0 2 :=
    ico_cross_pair_certificate
  have h24 : icoFourPairCertificate 2 4 := by
    simpa [icoCycleIndex] using ico_pair_certificate_cycle 0 2 h02
  have h12 : icoFourPairCertificate 1 2 := by
    simpa [icoFlipZIndex] using ico_pair_certificate_flip 0 2 h02
  have h04 : icoFourPairCertificate 0 4 := by
    have hs : icoFourPairCertificate 4 0 := by
      simpa [icoCycleIndex] using ico_pair_certificate_cycle 2 4 h24
    exact ico_pair_certificate_swap 4 0 hs
  have h25 : icoFourPairCertificate 2 5 := by
    simpa [icoFlipZIndex] using ico_pair_certificate_flip 2 4 h24
  have h34 : icoFourPairCertificate 3 4 := by
    simpa [icoCycleIndex] using ico_pair_certificate_cycle 1 2 h12
  have h15 : icoFourPairCertificate 1 5 := by
    simpa [icoFlipZIndex] using ico_pair_certificate_flip 0 4 h04
  have h14 : icoFourPairCertificate 1 4 := by
    have hs : icoFourPairCertificate 4 1 := by
      simpa [icoCycleIndex] using ico_pair_certificate_cycle 2 5 h25
    exact ico_pair_certificate_swap 4 1 hs
  have h05 : icoFourPairCertificate 0 5 := by
    have hs : icoFourPairCertificate 5 0 := by
      simpa [icoCycleIndex] using ico_pair_certificate_cycle 3 4 h34
    exact ico_pair_certificate_swap 5 0 hs
  have h35 : icoFourPairCertificate 3 5 := by
    simpa [icoFlipZIndex] using ico_pair_certificate_flip 3 4 h34
  have h13 : icoFourPairCertificate 1 3 := by
    have hs : icoFourPairCertificate 3 1 := by
      simpa [icoCycleIndex] using ico_pair_certificate_cycle 1 5 h15
    exact ico_pair_certificate_swap 3 1 hs
  have h03 : icoFourPairCertificate 0 3 := by
    have hs : icoFourPairCertificate 3 0 := by
      simpa [icoCycleIndex] using ico_pair_certificate_cycle 1 4 h14
    exact ico_pair_certificate_swap 3 0 hs
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h01
  · exact h02
  · exact h03
  · exact h04
  · exact h05
  · exact ico_pair_certificate_swap 0 1 h01
  · exact (hij rfl).elim
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact ico_pair_certificate_swap 0 2 h02
  · exact ico_pair_certificate_swap 1 2 h12
  · exact (hij rfl).elim
  · exact h23
  · exact h24
  · exact h25
  · exact ico_pair_certificate_swap 0 3 h03
  · exact ico_pair_certificate_swap 1 3 h13
  · exact ico_pair_certificate_swap 2 3 h23
  · exact (hij rfl).elim
  · exact h34
  · exact h35
  · exact ico_pair_certificate_swap 0 4 h04
  · exact ico_pair_certificate_swap 1 4 h14
  · exact ico_pair_certificate_swap 2 4 h24
  · exact ico_pair_certificate_swap 3 4 h34
  · exact (hij rfl).elim
  · exact h45
  · exact ico_pair_certificate_swap 0 5 h05
  · exact ico_pair_certificate_swap 1 5 h15
  · exact ico_pair_certificate_swap 2 5 h25
  · exact ico_pair_certificate_swap 3 5 h35
  · exact ico_pair_certificate_swap 4 5 h45
  · exact (hij rfl).elim

/-- Every four-retained subset has sharp least sensitivity 2/5. -/
theorem ico_all_four_retained_min_sensitivity
    (i j : Fin 6) (hij : i ≠ j) :
    (∀ Q : stfSubspace,
      (2/5:ℝ) * (Q.val * Q.val).trace ≤
        icoRetainedEnergy (Finset.univ \ ({i,j} : Finset (Fin 6))) Q) ∧
    (∃ Q : stfSubspace,
      0 < (Q.val * Q.val).trace ∧
      icoRetainedEnergy (Finset.univ \ ({i,j} : Finset (Fin 6))) Q =
        (2/5:ℝ) * (Q.val * Q.val).trace) := by
  rcases ico_all_distinct_pair_certificate i j hij with ⟨hn, ⟨q, hz, hp⟩⟩
  exact ico_four_retained_min_of_defect_certificate i j hij hn q hz hp

end Continuance.OrbitalQuadrupole
