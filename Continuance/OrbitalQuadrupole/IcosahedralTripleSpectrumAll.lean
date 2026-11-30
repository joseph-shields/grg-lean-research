import Continuance.OrbitalQuadrupole.IcosahedralTripleSpectrumTransport

/-!
# PUB06 supplement: all twenty retained-triple characteristic polynomials

Four exact representative determinants and two proved coordinate symmetries
cover the twenty labeled retained triples. The result keeps the measured
information matrix, Frobenius metric, source factorization and class sign
in the same checked statement.
-/

namespace Continuance.OrbitalQuadrupole
set_option linter.unnecessarySeqFocus false

private theorem ico_distinct_of_triple_card
    (i j k : Fin 6)
    (h : ({i,j,k} : Finset (Fin 6)).card = 3) :
    i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  constructor
  · intro e
    subst j
    simp at h
    have hle := Finset.card_le_two (a := i) (b := k)
    omega
  constructor
  · intro e
    subst k
    simp at h
    have hle := Finset.card_le_two (a := j) (b := i)
    omega
  · intro e
    subst k
    simp at h
    have hle := Finset.card_le_two (a := i) (b := j)
    omega

private theorem ico_three_information_as_set_sum
    (i j k : Fin 6) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    icoThreeInformation i j k =
      ({i,j,k} : Finset (Fin 6)).sum icoPlaneInfoMatrix := by
  simp [icoThreeInformation, Finset.sum_insert,
    hij, hik, hjk]
  abel

/-- A set has an ordered witness whose actual information characteristic
polynomial equals the supplement's class factorization. -/
def icoTripleSpectrumCertificate (S : Finset (Fin 6)) (s : ℝ) : Prop :=
  ∃ i j k : Fin 6,
    S = {i,j,k} ∧
      ∀ z : ℝ,
        icoThreeActualGeneralizedCharacteristic i j k z =
          icoTripleSourceFactor s z

theorem ico_cycle_triple_spectrum_certificate
    {S : Finset (Fin 6)} {s : ℝ}
    (h : icoTripleSpectrumCertificate S s) :
    icoTripleSpectrumCertificate (S.image icoCycleIndex) s := by
  obtain ⟨i,j,k,hS,hp⟩ := h
  refine ⟨icoCycleIndex i, icoCycleIndex j, icoCycleIndex k, ?_, ?_⟩
  · rw [hS]
    simp
  · intro z
    rw [ico_cycle_triple_characteristic]
    exact hp z

theorem ico_flip_triple_spectrum_certificate
    {S : Finset (Fin 6)} {s : ℝ}
    (h : icoTripleSpectrumCertificate S s) :
    icoTripleSpectrumCertificate (S.image icoFlipZIndex) s := by
  obtain ⟨i,j,k,hS,hp⟩ := h
  refine ⟨icoFlipZIndex i, icoFlipZIndex j, icoFlipZIndex k, ?_, ?_⟩
  · rw [hS]
    simp
  · intro z
    rw [ico_flip_triple_characteristic]
    exact hp z

/-- Every one of the twenty actual triples has the source characteristic
polynomial for its independently checked orientation sign. -/
theorem ico_all_triple_spectrum_certificates (t : Fin 20) :
    icoTripleSpectrumCertificate (icoThreeSubset t)
      (if t ∈ icoNegativeTriple then -1 else 1) := by
  have h012 : icoTripleSpectrumCertificate {0,1,2} (-1) :=
    ⟨0,1,2,rfl,ico_negative_actual_generalized_characteristic⟩
  have h014 : icoTripleSpectrumCertificate {0,1,4} 1 :=
    ⟨0,1,4,rfl,ico_positive_other_actual_generalized_characteristic⟩
  have h024 : icoTripleSpectrumCertificate {0,2,4} 1 :=
    ⟨0,2,4,rfl,ico_positive_actual_generalized_characteristic⟩
  have h025 : icoTripleSpectrumCertificate {0,2,5} (-1) :=
    ⟨0,2,5,rfl,ico_negative_other_actual_generalized_characteristic⟩
  have h234 : icoTripleSpectrumCertificate {2,3,4} (-1) := by
    convert ico_cycle_triple_spectrum_certificate h012 using 1 <;> decide
  have h045 : icoTripleSpectrumCertificate {0,4,5} (-1) := by
    convert ico_cycle_triple_spectrum_certificate h234 using 1 <;> decide
  have h145 : icoTripleSpectrumCertificate {1,4,5} (-1) := by
    convert ico_flip_triple_spectrum_certificate h045 using 1 <;> decide
  have h235 : icoTripleSpectrumCertificate {2,3,5} (-1) := by
    convert ico_flip_triple_spectrum_certificate h234 using 1 <;> decide
  have h013 : icoTripleSpectrumCertificate {0,1,3} (-1) := by
    convert ico_cycle_triple_spectrum_certificate h145 using 1 <;> decide
  have h015 : icoTripleSpectrumCertificate {0,1,5} 1 := by
    convert ico_flip_triple_spectrum_certificate h014 using 1 <;> decide
  have h023 : icoTripleSpectrumCertificate {0,2,3} 1 := by
    convert ico_cycle_triple_spectrum_certificate h014 using 1 <;> decide
  have h123 : icoTripleSpectrumCertificate {1,2,3} 1 := by
    convert ico_flip_triple_spectrum_certificate h023 using 1 <;> decide
  have h245 : icoTripleSpectrumCertificate {2,4,5} 1 := by
    convert ico_cycle_triple_spectrum_certificate h023 using 1 <;> decide
  have h345 : icoTripleSpectrumCertificate {3,4,5} 1 := by
    convert ico_cycle_triple_spectrum_certificate h123 using 1 <;> decide
  have h125 : icoTripleSpectrumCertificate {1,2,5} 1 := by
    convert ico_flip_triple_spectrum_certificate h024 using 1 <;> decide
  have h134 : icoTripleSpectrumCertificate {1,3,4} 1 := by
    convert ico_cycle_triple_spectrum_certificate h125 using 1 <;> decide
  have h035 : icoTripleSpectrumCertificate {0,3,5} 1 := by
    convert ico_cycle_triple_spectrum_certificate h134 using 1 <;> decide
  have h124 : icoTripleSpectrumCertificate {1,2,4} (-1) := by
    convert ico_cycle_triple_spectrum_certificate h025 using 1 <;> decide
  have h034 : icoTripleSpectrumCertificate {0,3,4} (-1) := by
    convert ico_cycle_triple_spectrum_certificate h124 using 1 <;> decide
  have h135 : icoTripleSpectrumCertificate {1,3,5} (-1) := by
    convert ico_flip_triple_spectrum_certificate h034 using 1 <;> decide
  fin_cases t
  · simpa [icoThreeSubset, icoNegativeTriple] using h012
  · simpa [icoThreeSubset, icoNegativeTriple] using h013
  · simpa [icoThreeSubset, icoNegativeTriple] using h014
  · simpa [icoThreeSubset, icoNegativeTriple] using h015
  · simpa [icoThreeSubset, icoNegativeTriple] using h023
  · simpa [icoThreeSubset, icoNegativeTriple] using h024
  · simpa [icoThreeSubset, icoNegativeTriple] using h025
  · simpa [icoThreeSubset, icoNegativeTriple] using h034
  · simpa [icoThreeSubset, icoNegativeTriple] using h035
  · simpa [icoThreeSubset, icoNegativeTriple] using h045
  · simpa [icoThreeSubset, icoNegativeTriple] using h123
  · simpa [icoThreeSubset, icoNegativeTriple] using h124
  · simpa [icoThreeSubset, icoNegativeTriple] using h125
  · simpa [icoThreeSubset, icoNegativeTriple] using h134
  · simpa [icoThreeSubset, icoNegativeTriple] using h135
  · simpa [icoThreeSubset, icoNegativeTriple] using h145
  · simpa [icoThreeSubset, icoNegativeTriple] using h234
  · simpa [icoThreeSubset, icoNegativeTriple] using h235
  · simpa [icoThreeSubset, icoNegativeTriple] using h245
  · simpa [icoThreeSubset, icoNegativeTriple] using h345

/-- The factorization applies to the named, ordered axes in every row of the
source's twenty-triple table. -/
theorem ico_all_triple_actual_characteristic (t : Fin 20) (z : ℝ) :
    icoThreeActualGeneralizedCharacteristic
      (icoTripleAxis t 0) (icoTripleAxis t 1) (icoTripleAxis t 2) z =
        icoTripleSourceFactor
          (if t ∈ icoNegativeTriple then -1 else 1) z := by
  obtain ⟨i,j,k,hS,hpoly⟩ := ico_all_triple_spectrum_certificates t
  have hcanonical :
      ({icoTripleAxis t 0, icoTripleAxis t 1,
        icoTripleAxis t 2} : Finset (Fin 6)) = icoThreeSubset t := by
    simpa [icoTripleAxis] using ico_triple_axes_match_subset t
  have hcard : (icoThreeSubset t).card = 3 := by
    fin_cases t <;> decide
  have hwcard : ({i,j,k} : Finset (Fin 6)).card = 3 := by
    rw [← hS]
    exact hcard
  obtain ⟨hij,hik,hjk⟩ := ico_distinct_of_triple_card i j k hwcard
  have hcij : icoTripleAxis t 0 ≠ icoTripleAxis t 1 :=
    (ico_triple_axis_injective t).ne (by decide)
  have hcik : icoTripleAxis t 0 ≠ icoTripleAxis t 2 :=
    (ico_triple_axis_injective t).ne (by decide)
  have hcjk : icoTripleAxis t 1 ≠ icoTripleAxis t 2 :=
    (ico_triple_axis_injective t).ne (by decide)
  have hG :
      icoThreeInformation
        (icoTripleAxis t 0) (icoTripleAxis t 1)
        (icoTripleAxis t 2) = icoThreeInformation i j k := by
    rw [ico_three_information_as_set_sum _ _ _ hcij hcik hcjk,
      ico_three_information_as_set_sum _ _ _ hij hik hjk,
      hcanonical, hS]
  simpa only [icoThreeActualGeneralizedCharacteristic, hG]
    using hpoly z

/-- The ordinary characteristic determinant of every actual five-coordinate
information operator has the source's one simple and two doubled factors. -/
theorem ico_all_triple_coordinate_characteristic_factorization
    (t : Fin 20) (z : ℝ) :
    let s : ℝ := if t ∈ icoNegativeTriple then -1 else 1
    (z • (1 : Matrix (Fin 5) (Fin 5) ℝ) -
      icoThreeCoordinateInformation
        (icoTripleAxis t 0) (icoTripleAxis t 1)
        (icoTripleAxis t 2)).det =
      (z - icoTripleSimpleRoot s) *
        (z - icoTripleUpperRoot s)^2 *
        (z - icoTripleLowerRoot s)^2 := by
  dsimp
  rw [← ico_three_generalized_eq_coordinate_characteristic,
    ico_all_triple_actual_characteristic]
  exact ico_triple_source_factor_roots _ z (by split_ifs <;> norm_num)

end Continuance.OrbitalQuadrupole
