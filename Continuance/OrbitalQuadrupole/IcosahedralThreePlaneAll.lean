import Continuance.OrbitalQuadrupole.IcosahedralThreePlaneStrong
import Continuance.OrbitalQuadrupole.IcosahedralThreePlaneStrongOther
import Continuance.OrbitalQuadrupole.IcosahedralThreePlaneWorstOther

/-!
# PUB06 Corollary 5.2: all three-retained subsets

Four exact matrix certificates and two physical coordinate symmetries cover
all twenty retained triples. The finite table makes subset coverage explicit.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

/-- The twenty labeled three-axis subsets, in lexicographic order. -/
def icoThreeSubset : Fin 20 → Finset (Fin 6) :=
  ![
    ({0,1,2} : Finset (Fin 6)),
    ({0,1,3} : Finset (Fin 6)),
    ({0,1,4} : Finset (Fin 6)),
    ({0,1,5} : Finset (Fin 6)),
    ({0,2,3} : Finset (Fin 6)),
    ({0,2,4} : Finset (Fin 6)),
    ({0,2,5} : Finset (Fin 6)),
    ({0,3,4} : Finset (Fin 6)),
    ({0,3,5} : Finset (Fin 6)),
    ({0,4,5} : Finset (Fin 6)),
    ({1,2,3} : Finset (Fin 6)),
    ({1,2,4} : Finset (Fin 6)),
    ({1,2,5} : Finset (Fin 6)),
    ({1,3,4} : Finset (Fin 6)),
    ({1,3,5} : Finset (Fin 6)),
    ({1,4,5} : Finset (Fin 6)),
    ({2,3,4} : Finset (Fin 6)),
    ({2,3,5} : Finset (Fin 6)),
    ({2,4,5} : Finset (Fin 6)),
    ({3,4,5} : Finset (Fin 6))
  ]

/-- Every three-element subset appears in the displayed finite table. -/
theorem ico_three_subset_enumeration :
    ∀ S : Finset (Fin 6), S.card = 3 →
      ∃ t : Fin 20, icoThreeSubset t = S := by
  decide


private def icoThreeLowerCertificate (i j k : Fin 6) : Prop :=
  ∀ q : Fin 5 → ℝ,
    0 ≤ q ⬝ᵥ (icoThreeRetainedDefect i j k *ᵥ q)

/-- Every entry in the twenty-subset table meets the printed worst-three-plane
lower bound. Four exact representative matrix certificates supply the seeds. -/
theorem ico_three_table_lower (t : Fin 20) (Q : stfSubspace) :
    icoThreePlaneMinimum * (Q.val * Q.val).trace ≤
      icoRetainedEnergy (icoThreeSubset t) Q := by
  have h012 : icoThreeLowerCertificate 0 1 2 :=
    ico_three_other_worst_defect_nonneg
  have h014 : icoThreeLowerCertificate 0 1 4 :=
    ico_three_strong_other_defect_nonneg
  have h024 : icoThreeLowerCertificate 0 2 4 :=
    ico_three_strong_defect_nonneg
  have h025 : icoThreeLowerCertificate 0 2 5 :=
    ico_three_worst_defect_nonneg
  have h234 : icoThreeLowerCertificate 2 3 4 := by
    simpa [icoThreeLowerCertificate, icoCycleIndex] using
      ico_three_lower_cycle 0 1 2 h012
  have h045 : icoThreeLowerCertificate 0 4 5 := by
    have hs : icoThreeLowerCertificate 4 5 0 := by
      simpa [icoThreeLowerCertificate, icoCycleIndex] using
        ico_three_lower_cycle 2 3 4 h234
    intro q
    have heq : icoThreeRetainedDefect 0 4 5 =
        icoThreeRetainedDefect 4 5 0 := by
      simp only [icoThreeRetainedDefect]
      abel
    rw [heq]
    exact hs q
  have h235 : icoThreeLowerCertificate 2 3 5 := by
    simpa [icoThreeLowerCertificate, icoFlipZIndex] using
      ico_three_lower_flip 2 3 4 h234
  have h145 : icoThreeLowerCertificate 1 4 5 := by
    have hs : icoThreeLowerCertificate 1 5 4 := by
      simpa [icoThreeLowerCertificate, icoFlipZIndex] using
        ico_three_lower_flip 0 4 5 h045
    intro q
    have heq : icoThreeRetainedDefect 1 4 5 =
        icoThreeRetainedDefect 1 5 4 := by
      simp only [icoThreeRetainedDefect]
      abel
    rw [heq]
    exact hs q
  have h013 : icoThreeLowerCertificate 0 1 3 := by
    have hs : icoThreeLowerCertificate 3 0 1 := by
      simpa [icoThreeLowerCertificate, icoCycleIndex] using
        ico_three_lower_cycle 1 4 5 h145
    intro q
    have heq : icoThreeRetainedDefect 0 1 3 =
        icoThreeRetainedDefect 3 0 1 := by
      simp only [icoThreeRetainedDefect]
      abel
    rw [heq]
    exact hs q
  have h023 : icoThreeLowerCertificate 0 2 3 := by
    have hs : icoThreeLowerCertificate 2 3 0 := by
      simpa [icoThreeLowerCertificate, icoCycleIndex] using
        ico_three_lower_cycle 0 1 4 h014
    intro q
    have heq : icoThreeRetainedDefect 0 2 3 =
        icoThreeRetainedDefect 2 3 0 := by
      simp only [icoThreeRetainedDefect]
      abel
    rw [heq]
    exact hs q
  have h015 : icoThreeLowerCertificate 0 1 5 := by
    have hs : icoThreeLowerCertificate 1 0 5 := by
      simpa [icoThreeLowerCertificate, icoFlipZIndex] using
        ico_three_lower_flip 0 1 4 h014
    intro q
    have heq : icoThreeRetainedDefect 0 1 5 =
        icoThreeRetainedDefect 1 0 5 := by
      simp only [icoThreeRetainedDefect]
      abel
    rw [heq]
    exact hs q
  have h245 : icoThreeLowerCertificate 2 4 5 := by
    simpa [icoThreeLowerCertificate, icoCycleIndex] using
      ico_three_lower_cycle 0 2 3 h023
  have h123 : icoThreeLowerCertificate 1 2 3 := by
    simpa [icoThreeLowerCertificate, icoFlipZIndex] using
      ico_three_lower_flip 0 2 3 h023
  have h345 : icoThreeLowerCertificate 3 4 5 := by
    simpa [icoThreeLowerCertificate, icoCycleIndex] using
      ico_three_lower_cycle 1 2 3 h123
  have h125 : icoThreeLowerCertificate 1 2 5 := by
    simpa [icoThreeLowerCertificate, icoFlipZIndex] using
      ico_three_lower_flip 0 2 4 h024
  have h134 : icoThreeLowerCertificate 1 3 4 := by
    have hs : icoThreeLowerCertificate 3 4 1 := by
      simpa [icoThreeLowerCertificate, icoCycleIndex] using
        ico_three_lower_cycle 1 2 5 h125
    intro q
    have heq : icoThreeRetainedDefect 1 3 4 =
        icoThreeRetainedDefect 3 4 1 := by
      simp only [icoThreeRetainedDefect]
      abel
    rw [heq]
    exact hs q
  have h035 : icoThreeLowerCertificate 0 3 5 := by
    have hs : icoThreeLowerCertificate 3 5 0 := by
      simpa [icoThreeLowerCertificate, icoCycleIndex] using
        ico_three_lower_cycle 1 3 4 h134
    intro q
    have heq : icoThreeRetainedDefect 0 3 5 =
        icoThreeRetainedDefect 3 5 0 := by
      simp only [icoThreeRetainedDefect]
      abel
    rw [heq]
    exact hs q
  have h124 : icoThreeLowerCertificate 1 2 4 := by
    have hs : icoThreeLowerCertificate 2 4 1 := by
      simpa [icoThreeLowerCertificate, icoCycleIndex] using
        ico_three_lower_cycle 0 2 5 h025
    intro q
    have heq : icoThreeRetainedDefect 1 2 4 =
        icoThreeRetainedDefect 2 4 1 := by
      simp only [icoThreeRetainedDefect]
      abel
    rw [heq]
    exact hs q
  have h034 : icoThreeLowerCertificate 0 3 4 := by
    have hs : icoThreeLowerCertificate 3 4 0 := by
      simpa [icoThreeLowerCertificate, icoCycleIndex] using
        ico_three_lower_cycle 1 2 4 h124
    intro q
    have heq : icoThreeRetainedDefect 0 3 4 =
        icoThreeRetainedDefect 3 4 0 := by
      simp only [icoThreeRetainedDefect]
      abel
    rw [heq]
    exact hs q
  have h135 : icoThreeLowerCertificate 1 3 5 := by
    simpa [icoThreeLowerCertificate, icoFlipZIndex] using
      ico_three_lower_flip 0 3 4 h034
  fin_cases t
  · simpa [icoThreeSubset] using
      ico_three_lower_of_defect_nonneg 0 1 2
        (by decide) (by decide) (by decide) h012 Q
  · simpa [icoThreeSubset] using
      ico_three_lower_of_defect_nonneg 0 1 3
        (by decide) (by decide) (by decide) h013 Q
  · simpa [icoThreeSubset] using
      ico_three_lower_of_defect_nonneg 0 1 4
        (by decide) (by decide) (by decide) h014 Q
  · simpa [icoThreeSubset] using
      ico_three_lower_of_defect_nonneg 0 1 5
        (by decide) (by decide) (by decide) h015 Q
  · simpa [icoThreeSubset] using
      ico_three_lower_of_defect_nonneg 0 2 3
        (by decide) (by decide) (by decide) h023 Q
  · simpa [icoThreeSubset] using
      ico_three_lower_of_defect_nonneg 0 2 4
        (by decide) (by decide) (by decide) h024 Q
  · simpa [icoThreeSubset] using
      ico_three_lower_of_defect_nonneg 0 2 5
        (by decide) (by decide) (by decide) h025 Q
  · simpa [icoThreeSubset] using
      ico_three_lower_of_defect_nonneg 0 3 4
        (by decide) (by decide) (by decide) h034 Q
  · simpa [icoThreeSubset] using
      ico_three_lower_of_defect_nonneg 0 3 5
        (by decide) (by decide) (by decide) h035 Q
  · simpa [icoThreeSubset] using
      ico_three_lower_of_defect_nonneg 0 4 5
        (by decide) (by decide) (by decide) h045 Q
  · simpa [icoThreeSubset] using
      ico_three_lower_of_defect_nonneg 1 2 3
        (by decide) (by decide) (by decide) h123 Q
  · simpa [icoThreeSubset] using
      ico_three_lower_of_defect_nonneg 1 2 4
        (by decide) (by decide) (by decide) h124 Q
  · simpa [icoThreeSubset] using
      ico_three_lower_of_defect_nonneg 1 2 5
        (by decide) (by decide) (by decide) h125 Q
  · simpa [icoThreeSubset] using
      ico_three_lower_of_defect_nonneg 1 3 4
        (by decide) (by decide) (by decide) h134 Q
  · simpa [icoThreeSubset] using
      ico_three_lower_of_defect_nonneg 1 3 5
        (by decide) (by decide) (by decide) h135 Q
  · simpa [icoThreeSubset] using
      ico_three_lower_of_defect_nonneg 1 4 5
        (by decide) (by decide) (by decide) h145 Q
  · simpa [icoThreeSubset] using
      ico_three_lower_of_defect_nonneg 2 3 4
        (by decide) (by decide) (by decide) h234 Q
  · simpa [icoThreeSubset] using
      ico_three_lower_of_defect_nonneg 2 3 5
        (by decide) (by decide) (by decide) h235 Q
  · simpa [icoThreeSubset] using
      ico_three_lower_of_defect_nonneg 2 4 5
        (by decide) (by decide) (by decide) h245 Q
  · simpa [icoThreeSubset] using
      ico_three_lower_of_defect_nonneg 3 4 5
        (by decide) (by decide) (by decide) h345 Q

/-- The source's worst-three-plane constant is a universal lower bound for
all twenty labeled retained triples, and one such triple attains it. -/
theorem ico_all_three_retained_min_sensitivity :
    (∀ S : Finset (Fin 6), S.card = 3 →
      ∀ Q : stfSubspace,
        icoThreePlaneMinimum * (Q.val * Q.val).trace ≤
          icoRetainedEnergy S Q) ∧
    (∃ S : Finset (Fin 6), S.card = 3 ∧
      ∃ Q : stfSubspace,
        0 < (Q.val * Q.val).trace ∧
        icoRetainedEnergy S Q =
          icoThreePlaneMinimum * (Q.val * Q.val).trace) := by
  constructor
  · intro S hcard Q
    obtain ⟨t, rfl⟩ := ico_three_subset_enumeration S hcard
    exact ico_three_table_lower t Q
  · refine ⟨({0,2,5} : Finset (Fin 6)), by decide, ?_⟩
    exact ico_three_worst_min_sensitivity.2

end Continuance.OrbitalQuadrupole
