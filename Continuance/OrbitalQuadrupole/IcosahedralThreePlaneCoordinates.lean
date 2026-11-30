import Continuance.OrbitalQuadrupole.IcosahedralFourPlaneAllPairs

/-!
# PUB06 Corollary 5.2: three-retained information coordinates

The coordinate defect is bound to the actual three tangent readings. Its
nonnegative quadratic form would prove the paper's worst-three-plane bound.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

noncomputable def icoThreePlaneMinimum : ℝ :=
  (3-Real.sqrt 5)/5

noncomputable def icoThreeRetainedDefect (i j k : Fin 6) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  icoPlaneInfoMatrix i + icoPlaneInfoMatrix j + icoPlaneInfoMatrix k -
    (2*icoThreePlaneMinimum) • icoStfHalfFrobeniusMatrix

/-- The three-plane defect is exactly retained energy above the proposed
worst-subset Frobenius sensitivity. -/
theorem ico_three_retained_defect_source
    (i j k : Fin 6) (q : Fin 5 → ℝ) :
    q ⬝ᵥ (icoThreeRetainedDefect i j k *ᵥ q) =
      (planeReadout (stfMatrix q) (icoAxis i) ⬝ᵥ
        planeReadout (stfMatrix q) (icoAxis i)) +
      (planeReadout (stfMatrix q) (icoAxis j) ⬝ᵥ
        planeReadout (stfMatrix q) (icoAxis j)) +
      (planeReadout (stfMatrix q) (icoAxis k) ⬝ᵥ
        planeReadout (stfMatrix q) (icoAxis k)) -
      icoThreePlaneMinimum * (stfMatrix q * stfMatrix q).trace := by
  simp only [icoThreeRetainedDefect, Matrix.sub_mulVec,
    Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul]
  rw [ico_plane_info_matrix_is_actual_readout,
    ico_plane_info_matrix_is_actual_readout,
    ico_plane_info_matrix_is_actual_readout,
    ico_half_frobenius_matrix_quadratic]
  ring

/-- This equality keeps later three-plane certificates attached to actual
retained tangent readings rather than only a coordinate Gram matrix. -/
theorem ico_three_retained_energy_eq_defect
    (i j k : Fin 6) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (Q : stfSubspace) :
    icoRetainedEnergy ({i,j,k} : Finset (Fin 6)) Q =
      icoThreePlaneMinimum * (Q.val * Q.val).trace +
      (stfCoordinates Q) ⬝ᵥ
        (icoThreeRetainedDefect i j k *ᵥ stfCoordinates Q) := by
  have hsum : icoRetainedEnergy ({i,j,k} : Finset (Fin 6)) Q =
      (planeReadout Q.val (icoAxis i) ⬝ᵥ
        planeReadout Q.val (icoAxis i)) +
      (planeReadout Q.val (icoAxis j) ⬝ᵥ
        planeReadout Q.val (icoAxis j)) +
      (planeReadout Q.val (icoAxis k) ⬝ᵥ
        planeReadout Q.val (icoAxis k)) := by
    simp [icoRetainedEnergy, hij, hik, hjk]
    ring
  let q := stfCoordinates Q
  have hQ : stfMatrix q = Q.val := stf_coordinates_reconstruct Q
  have hd := ico_three_retained_defect_source i j k q
  rw [hQ] at hd
  rw [hsum]
  linarith

theorem ico_three_lower_of_defect_nonneg
    (i j k : Fin 6) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hnon : ∀ q : Fin 5 → ℝ,
      0 ≤ q ⬝ᵥ (icoThreeRetainedDefect i j k *ᵥ q))
    (Q : stfSubspace) :
    icoThreePlaneMinimum * (Q.val * Q.val).trace ≤
      icoRetainedEnergy ({i,j,k} : Finset (Fin 6)) Q := by
  rw [ico_three_retained_energy_eq_defect i j k hij hik hjk Q]
  have h := hnon (stfCoordinates Q)
  linarith

/-- A nonnegative exact defect and a positive-norm zero witness give a
sharp three-retained sensitivity certificate for that printed triple. -/
theorem ico_three_retained_min_of_defect_certificate
    (i j k : Fin 6) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hnon : ∀ q : Fin 5 → ℝ,
      0 ≤ q ⬝ᵥ (icoThreeRetainedDefect i j k *ᵥ q))
    (q₀ : Fin 5 → ℝ)
    (hzero : q₀ ⬝ᵥ (icoThreeRetainedDefect i j k *ᵥ q₀) = 0)
    (hpositive : 0 < (stfMatrix q₀ * stfMatrix q₀).trace) :
    (∀ Q : stfSubspace,
      icoThreePlaneMinimum * (Q.val * Q.val).trace ≤
        icoRetainedEnergy ({i,j,k} : Finset (Fin 6)) Q) ∧
    (∃ Q : stfSubspace,
      0 < (Q.val * Q.val).trace ∧
      icoRetainedEnergy ({i,j,k} : Finset (Fin 6)) Q =
        icoThreePlaneMinimum * (Q.val * Q.val).trace) := by
  constructor
  · intro Q
    rw [ico_three_retained_energy_eq_defect i j k hij hik hjk Q]
    have h := hnon (stfCoordinates Q)
    linarith
  · let Q : stfSubspace := ⟨stfMatrix q₀, stf_matrix_is_stf q₀⟩
    refine ⟨Q, hpositive, ?_⟩
    rw [ico_three_retained_energy_eq_defect i j k hij hik hjk Q]
    have hcoords : stfCoordinates Q = q₀ :=
      stf_coordinates_of_matrix q₀
    rw [hcoords, hzero]
    ring

end Continuance.OrbitalQuadrupole
