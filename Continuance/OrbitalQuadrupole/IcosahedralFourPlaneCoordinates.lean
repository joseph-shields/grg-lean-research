import Continuance.OrbitalQuadrupole.IcosahedralErasures

/-!
# PUB06 Corollary 5.2: exact five-coordinate plane energies

The six actual tangent readouts are reduced to two-square STF coordinate
forms. These formulas are the source binding for exact pairwise-erasure
quadratic certificates.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

theorem ico_small_large_product :
    icoSmall * icoLarge = Real.sqrt 5 / 5 := by
  have hp := ico_scalar_moments.2.1
  have hsq : (icoSmall * icoLarge)^2 = (1/5:ℝ) := by
    nlinarith
  have hs5 := ico_sqrt_five_sq
  have htarget : (Real.sqrt 5 / 5)^2 = (1/5:ℝ) := by
    nlinarith
  have hnonneg : 0 ≤ icoSmall * icoLarge :=
    mul_nonneg ico_small_nonneg ico_large_nonneg
  have hroot : 0 ≤ Real.sqrt 5 / 5 := by positivity
  nlinarith

theorem ico_large_small_sq_difference :
    icoLarge^2 - icoSmall^2 = Real.sqrt 5 / 5 := by
  rw [ico_large_sq, ico_small_sq]
  ring

noncomputable def icoPlaneCoordinateEnergy : Fin 6 → (Fin 5 → ℝ) → ℝ :=
  ![fun q =>
      (icoSmall*q 2+icoLarge*q 3)^2 +
      (icoSmall*icoLarge*(q 0+2*q 1)+
        (icoLarge^2-icoSmall^2)*q 4)^2,
    fun q =>
      (icoSmall*q 2-icoLarge*q 3)^2 +
      (-icoSmall*icoLarge*(q 0+2*q 1)+
        (icoLarge^2-icoSmall^2)*q 4)^2,
    fun q =>
      (icoSmall*q 3+icoLarge*q 4)^2 +
      (icoSmall*icoLarge*(q 0-q 1)+
        (icoLarge^2-icoSmall^2)*q 2)^2,
    fun q =>
      (icoSmall*q 3-icoLarge*q 4)^2 +
      (-icoSmall*icoLarge*(q 0-q 1)+
        (icoLarge^2-icoSmall^2)*q 2)^2,
    fun q =>
      (icoLarge*q 2+icoSmall*q 4)^2 +
      (icoSmall*icoLarge*(2*q 0+q 1)+
        (icoSmall^2-icoLarge^2)*q 3)^2,
    fun q =>
      (icoLarge*q 2-icoSmall*q 4)^2 +
      (-icoSmall*icoLarge*(2*q 0+q 1)+
        (icoSmall^2-icoLarge^2)*q 3)^2]

/-- The coordinate quadratic is exactly the squared norm of the physical
tangent plane reading, for each of the six printed normals. -/
theorem ico_plane_coordinate_energy_eq_readout
    (i : Fin 6) (q : Fin 5 → ℝ) :
    icoPlaneCoordinateEnergy i q =
      planeReadout (stfMatrix q) (icoAxis i) ⬝ᵥ
        planeReadout (stfMatrix q) (icoAxis i) := by
  have hs := ico_scalar_moments.1
  fin_cases i
  · simpa [icoPlaneCoordinateEnergy, icoAxis, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using
      (yz_plane_readout_energy q icoSmall icoLarge hs).symm
  · have hunit : icoSmall^2 + (-icoLarge)^2 = 1 := by nlinarith
    simpa [icoPlaneCoordinateEnergy, icoAxis, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using
      (yz_plane_readout_energy q icoSmall (-icoLarge) hunit).symm
  · simpa [icoPlaneCoordinateEnergy, icoAxis, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using
      (xy_plane_readout_energy q icoSmall icoLarge hs).symm
  · have hunit : icoSmall^2 + (-icoLarge)^2 = 1 := by nlinarith
    simpa [icoPlaneCoordinateEnergy, icoAxis, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using
      (xy_plane_readout_energy q icoSmall (-icoLarge) hunit).symm
  · have hunit : icoLarge^2 + icoSmall^2 = 1 := by linarith
    simpa [icoPlaneCoordinateEnergy, icoAxis, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using
      (xz_plane_readout_energy q icoLarge icoSmall hunit).symm
  · have hunit : icoLarge^2 + (-icoSmall)^2 = 1 := by nlinarith
    simpa [icoPlaneCoordinateEnergy, icoAxis, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using
      (xz_plane_readout_energy q icoLarge (-icoSmall) hunit).symm

/-- The two scalar rows of each tangent plane reading in the five STF
coordinate variables. -/
noncomputable def icoFirstCoefficient : Fin 6 → (Fin 5 → ℝ) :=
  ![![0,0,icoSmall,icoLarge,0],
    ![0,0,icoSmall,-icoLarge,0],
    ![0,0,0,icoSmall,icoLarge],
    ![0,0,0,icoSmall,-icoLarge],
    ![0,0,icoLarge,0,icoSmall],
    ![0,0,icoLarge,0,-icoSmall]]

noncomputable def icoTangentCoefficient : Fin 6 → (Fin 5 → ℝ) :=
  let p := icoSmall * icoLarge
  let d := icoLarge^2 - icoSmall^2
  ![![p,2*p,0,0,d],
    ![-p,-2*p,0,0,d],
    ![p,-p,d,0,0],
    ![-p,p,d,0,0],
    ![2*p,p,0,-d,0],
    ![-2*p,-p,0,-d,0]]

/-- Five-by-five information matrix of one actual source plane. -/
noncomputable def icoPlaneInfoMatrix (i : Fin 6) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  vecMulVec (icoFirstCoefficient i) (icoFirstCoefficient i) +
    vecMulVec (icoTangentCoefficient i) (icoTangentCoefficient i)

theorem ico_plane_info_matrix_quadratic
    (i : Fin 6) (q : Fin 5 → ℝ) :
    q ⬝ᵥ (icoPlaneInfoMatrix i *ᵥ q) =
      icoPlaneCoordinateEnergy i q := by
  fin_cases i <;>
    simp [icoPlaneInfoMatrix, icoFirstCoefficient,
      icoTangentCoefficient, icoPlaneCoordinateEnergy,
      Matrix.vecMulVec, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ] <;>
    ring

theorem ico_plane_info_matrix_is_actual_readout
    (i : Fin 6) (q : Fin 5 → ℝ) :
    q ⬝ᵥ (icoPlaneInfoMatrix i *ᵥ q) =
      planeReadout (stfMatrix q) (icoAxis i) ⬝ᵥ
        planeReadout (stfMatrix q) (icoAxis i) := by
  rw [ico_plane_info_matrix_quadratic,
    ico_plane_coordinate_energy_eq_readout]

/-- The Gram matrix of half the STF Frobenius square in the manuscript's
unnormalized five coordinate variables. -/
noncomputable def icoStfHalfFrobeniusMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![(1:ℝ),1/2,0,0,0],
    ![1/2,1,0,0,0],
    ![0,0,1,0,0],
    ![0,0,0,1,0],
    ![0,0,0,0,1]]

theorem ico_half_frobenius_matrix_quadratic (q : Fin 5 → ℝ) :
    q ⬝ᵥ (icoStfHalfFrobeniusMatrix *ᵥ q) =
      (1/2:ℝ) * (stfMatrix q * stfMatrix q).trace := by
  rw [stf_frobenius_sq_coordinates]
  simp [icoStfHalfFrobeniusMatrix, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ]
  ring

/-- The exact matrix whose nonnegative quadratic form would certify the
four-retained 2/5 minimum for a two-axis erasure. -/
noncomputable def icoFourRetainedDefect (i j : Fin 6) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  (8/5:ℝ) • icoStfHalfFrobeniusMatrix -
    icoPlaneInfoMatrix i - icoPlaneInfoMatrix j

theorem ico_four_retained_defect_source
    (i j : Fin 6) (q : Fin 5 → ℝ) :
    q ⬝ᵥ (icoFourRetainedDefect i j *ᵥ q) =
      (4/5:ℝ) * (stfMatrix q * stfMatrix q).trace -
      (planeReadout (stfMatrix q) (icoAxis i) ⬝ᵥ
        planeReadout (stfMatrix q) (icoAxis i)) -
      (planeReadout (stfMatrix q) (icoAxis j) ⬝ᵥ
        planeReadout (stfMatrix q) (icoAxis j)) := by
  simp only [icoFourRetainedDefect, Matrix.sub_mulVec,
    Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
  rw [ico_half_frobenius_matrix_quadratic,
    ico_plane_info_matrix_is_actual_readout,
    ico_plane_info_matrix_is_actual_readout]
  ring

/-- For any two distinct erased axes, the retained-energy gap above 2/5
is precisely the coordinate defect quadratic. -/
theorem ico_four_retained_energy_eq_defect
    (i j : Fin 6) (hij : i ≠ j) (Q : stfSubspace) :
    icoRetainedEnergy (Finset.univ \ ({i,j} : Finset (Fin 6))) Q =
      (2/5:ℝ) * (Q.val * Q.val).trace +
        (stfCoordinates Q) ⬝ᵥ
          (icoFourRetainedDefect i j *ᵥ stfCoordinates Q) := by
  have hcomplement :
      (Finset.univ : Finset (Fin 6)) \
        (Finset.univ \ ({i,j} : Finset (Fin 6))) = {i,j} := by
    ext k
    simp
  have hpair : icoRetainedEnergy ({i,j} : Finset (Fin 6)) Q =
      (planeReadout Q.val (icoAxis i) ⬝ᵥ
        planeReadout Q.val (icoAxis i)) +
      (planeReadout Q.val (icoAxis j) ⬝ᵥ
        planeReadout Q.val (icoAxis j)) := by
    simp [icoRetainedEnergy, hij]
  let q := stfCoordinates Q
  have hQ : stfMatrix q = Q.val := stf_coordinates_reconstruct Q
  have hd := ico_four_retained_defect_source i j q
  rw [hQ] at hd
  have hs := ico_retained_erased_energy
    (Finset.univ \ ({i,j} : Finset (Fin 6))) Q
  rw [hcomplement, hpair] at hs
  linarith

/-- Exact sum-of-squares certificate for the pair of source axes 1 and 2.
This is one of the fifteen two-axis erasure cases. -/
theorem ico_first_erased_pair_defect_sos (q : Fin 5 → ℝ) :
    q ⬝ᵥ (icoFourRetainedDefect 0 1 *ᵥ q) =
      (6/5:ℝ) * (q 0)^2 +
      (8/5-2*icoSmall^2) * (q 2)^2 +
      (8/5-2*icoLarge^2) * (q 3)^2 +
      (6/5:ℝ) * (q 4)^2 := by
  rw [ico_four_retained_defect_source]
  rw [← ico_plane_coordinate_energy_eq_readout 0 q,
    ← ico_plane_coordinate_energy_eq_readout 1 q]
  rw [stf_frobenius_sq_coordinates]
  simp only [icoPlaneCoordinateEnergy, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hp : (icoSmall*icoLarge)^2 = (1/5:ℝ) := by
    nlinarith [ico_scalar_moments.2.1]
  have hd : (icoLarge^2-icoSmall^2)^2 = (1/5:ℝ) := by
    nlinarith [ico_scalar_moments.1, ico_scalar_moments.2.1]
  linear_combination
    -2*(q 0+2*q 1)^2*hp - 2*(q 4)^2*hd

theorem ico_first_erased_pair_defect_nonneg (q : Fin 5 → ℝ) :
    0 ≤ q ⬝ᵥ (icoFourRetainedDefect 0 1 *ᵥ q) := by
  rw [ico_first_erased_pair_defect_sos]
  have hroot : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have hlt : Real.sqrt 5 < 3 := by
    nlinarith [ico_sqrt_five_sq]
  have hsmall : 0 ≤ (8/5:ℝ)-2*icoSmall^2 := by
    rw [ico_small_sq]
    linarith
  have hlarge : 0 ≤ (8/5:ℝ)-2*icoLarge^2 := by
    rw [ico_large_sq]
    linarith
  positivity

theorem ico_first_erased_pair_defect_zero_witness :
    let q : Fin 5 → ℝ := ![0,1,0,0,0]
    q ⬝ᵥ (icoFourRetainedDefect 0 1 *ᵥ q) = 0 ∧
    0 < (stfMatrix q * stfMatrix q).trace := by
  dsimp
  rw [ico_first_erased_pair_defect_sos,
    stf_frobenius_sq_coordinates]
  norm_num

/-- A nonnegative defect quadratic and a positive-norm zero witness give
the exact four-retained least Rayleigh sensitivity for that erased pair. -/
theorem ico_four_retained_min_of_defect_certificate
    (i j : Fin 6) (hij : i ≠ j)
    (hnon : ∀ q : Fin 5 → ℝ,
      0 ≤ q ⬝ᵥ (icoFourRetainedDefect i j *ᵥ q))
    (q₀ : Fin 5 → ℝ)
    (hzero : q₀ ⬝ᵥ (icoFourRetainedDefect i j *ᵥ q₀) = 0)
    (hpositive : 0 < (stfMatrix q₀ * stfMatrix q₀).trace) :
    (∀ Q : stfSubspace,
      (2/5:ℝ) * (Q.val * Q.val).trace ≤
        icoRetainedEnergy (Finset.univ \ ({i,j} : Finset (Fin 6))) Q) ∧
    (∃ Q : stfSubspace,
      0 < (Q.val * Q.val).trace ∧
      icoRetainedEnergy (Finset.univ \ ({i,j} : Finset (Fin 6))) Q =
        (2/5:ℝ) * (Q.val * Q.val).trace) := by
  constructor
  · intro Q
    rw [ico_four_retained_energy_eq_defect i j hij Q]
    have h := hnon (stfCoordinates Q)
    linarith
  · let Q : stfSubspace := ⟨stfMatrix q₀, stf_matrix_is_stf q₀⟩
    refine ⟨Q, hpositive, ?_⟩
    rw [ico_four_retained_energy_eq_defect i j hij Q]
    have hcoords : stfCoordinates Q = q₀ :=
      stf_coordinates_of_matrix q₀
    rw [hcoords, hzero]
    ring

/-- Exact 2/5 least Rayleigh sensitivity for the four retained planes when
the first two printed axes are erased. The all-pair result is proved in
`IcosahedralFourPlaneAllPairs`. -/
theorem ico_first_erased_pair_four_retained_min_sensitivity :
    (∀ Q : stfSubspace,
      (2/5:ℝ) * (Q.val * Q.val).trace ≤
        icoRetainedEnergy (Finset.univ \ ({0,1} : Finset (Fin 6))) Q) ∧
    (∃ Q : stfSubspace,
      0 < (Q.val * Q.val).trace ∧
      icoRetainedEnergy (Finset.univ \ ({0,1} : Finset (Fin 6))) Q =
        (2/5:ℝ) * (Q.val * Q.val).trace) := by
  exact ico_four_retained_min_of_defect_certificate
    0 1 (by decide) ico_first_erased_pair_defect_nonneg
    ![0,1,0,0,0]
    ico_first_erased_pair_defect_zero_witness.1
    ico_first_erased_pair_defect_zero_witness.2

end Continuance.OrbitalQuadrupole
