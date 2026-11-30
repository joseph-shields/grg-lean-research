import Continuance.OrbitalQuadrupole.TwoFullInformationCoordinates
import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# PUB06 Theorem 5.1: exact six-axis geometry

The six normalized normals are written using the two positive coordinate
magnitudes of the manuscript's golden-ratio axes. Exact scalar identities
support the directional moment and plane-readout calculations.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

noncomputable def icoSmall : ℝ := Real.sqrt ((5 - Real.sqrt 5) / 10)
noncomputable def icoLarge : ℝ := Real.sqrt ((5 + Real.sqrt 5) / 10)
noncomputable def icoPhi : ℝ := (1 + Real.sqrt 5) / 2

theorem ico_sqrt_five_sq : (Real.sqrt 5)^2 = (5:ℝ) := by
  norm_num

theorem ico_small_sq : icoSmall ^ 2 = (5 - Real.sqrt 5) / 10 := by
  dsimp [icoSmall]
  rw [Real.sq_sqrt]
  nlinarith [ico_sqrt_five_sq, Real.sqrt_nonneg (5:ℝ)]

theorem ico_large_sq : icoLarge ^ 2 = (5 + Real.sqrt 5) / 10 := by
  dsimp [icoLarge]
  rw [Real.sq_sqrt]
  positivity

theorem ico_small_nonneg : 0 ≤ icoSmall := Real.sqrt_nonneg _
theorem ico_large_nonneg : 0 ≤ icoLarge := Real.sqrt_nonneg _

theorem ico_scalar_moments :
    icoSmall ^ 2 + icoLarge ^ 2 = 1 ∧
    icoSmall ^ 2 * icoLarge ^ 2 = (1/5:ℝ) ∧
    icoSmall ^ 4 + icoLarge ^ 4 = (3/5:ℝ) := by
  have hs : icoSmall ^ 2 + icoLarge ^ 2 = 1 := by
    rw [ico_small_sq, ico_large_sq]
    ring
  have hp : icoSmall ^ 2 * icoLarge ^ 2 = (1/5:ℝ) := by
    rw [ico_small_sq, ico_large_sq]
    nlinarith [ico_sqrt_five_sq]
  refine ⟨hs,hp,?_⟩
  nlinarith [sq_nonneg (icoSmall ^ 2 + icoLarge ^ 2)]

theorem ico_phi_sq : icoPhi ^ 2 = icoPhi + 1 := by
  dsimp [icoPhi]
  nlinarith [ico_sqrt_five_sq]

theorem ico_phi_pos : 0 < icoPhi := by
  dsimp [icoPhi]
  have := Real.sqrt_nonneg (5:ℝ)
  linarith

theorem ico_large_eq_phi_small : icoLarge = icoPhi * icoSmall := by
  have hsq : icoLarge ^ 2 = (icoPhi * icoSmall) ^ 2 := by
    rw [mul_pow, ico_small_sq, ico_large_sq]
    dsimp [icoPhi]
    nlinarith [ico_sqrt_five_sq]
  have hp : 0 ≤ icoPhi * icoSmall :=
    mul_nonneg ico_phi_pos.le ico_small_nonneg
  nlinarith [ico_large_nonneg]

theorem ico_small_eq_normalized_golden :
    icoSmall = 1 / Real.sqrt (1 + icoPhi ^ 2) := by
  have hr2 : (Real.sqrt (1 + icoPhi ^ 2)) ^ 2 =
      1 + icoPhi ^ 2 := Real.sq_sqrt (by positivity)
  have hunit := ico_scalar_moments.1
  rw [ico_large_eq_phi_small] at hunit
  have heq : (icoSmall * Real.sqrt (1 + icoPhi ^ 2)) ^ 2 = 1 := by
    rw [mul_pow, hr2]
    nlinarith [hunit]
  have hp : 0 ≤ icoSmall * Real.sqrt (1 + icoPhi ^ 2) :=
    mul_nonneg ico_small_nonneg (Real.sqrt_nonneg _)
  have hprod : icoSmall * Real.sqrt (1 + icoPhi ^ 2) = 1 := by
    nlinarith
  exact (eq_div_iff (ne_of_gt (Real.sqrt_pos.2 (by positivity)))).mpr hprod

/-- Six oriented representatives of the source's antipodal axes. -/
noncomputable def icoAxis : Fin 6 → Vector3 :=
  ![![0, icoSmall, icoLarge],
    ![0, icoSmall, -icoLarge],
    ![icoSmall, icoLarge, 0],
    ![icoSmall, -icoLarge, 0],
    ![icoLarge, 0, icoSmall],
    ![icoLarge, 0, -icoSmall]]

/-- The unnormalized axes in source equation (5.1), in its printed order. -/
noncomputable def icoPrintedRawAxis : Fin 6 → Vector3 :=
  ![![0, 1, icoPhi], ![0, 1, -icoPhi],
    ![1, icoPhi, 0], ![1, -icoPhi, 0],
    ![icoPhi, 0, 1], ![icoPhi, 0, -1]]

theorem ico_axis_matches_printed_normalization (i : Fin 6) :
    icoAxis i =
      (1 / Real.sqrt (1 + icoPhi ^ 2)) • icoPrintedRawAxis i := by
  have hu := ico_small_eq_normalized_golden
  have hv := ico_large_eq_phi_small
  rw [hu] at hv
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [icoAxis, icoPrintedRawAxis, Pi.smul_apply,
      hu, hv, smul_eq_mul] <;> ring

theorem ico_axis_unit (i : Fin 6) :
    icoAxis i ⬝ᵥ icoAxis i = 1 := by
  have hs := ico_scalar_moments.1
  fin_cases i <;>
    simp [icoAxis, dotProduct, Fin.sum_univ_three] <;> nlinarith

theorem ico_second_moment :
    (∑ i : Fin 6, vecMulVec (icoAxis i) (icoAxis i)) =
      (2:ℝ) • (1 : Tensor3) := by
  have hs := ico_scalar_moments.1
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [icoAxis, Matrix.vecMulVec, Fin.sum_univ_succ,
      Matrix.smul_apply] <;> nlinarith

theorem ico_fourth_moment (a b c d : Fin 3) :
    (∑ i : Fin 6,
      icoAxis i a * icoAxis i b * icoAxis i c * icoAxis i d) =
    (2/5:ℝ) *
      ((if a = b then (1:ℝ) else 0) * (if c = d then 1 else 0) +
       (if a = c then (1:ℝ) else 0) * (if b = d then 1 else 0) +
       (if a = d then (1:ℝ) else 0) * (if b = c then 1 else 0)) := by
  have hs := ico_scalar_moments.1
  have hp := ico_scalar_moments.2.1
  have hf := ico_scalar_moments.2.2
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [icoAxis, Fin.sum_univ_succ] <;>
    nlinarith [hs, hp, hf]

theorem ico_full_vector_energy (Q : stfSubspace) :
    (∑ i : Fin 6,
      (Q.val *ᵥ icoAxis i) ⬝ᵥ (Q.val *ᵥ icoAxis i)) =
      2 * (Q.val * Q.val).trace := by
  simp_rw [one_full_reading_norm_trace]
  rw [← Matrix.trace_sum, ← Finset.mul_sum]
  rw [ico_second_moment]
  simp [Matrix.trace_smul]

theorem ico_longitudinal_energy_coordinates (q : Fin 5 → ℝ) :
    (∑ i : Fin 6,
      (apsidalReadout (stfMatrix q) (icoAxis i)) ^ 2) =
      (4/5:ℝ) * (stfMatrix q * stfMatrix q).trace := by
  rw [stf_frobenius_sq_coordinates]
  have hp := ico_scalar_moments.2.1
  have hf := ico_scalar_moments.2.2
  have hpair :
      (∑ i : Fin 6,
        (apsidalReadout (stfMatrix q) (icoAxis i)) ^ 2) =
      2 * ((q 1 * icoSmall^2 + (-q 0-q 1) * icoLarge^2)^2 +
           (q 0 * icoSmall^2 + q 1 * icoLarge^2)^2 +
           (q 0 * icoLarge^2 + (-q 0-q 1) * icoSmall^2)^2) +
      8 * icoSmall^2 * icoLarge^2 *
        ((q 2)^2 + (q 3)^2 + (q 4)^2) := by
    simp [apsidalReadout, stfMatrix, icoAxis, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ]
    ring
  rw [hpair]
  have hgroup :
      (q 1 * icoSmall^2 + (-q 0-q 1) * icoLarge^2)^2 +
      (q 0 * icoSmall^2 + q 1 * icoLarge^2)^2 +
      (q 0 * icoLarge^2 + (-q 0-q 1) * icoSmall^2)^2 =
      (icoSmall^4 + icoLarge^4 - icoSmall^2 * icoLarge^2) *
        ((q 0)^2 + (q 1)^2 + (q 0+q 1)^2) := by ring
  rw [hgroup]
  simp only [hf, hp]
  linear_combination (8 * ((q 2)^2 + (q 3)^2 + (q 4)^2)) * hp

theorem ico_longitudinal_energy (Q : stfSubspace) :
    (∑ i : Fin 6,
      (apsidalReadout Q.val (icoAxis i)) ^ 2) =
      (4/5:ℝ) * (Q.val * Q.val).trace := by
  rw [← stf_coordinates_reconstruct Q]
  exact ico_longitudinal_energy_coordinates (stfCoordinates Q)

theorem plane_reading_energy_split (Q : Tensor3) (n : Vector3)
    (hn : n ⬝ᵥ n = 1) :
    (planeReadout Q n) ⬝ᵥ (planeReadout Q n) =
      (Q *ᵥ n) ⬝ᵥ (Q *ᵥ n) - (apsidalReadout Q n)^2 := by
  simp [planeReadout, planeProjection, apsidalReadout,
    dotProduct_sub,
    dotProduct_smul, hn, dotProduct_comm]
  ring

theorem ico_plane_reading_tight_frame (Q : stfSubspace) :
    (∑ i : Fin 6,
      (planeReadout Q.val (icoAxis i)) ⬝ᵥ
        (planeReadout Q.val (icoAxis i))) =
      (6/5:ℝ) * (Q.val * Q.val).trace := by
  simp_rw [plane_reading_energy_split Q.val _ (ico_axis_unit _)]
  rw [Finset.sum_sub_distrib, ico_full_vector_energy,
    ico_longitudinal_energy]
  ring

/-- The source's symmetric outer product. -/
noncomputable def planeSymOuter (y n : Vector3) : Tensor3 :=
  (1/2:ℝ) • (vecMulVec y n + vecMulVec n y)

theorem plane_sym_outer_is_stf (y n : Vector3)
    (hy : n ⬝ᵥ y = 0) : IsSTF (planeSymOuter y n) := by
  constructor
  · ext i j
    simp [planeSymOuter, Matrix.transpose_apply, Matrix.vecMulVec,
      Matrix.smul_apply]
    ring
  · simp [planeSymOuter, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_vecMulVec, dotProduct_comm]
    simpa [dotProduct_comm] using hy

theorem plane_sym_outer_adjoint (R : stfSubspace) (y n : Vector3) :
    (R.val * planeSymOuter y n).trace =
      (planeReadout R.val n) ⬝ᵥ y +
        (apsidalReadout R.val n) * (n ⬝ᵥ y) := by
  have hsym : R.val.IsSymm := R.property.1
  have hfirst : (R.val * vecMulVec y n).trace =
      y ⬝ᵥ (R.val *ᵥ n) := by
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
    rw [hsym.dotProduct_mulVec_comm]
    exact dotProduct_comm _ _
  have hsecond : (R.val * vecMulVec n y).trace =
      y ⬝ᵥ (R.val *ᵥ n) := by
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
    exact dotProduct_comm _ _
  rw [planeSymOuter, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_add, Matrix.trace_add, hfirst, hsecond]
  simp [planeReadout, planeProjection, apsidalReadout,
    dotProduct_comm]
  ring

theorem plane_sym_outer_adjoint_tangent (R : stfSubspace) (y n : Vector3)
    (hy : n ⬝ᵥ y = 0) :
    (R.val * planeSymOuter y n).trace =
      (planeReadout R.val n) ⬝ᵥ y := by
  rw [plane_sym_outer_adjoint, hy]
  ring

/-- Euclidean pairing of the six actual tangent plane readings. -/
noncomputable def icoPlanePair (Q R : stfSubspace) : ℝ :=
  ∑ i : Fin 6,
    (planeReadout Q.val (icoAxis i)) ⬝ᵥ
      (planeReadout R.val (icoAxis i))

theorem ico_plane_pair_self (Q : stfSubspace) :
    icoPlanePair Q Q =
      (6/5:ℝ) * (Q.val * Q.val).trace :=
  ico_plane_reading_tight_frame Q

theorem ico_plane_pair_add_left (Q R S : stfSubspace) :
    icoPlanePair (Q+R) S = icoPlanePair Q S + icoPlanePair R S := by
  simp [icoPlanePair, plane_readout_add, add_dotProduct,
    Finset.sum_add_distrib]

theorem ico_plane_pair_add_right (Q R S : stfSubspace) :
    icoPlanePair Q (R+S) = icoPlanePair Q R + icoPlanePair Q S := by
  simp [icoPlanePair, plane_readout_add, dotProduct_add,
    Finset.sum_add_distrib]

theorem ico_plane_pair_comm (Q R : stfSubspace) :
    icoPlanePair Q R = icoPlanePair R Q := by
  simp [icoPlanePair, dotProduct_comm]

theorem ico_plane_pair_frobenius (Q R : stfSubspace) :
    icoPlanePair Q R = (6/5:ℝ) * (Q.val * R.val).trace := by
  have hsum : icoPlanePair (Q+R) (Q+R) =
      icoPlanePair Q Q + 2 * icoPlanePair Q R +
        icoPlanePair R R := by
    rw [ico_plane_pair_add_left, ico_plane_pair_add_right,
      ico_plane_pair_add_right, ico_plane_pair_comm R Q]
    ring
  have htrace : ((Q+R).val * (Q+R).val).trace =
      (Q.val * Q.val).trace + 2 * (Q.val * R.val).trace +
        (R.val * R.val).trace := by
    simp only [Submodule.coe_add, Matrix.add_mul,
      Matrix.mul_add, Matrix.trace_add]
    rw [Matrix.trace_mul_comm R.val Q.val]
    ring
  rw [ico_plane_pair_self, ico_plane_pair_self,
    ico_plane_pair_self, htrace] at hsum
  linarith

theorem stf_frobenius_self_eq_zero (Q : stfSubspace)
    (h : (Q.val * Q.val).trace = 0) : Q = 0 := by
  have h' : (Q.val.transpose * Q.val).trace = 0 := by
    rw [Q.property.1]
    exact h
  rw [← Matrix.vec_dotProduct_vec, dotProduct_self_eq_zero,
    Matrix.vec_eq_zero_iff] at h'
  exact Subtype.ext h'

theorem ico_readout_tangent (Q : stfSubspace) (i : Fin 6) :
    icoAxis i ⬝ᵥ planeReadout Q.val (icoAxis i) = 0 := by
  exact plane_projection_tangent (icoAxis i)
    (Q.val *ᵥ icoAxis i) (ico_axis_unit i)

/-- The unscaled adjoint applied to the six actual plane readings. -/
noncomputable def icoAdjointReadout (Q : stfSubspace) : stfSubspace :=
  ∑ i : Fin 6,
    (⟨planeSymOuter (planeReadout Q.val (icoAxis i)) (icoAxis i),
      plane_sym_outer_is_stf _ _ (ico_readout_tangent Q i)⟩ : stfSubspace)

theorem ico_adjoint_pair (Q R : stfSubspace) :
    (R.val * (icoAdjointReadout Q).val).trace =
      icoPlanePair R Q := by
  simp only [icoAdjointReadout, Submodule.coe_sum,
    Matrix.mul_sum, Matrix.trace_sum, icoPlanePair]
  apply Finset.sum_congr rfl
  intro i hi
  exact plane_sym_outer_adjoint_tangent R _ _
    (ico_readout_tangent Q i)

theorem ico_exact_reconstruction (Q : stfSubspace) :
    Q = (5/6:ℝ) • icoAdjointReadout Q := by
  let D : stfSubspace := Q - (5/6:ℝ) • icoAdjointReadout Q
  have hpair (R : stfSubspace) :
      (R.val * D.val).trace = 0 := by
    change (R.val * (Q.val - (5/6:ℝ) • (icoAdjointReadout Q).val)).trace = 0
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul,
      Matrix.trace_smul, ico_adjoint_pair,
      ico_plane_pair_frobenius]
    ring
  have hD := stf_frobenius_self_eq_zero D (hpair D)
  exact sub_eq_zero.mp hD

theorem ico_printed_inverse (Q : stfSubspace) :
    Q.val = (5/6:ℝ) •
      ∑ i : Fin 6,
        planeSymOuter (planeReadout Q.val (icoAxis i)) (icoAxis i) := by
  have h := congrArg Subtype.val (ico_exact_reconstruction Q)
  simpa only [icoAdjointReadout, Submodule.coe_smul,
    Submodule.coe_sum] using h

end Continuance.OrbitalQuadrupole
