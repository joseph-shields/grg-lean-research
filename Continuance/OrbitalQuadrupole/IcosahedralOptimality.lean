import Continuance.OrbitalQuadrupole.IcosahedralCovariance

/-!
# PUB06 Theorem 5.1: universal six-plane sensitivity bound

Every unit-normal plane reading has information trace one in the
Frobenius-orthonormal five-dimensional STF basis. Six planes therefore have
trace six, and their weakest directional sensitivity cannot exceed 6/5.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

noncomputable def icoBasisA : ℝ := 1 / Real.sqrt 2
noncomputable def icoBasisB : ℝ := 1 / Real.sqrt 6

theorem ico_basis_a_sq : icoBasisA ^ 2 = (1/2:ℝ) := by
  dsimp [icoBasisA]
  have h : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp
  nlinarith

theorem ico_basis_b_sq : icoBasisB ^ 2 = (1/6:ℝ) := by
  dsimp [icoBasisB]
  have h : (Real.sqrt 6)^2 = (6:ℝ) := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp
  nlinarith

noncomputable def icoFrobeniusBasis : Fin 5 → stfSubspace :=
  ![⟨stfMatrix ![icoBasisA,-icoBasisA,0,0,0], stf_matrix_is_stf _⟩,
    ⟨stfMatrix ![icoBasisB,icoBasisB,0,0,0], stf_matrix_is_stf _⟩,
    ⟨stfMatrix ![0,0,icoBasisA,0,0], stf_matrix_is_stf _⟩,
    ⟨stfMatrix ![0,0,0,icoBasisA,0], stf_matrix_is_stf _⟩,
    ⟨stfMatrix ![0,0,0,0,icoBasisA], stf_matrix_is_stf _⟩]

private theorem ico_trace_scalar (x y z : ℝ)
    (hunit : x^2 + y^2 + z^2 = 1) :
    icoBasisA^2 * ((x^2+y^2) - (x^2-y^2)^2) +
    icoBasisB^2 * ((x^2+y^2+4*z^2) - (x^2+y^2-2*z^2)^2) +
    icoBasisA^2 * ((x^2+y^2) - 4*x^2*y^2) +
    icoBasisA^2 * ((x^2+z^2) - 4*x^2*z^2) +
    icoBasisA^2 * ((y^2+z^2) - 4*y^2*z^2) = 1 := by
  rw [ico_basis_a_sq, ico_basis_b_sq]
  have hpoly :
      (1/2:ℝ) * ((x^2+y^2) - (x^2-y^2)^2) +
      (1/6:ℝ) * ((x^2+y^2+4*z^2) - (x^2+y^2-2*z^2)^2) +
      (1/2:ℝ) * ((x^2+y^2) - 4*x^2*y^2) +
      (1/2:ℝ) * ((x^2+z^2) - 4*x^2*z^2) +
      (1/2:ℝ) * ((y^2+z^2) - 4*y^2*z^2) =
      (5/3:ℝ) * (x^2+y^2+z^2) -
        (2/3:ℝ) * (x^2+y^2+z^2)^2 := by ring
  rw [hpoly, hunit]
  norm_num

theorem one_plane_information_trace (n : Vector3)
    (hn : n ⬝ᵥ n = 1) :
    (∑ k : Fin 5,
      (planeReadout (icoFrobeniusBasis k).val n) ⬝ᵥ
        (planeReadout (icoFrobeniusBasis k).val n)) = 1 := by
  have hunit : (n 0)^2 + (n 1)^2 + (n 2)^2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, pow_two] using hn
  have hform :
      (∑ k : Fin 5,
        (planeReadout (icoFrobeniusBasis k).val n) ⬝ᵥ
          (planeReadout (icoFrobeniusBasis k).val n)) =
      icoBasisA^2 * (((n 0)^2+(n 1)^2) - ((n 0)^2-(n 1)^2)^2) +
      icoBasisB^2 * (((n 0)^2+(n 1)^2+4*(n 2)^2) -
        ((n 0)^2+(n 1)^2-2*(n 2)^2)^2) +
      icoBasisA^2 * (((n 0)^2+(n 1)^2) - 4*(n 0)^2*(n 1)^2) +
      icoBasisA^2 * (((n 0)^2+(n 2)^2) - 4*(n 0)^2*(n 2)^2) +
      icoBasisA^2 * (((n 1)^2+(n 2)^2) - 4*(n 1)^2*(n 2)^2) := by
    simp_rw [plane_reading_energy_split (icoFrobeniusBasis _).val n hn]
    simp [icoFrobeniusBasis, apsidalReadout, stfMatrix,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  rw [hform]
  exact ico_trace_scalar (n 0) (n 1) (n 2) hunit

theorem ico_frobenius_basis_unit (k : Fin 5) :
    ((icoFrobeniusBasis k).val * (icoFrobeniusBasis k).val).trace = 1 := by
  fin_cases k <;>
    simp [icoFrobeniusBasis, stf_frobenius_sq_coordinates,
      ico_basis_a_sq, ico_basis_b_sq] <;> try ring
  all_goals rw [ico_basis_b_sq] <;> norm_num

theorem six_plane_information_trace (ell : Fin 6 → Vector3)
    (hunit : ∀ i, ell i ⬝ᵥ ell i = 1) :
    (∑ k : Fin 5, ∑ i : Fin 6,
      (planeReadout (icoFrobeniusBasis k).val (ell i)) ⬝ᵥ
        (planeReadout (icoFrobeniusBasis k).val (ell i))) = 6 := by
  rw [Finset.sum_comm]
  simp_rw [one_plane_information_trace (ell _) (hunit _)]
  norm_num [Fin.sum_univ_succ]

theorem six_plane_weakest_direction_le_mean (ell : Fin 6 → Vector3)
    (hunit : ∀ i, ell i ⬝ᵥ ell i = 1) :
    ∃ Q : stfSubspace,
      (Q.val * Q.val).trace = 1 ∧
      (∑ i : Fin 6,
        (planeReadout Q.val (ell i)) ⬝ᵥ
          (planeReadout Q.val (ell i))) ≤ (6/5:ℝ) := by
  let f (k : Fin 5) : ℝ :=
    ∑ i : Fin 6,
      (planeReadout (icoFrobeniusBasis k).val (ell i)) ⬝ᵥ
        (planeReadout (icoFrobeniusBasis k).val (ell i))
  have hsum : (∑ k : Fin 5, f k) = 6 :=
    six_plane_information_trace ell hunit
  have hsome : ∃ k : Fin 5, f k ≤ (6/5:ℝ) := by
    by_contra h
    push Not at h
    have hstrict : (∑ _k : Fin 5, (6/5:ℝ)) < ∑ k : Fin 5, f k := by
      apply Finset.sum_lt_sum_of_nonempty (by simp)
      intro k hk
      exact h k
    norm_num at hstrict
    linarith
  obtain ⟨k,hk⟩ := hsome
  exact ⟨icoFrobeniusBasis k, ico_frobenius_basis_unit k, hk⟩

/-- The six printed axes attain the universal maximum of the weakest
directional sensitivity among six unit-normal plane designs. -/
theorem ico_six_plane_e_optimality :
    (∀ Q : stfSubspace,
      (Q.val * Q.val).trace = 1 →
      (∑ i : Fin 6,
        (planeReadout Q.val (icoAxis i)) ⬝ᵥ
          (planeReadout Q.val (icoAxis i))) = (6/5:ℝ)) ∧
    (∀ (ell : Fin 6 → Vector3),
      (∀ i, ell i ⬝ᵥ ell i = 1) →
      ∃ Q : stfSubspace,
        (Q.val * Q.val).trace = 1 ∧
        (∑ i : Fin 6,
          (planeReadout Q.val (ell i)) ⬝ᵥ
            (planeReadout Q.val (ell i))) ≤ (6/5:ℝ)) := by
  constructor
  · intro Q hQ
    rw [ico_plane_reading_tight_frame, hQ]
    ring
  · exact six_plane_weakest_direction_le_mean

end Continuance.OrbitalQuadrupole
