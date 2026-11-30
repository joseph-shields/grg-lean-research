import Continuance.OrbitalQuadrupole.Readout

/-!
# PUB06: finite positive spherical source construction

Nine antipodal pairs on one sphere give a direct finite realization of every
sufficiently small symmetric trace-free quadrupole direction. This is an
alternative positive mass distribution to the manuscript's continuous density;
the latter's displayed fourth-moment integral is a separate source subclaim.
-/

namespace Continuance.OrbitalQuadrupole

open Matrix

noncomputable def diagonalCoordinate : ℝ := Real.sqrt (1 / 2)

theorem diagonal_coordinate_square : diagonalCoordinate ^ 2 = 1 / 2 := by
  exact Real.sq_sqrt (by norm_num)

noncomputable def finiteSphereDirections : Fin 9 → Vector3 :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
    ![diagonalCoordinate, diagonalCoordinate, 0],
    ![diagonalCoordinate, -diagonalCoordinate, 0],
    ![diagonalCoordinate, 0, diagonalCoordinate],
    ![diagonalCoordinate, 0, -diagonalCoordinate],
    ![0, diagonalCoordinate, diagonalCoordinate],
    ![0, diagonalCoordinate, -diagonalCoordinate]]

theorem finite_sphere_directions_unit (k : Fin 9) :
    finiteSphereDirections k ⬝ᵥ finiteSphereDirections k = 1 := by
  fin_cases k <;>
    simp [finiteSphereDirections, dotProduct, Fin.sum_univ_three] <;>
    nlinarith [diagonal_coordinate_square]

noncomputable def finiteSphereWeights (A : Tensor3) (M K : ℝ) : Fin 9 → ℝ :=
  ![M / 9 + K * A 0 0, M / 9 + K * A 1 1, M / 9 + K * A 2 2,
    M / 9 + K * A 0 1, M / 9 - K * A 0 1,
    M / 9 + K * A 0 2, M / 9 - K * A 0 2,
    M / 9 + K * A 1 2, M / 9 - K * A 1 2]

theorem finite_sphere_weights_pos (A : Tensor3) (M K : ℝ)
    (hsmall : ∀ i j : Fin 3, |K * A i j| < M / 9) (k : Fin 9) :
    0 < finiteSphereWeights A M K k := by
  have hplus (i j : Fin 3) : 0 < M / 9 + K * A i j := by
    rcases abs_lt.mp (hsmall i j) with ⟨hl, _⟩
    linarith
  have hminus (i j : Fin 3) : 0 < M / 9 - K * A i j := by
    rcases abs_lt.mp (hsmall i j) with ⟨_, hr⟩
    linarith
  fin_cases k <;> simp [finiteSphereWeights, hplus, hminus]

theorem finite_sphere_total_mass (A : Tensor3) (M K : ℝ)
    (htrace : A.trace = 0) :
    ∑ k : Fin 9, finiteSphereWeights A M K k = M := by
  have hd : A 0 0 + A 1 1 + A 2 2 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_three] using htrace
  simp [finiteSphereWeights, Fin.sum_univ_succ]
  linear_combination K * hd

noncomputable def finiteSphereMoment (A : Tensor3) (M K : ℝ) : Tensor3 :=
  fun i j => ∑ k : Fin 9,
    finiteSphereWeights A M K k *
      (finiteSphereDirections k i * finiteSphereDirections k j -
        if i = j then (1 / 3 : ℝ) else 0)

theorem finite_sphere_moment_eq (A : Tensor3) (M K : ℝ)
    (hsym : A.transpose = A) (htrace : A.trace = 0) :
    finiteSphereMoment A M K = K • A := by
  have hd : A 0 0 + A 1 1 + A 2 2 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_three] using htrace
  have hs : diagonalCoordinate ^ 2 = 1 / 2 := diagonal_coordinate_square
  have hsq : diagonalCoordinate * diagonalCoordinate = 1 / 2 := by
    nlinarith [hs]
  have h10 : A 1 0 = A 0 1 := by
    have h := congrArg (fun B : Tensor3 => B 0 1) hsym
    simpa using h
  have h20 : A 2 0 = A 0 2 := by
    have h := congrArg (fun B : Tensor3 => B 0 2) hsym
    simpa using h
  have h21 : A 2 1 = A 1 2 := by
    have h := congrArg (fun B : Tensor3 => B 1 2) hsym
    simpa using h
  have hKd : K * A 0 0 + K * A 1 1 + K * A 2 2 = 0 := by
    linear_combination K * hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [finiteSphereMoment, finiteSphereWeights, finiteSphereDirections,
      Fin.sum_univ_succ, smul_eq_mul, hsq, h10, h20, h21] <;>
    linarith [hKd]

/-- The two bodies in each pair lie on the sphere of radius R. -/
theorem finite_sphere_pair_radius (R : ℝ) (k : Fin 9) :
    (R • finiteSphereDirections k) ⬝ᵥ (R • finiteSphereDirections k) = R ^ 2 ∧
    (R • (-finiteSphereDirections k)) ⬝ᵥ
      (R • (-finiteSphereDirections k)) = R ^ 2 := by
  have hunit := finite_sphere_directions_unit k
  constructor <;> simp [smul_dotProduct, dotProduct_smul, hunit] <;> ring

/-- Equal positive masses at opposite points have zero dipole, pair by pair. -/
theorem finite_sphere_pair_dipole (A : Tensor3) (M K R : ℝ) (k : Fin 9) :
    (finiteSphereWeights A M K k / 2) • (R • finiteSphereDirections k) +
      (finiteSphereWeights A M K k / 2) • (R • (-finiteSphereDirections k)) = 0 := by
  ext i
  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem finite_sphere_total_dipole (A : Tensor3) (M K R : ℝ) :
    Finset.univ.sum (fun k : Fin 9 =>
      (finiteSphereWeights A M K k / 2) • (R • finiteSphereDirections k) +
        (finiteSphereWeights A M K k / 2) •
          (R • (-finiteSphereDirections k))) = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  exact finite_sphere_pair_dipole A M K R k

/-- The finite antipodal construction realizes the paper's quadrupole scale.
The entrywise bound states the exact positivity neighborhood used here. -/
theorem finite_positive_source_realization (A : Tensor3) (G M R epsilon : ℝ)
    (_hM : 0 < M) (_hG : 0 < G) (_hR : 0 < R)
    (hsym : A.transpose = A) (htrace : A.trace = 0)
    (hsmall : ∀ i j : Fin 3, |(2 * M * epsilon / 15) * A i j| < M / 9) :
    (∀ k : Fin 9, 0 < finiteSphereWeights A M (2 * M * epsilon / 15) k / 2) ∧
    (∑ k : Fin 9, finiteSphereWeights A M (2 * M * epsilon / 15) k) = M ∧
    (G * R ^ 2) • finiteSphereMoment A M (2 * M * epsilon / 15) =
      (2 * G * M * R ^ 2 * epsilon / 15) • A := by
  constructor
  · intro k
    exact div_pos (finite_sphere_weights_pos A M _ hsmall k) (by norm_num)
  constructor
  · exact finite_sphere_total_mass A M _ htrace
  · rw [finite_sphere_moment_eq A M _ hsym htrace]
    ext i j
    simp [smul_eq_mul]
    ring

noncomputable def tensorEntryBound (A : Tensor3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, |A i j|

theorem tensor_entry_le_bound (A : Tensor3) (i j : Fin 3) :
    |A i j| ≤ tensorEntryBound A := by
  have hinner : |A i j| ≤ ∑ k : Fin 3, |A i k| :=
    Finset.single_le_sum (fun k _ => abs_nonneg (A i k)) (Finset.mem_univ j)
  have houter : (∑ k : Fin 3, |A i k|) ≤ tensorEntryBound A := by
    exact Finset.single_le_sum
      (fun k _ => Finset.sum_nonneg (fun l _ => abs_nonneg (A k l)))
      (Finset.mem_univ i)
  exact hinner.trans houter

theorem tensor_entry_bound_nonneg (A : Tensor3) : 0 ≤ tensorEntryBound A := by
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg (A i j)))

/-- Every tensor direction has an explicit positive neighborhood of
perturbation amplitudes for the finite spherical construction. -/
theorem finite_sphere_small_perturbations (A : Tensor3) (M : ℝ) (hM : 0 < M) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ epsilon : ℝ, |epsilon| < delta →
        ∀ i j : Fin 3, |(2 * M * epsilon / 15) * A i j| < M / 9 := by
  let B := tensorEntryBound A
  have hB : 0 ≤ B := tensor_entry_bound_nonneg A
  have hden : 0 < 2 * (1 + B) := by positivity
  refine ⟨1 / (2 * (1 + B)), div_pos (by norm_num) hden, ?_⟩
  intro epsilon hepsilon i j
  have hprod : |epsilon| * (2 * (1 + B)) < 1 := by
    exact (lt_div_iff₀ hden).mp hepsilon
  have hεB : |epsilon| * B < 1 / 2 := by
    nlinarith [abs_nonneg epsilon]
  have hentry : |epsilon * A i j| ≤ |epsilon| * B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (tensor_entry_le_bound A i j) (abs_nonneg epsilon)
  have hnorm : |epsilon * A i j| < 1 / 2 := hentry.trans_lt hεB
  have hcoeff : 0 < 2 * M / 15 := by positivity
  have hbound := mul_lt_mul_of_pos_left hnorm hcoeff
  rw [show (2 * M * epsilon / 15) * A i j = (2 * M / 15) * (epsilon * A i j) by ring,
    abs_mul, abs_of_pos hcoeff]
  nlinarith

/-- All sufficiently small amplitudes give 18 strictly positive point
masses, with fixed total mass, zero dipole and the requested STF moment. -/
theorem finite_positive_source_local (A : Tensor3) (G M R : ℝ)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (hsym : A.transpose = A) (htrace : A.trace = 0) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ epsilon : ℝ, |epsilon| < delta →
        (∀ k : Fin 9, 0 < finiteSphereWeights A M (2 * M * epsilon / 15) k / 2) ∧
        (∑ k : Fin 9, finiteSphereWeights A M (2 * M * epsilon / 15) k) = M ∧
        Finset.univ.sum (fun k : Fin 9 =>
          (finiteSphereWeights A M (2 * M * epsilon / 15) k / 2) •
            (R • finiteSphereDirections k) +
          (finiteSphereWeights A M (2 * M * epsilon / 15) k / 2) •
            (R • (-finiteSphereDirections k))) = 0 ∧
        (G * R ^ 2) • finiteSphereMoment A M (2 * M * epsilon / 15) =
          (2 * G * M * R ^ 2 * epsilon / 15) • A := by
  obtain ⟨delta, hdelta, hsmall⟩ := finite_sphere_small_perturbations A M hM
  refine ⟨delta, hdelta, ?_⟩
  intro epsilon hepsilon
  obtain ⟨hp, hm, hq⟩ := finite_positive_source_realization A G M R epsilon
    hM hG hR hsym htrace (hsmall epsilon hepsilon)
  exact ⟨hp, hm, finite_sphere_total_dipole A M _ R, hq⟩

end Continuance.OrbitalQuadrupole
