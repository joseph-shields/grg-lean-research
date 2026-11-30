import Continuance.OrbitalQuadrupole.ContinuousSphere
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# PUB06: continuous spherical source contraction

The surface integrals are those of ContinuousSphere.lean. This module
supplies linearity for continuous surface observables, then contracts the
checked second and fourth moments with the source tensor.
-/

namespace Continuance.OrbitalQuadrupole

open Matrix MeasureTheory Set

theorem spherical_point_continuous :
    Continuous (fun p : ℝ × ℝ => sphericalPoint p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [sphericalPoint] <;> fun_prop

theorem solid_angle_inner_continuous (F : Vector3 → ℝ) (hF : Continuous F) :
    Continuous (fun theta : ℝ =>
      ∫ phi in (0 : ℝ)..(2 * Real.pi),
        Real.sin theta * F (sphericalPoint theta phi)) := by
  have hjoint : Continuous (fun p : ℝ × ℝ =>
      Real.sin p.1 * F (sphericalPoint p.1 p.2)) := by
    exact (Real.continuous_sin.comp continuous_fst).mul
      (hF.comp spherical_point_continuous)
  have h := continuous_parametric_integral_of_continuous
    (μ := volume) (f := fun theta phi =>
      Real.sin theta * F (sphericalPoint theta phi))
    hjoint (isCompact_Icc : IsCompact (Icc (0 : ℝ) (2 * Real.pi)))
  have heq : (fun theta : ℝ =>
      ∫ phi in (0 : ℝ)..(2 * Real.pi),
        Real.sin theta * F (sphericalPoint theta phi)) =
      (fun theta => ∫ phi in Icc (0 : ℝ) (2 * Real.pi),
        Real.sin theta * F (sphericalPoint theta phi)) := by
    funext theta
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      ← integral_Icc_eq_integral_Ioc]
  rw [heq]
  exact h

theorem solid_angle_const_mul (c : ℝ) (F : Vector3 → ℝ) :
    solidAngleIntegral (fun n => c * F n) = c * solidAngleIntegral F := by
  unfold solidAngleIntegral
  have hpoint (theta phi : ℝ) :
      Real.sin theta * (c * F (sphericalPoint theta phi)) =
        c * (Real.sin theta * F (sphericalPoint theta phi)) := by ring
  simp_rw [hpoint, intervalIntegral.integral_const_mul]

theorem solid_angle_add (F G : Vector3 → ℝ)
    (hF : Continuous F) (hG : Continuous G) :
    solidAngleIntegral (fun n => F n + G n) =
      solidAngleIntegral F + solidAngleIntegral G := by
  have hinner (H : Vector3 → ℝ) (hH : Continuous H) (theta : ℝ) :
      IntervalIntegrable (fun phi =>
        Real.sin theta * H (sphericalPoint theta phi)) volume 0 (2 * Real.pi) := by
    have hs : Continuous (fun phi : ℝ => sphericalPoint theta phi) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp [sphericalPoint] <;> fun_prop
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (hH.comp hs)
  have houterF := (solid_angle_inner_continuous F hF).intervalIntegrable (μ := volume)
    (0 : ℝ) Real.pi
  have houterG := (solid_angle_inner_continuous G hG).intervalIntegrable (μ := volume)
    (0 : ℝ) Real.pi
  unfold solidAngleIntegral
  calc
    _ = ∫ theta in (0 : ℝ)..Real.pi,
          (∫ phi in (0 : ℝ)..(2 * Real.pi),
            Real.sin theta * F (sphericalPoint theta phi)) +
          (∫ phi in (0 : ℝ)..(2 * Real.pi),
            Real.sin theta * G (sphericalPoint theta phi)) := by
      apply intervalIntegral.integral_congr
      intro theta _
      dsimp only
      have heq : (fun phi => Real.sin theta *
          (F (sphericalPoint theta phi) + G (sphericalPoint theta phi))) =
          (fun phi => Real.sin theta * F (sphericalPoint theta phi) +
            Real.sin theta * G (sphericalPoint theta phi)) := by
        funext phi
        ring
      rw [heq]
      exact intervalIntegral.integral_add (hinner F hF theta) (hinner G hG theta)
    _ = _ := intervalIntegral.integral_add houterF houterG

theorem solid_angle_zero : solidAngleIntegral (fun _ => 0) = 0 := by
  simp [solidAngleIntegral]

theorem solid_angle_const (c : ℝ) :
    solidAngleIntegral (fun _ => c) = c * (4 * Real.pi) := by
  simpa [solid_angle_total] using solid_angle_const_mul c (fun _ => 1)

theorem solid_angle_sub (F G : Vector3 → ℝ)
    (hF : Continuous F) (hG : Continuous G) :
    solidAngleIntegral (fun n => F n - G n) =
      solidAngleIntegral F - solidAngleIntegral G := by
  have h := solid_angle_add F (fun n => (-1 : ℝ) * G n) hF
    (continuous_const.mul hG)
  have hneg : solidAngleIntegral (fun n => (-1 : ℝ) * G n) =
      -solidAngleIntegral G := by
    rw [solid_angle_const_mul]
    ring
  rw [hneg] at h
  simpa [sub_eq_add_neg] using h

theorem solid_angle_finset_sum {α : Type*} (s : Finset α)
    (F : α → Vector3 → ℝ) (hF : ∀ x, Continuous (F x)) :
    solidAngleIntegral (fun n => ∑ x ∈ s, F x n) =
      ∑ x ∈ s, solidAngleIntegral (F x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [solid_angle_zero]
  | @insert a s ha ih =>
      have hs : Continuous (fun n => ∑ x ∈ s, F x n) := by
        apply continuous_finset_sum
        intro x _
        exact hF x
      simp only [Finset.sum_insert ha]
      rw [solid_angle_add (F a) (fun n => ∑ x ∈ s, F x n) (hF a) hs, ih]

theorem quadratic_observable_continuous (A : Tensor3) :
    Continuous (fun n : Vector3 => n ⬝ᵥ (A *ᵥ n)) := by
  simp only [dotProduct, Matrix.mulVec]
  apply continuous_finset_sum
  intro i _
  apply Continuous.mul
  · exact continuous_apply i
  · apply continuous_finset_sum
    intro j _
    exact continuous_const.mul (continuous_apply j)

theorem solid_angle_quadratic (A : Tensor3) :
    solidAngleIntegral (fun n => n ⬝ᵥ (A *ᵥ n)) =
      (4 * Real.pi / 3) * A.trace := by
  have hpoint (n : Vector3) :
      n ⬝ᵥ (A *ᵥ n) = ∑ i : Fin 3, ∑ j : Fin 3, A i j * (n i * n j) := by
    simp only [dotProduct, Matrix.mulVec]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hinner (i : Fin 3) :
      Continuous (fun n : Vector3 => ∑ j : Fin 3, A i j * (n i * n j)) := by
    apply continuous_finset_sum
    intro j _
    exact continuous_const.mul ((continuous_apply i).mul (continuous_apply j))
  calc
    _ = solidAngleIntegral (fun n => ∑ i : Fin 3, ∑ j : Fin 3,
          A i j * (n i * n j)) := by
      congr 1
      funext n
      exact hpoint n
    _ = ∑ i : Fin 3, ∑ j : Fin 3,
          A i j * solidAngleIntegral (fun n => n i * n j) := by
      rw [solid_angle_finset_sum Finset.univ _ hinner]
      apply Finset.sum_congr rfl
      intro i _
      rw [solid_angle_finset_sum Finset.univ _]
      · apply Finset.sum_congr rfl
        intro j _
        exact solid_angle_const_mul (A i j) _
      · intro j
        exact continuous_const.mul ((continuous_apply i).mul (continuous_apply j))
    _ = _ := by
      simp_rw [solid_angle_second_moment]
      simp [Fin.sum_univ_three, Matrix.trace]
      ring

theorem continuous_source_density_continuous (A : Tensor3) (M epsilon : ℝ) :
    Continuous (continuousSourceDensity A M epsilon) := by
  unfold continuousSourceDensity
  fun_prop (disch := exact quadratic_observable_continuous A)

theorem continuous_source_total_mass (A : Tensor3) (M epsilon : ℝ)
    (htrace : A.trace = 0) :
    solidAngleIntegral (continuousSourceDensity A M epsilon) = M := by
  have hdensity (n : Vector3) :
      continuousSourceDensity A M epsilon n =
        M / (4 * Real.pi) * 1 +
          (M / (4 * Real.pi) * epsilon) * (n ⬝ᵥ (A *ᵥ n)) := by
    unfold continuousSourceDensity
    ring
  change solidAngleIntegral (fun n => continuousSourceDensity A M epsilon n) = M
  simp_rw [hdensity]
  rw [solid_angle_add]
  · rw [solid_angle_const_mul, solid_angle_const_mul, solid_angle_total,
      solid_angle_quadratic, htrace]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp
    ring
  · exact continuous_const
  · exact continuous_const.mul (quadratic_observable_continuous A)

theorem solid_angle_quadratic_second (A : Tensor3) (i j : Fin 3) :
    solidAngleIntegral (fun n => (n ⬝ᵥ (A *ᵥ n)) * (n i * n j)) =
      4 * Real.pi / 15 *
        (A.trace * (if i = j then (1 : ℝ) else 0) + A i j + A j i) := by
  have hpoint (n : Vector3) :
      (n ⬝ᵥ (A *ᵥ n)) * (n i * n j) =
        ∑ k : Fin 3, ∑ l : Fin 3, A k l * (n k * n l * n i * n j) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hinner (k : Fin 3) :
      Continuous (fun n : Vector3 =>
        ∑ l : Fin 3, A k l * (n k * n l * n i * n j)) := by
    apply continuous_finset_sum
    intro l _
    fun_prop
  calc
    _ = solidAngleIntegral (fun n => ∑ k : Fin 3, ∑ l : Fin 3,
          A k l * (n k * n l * n i * n j)) := by
      congr 1
      funext n
      exact hpoint n
    _ = ∑ k : Fin 3, ∑ l : Fin 3,
          A k l * solidAngleIntegral (fun n => n k * n l * n i * n j) := by
      rw [solid_angle_finset_sum Finset.univ _ hinner]
      apply Finset.sum_congr rfl
      intro k _
      rw [solid_angle_finset_sum Finset.univ _]
      · apply Finset.sum_congr rfl
        intro l _
        exact solid_angle_const_mul (A k l) _
      · intro l
        fun_prop
    _ = _ := by
      simp_rw [solid_angle_fourth_moment]
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_three, Matrix.trace] <;> ring

theorem solid_angle_tracefree_observable (i j : Fin 3) :
    solidAngleIntegral (fun n => n i * n j -
      (if i = j then (1 / 3 : ℝ) else 0)) = 0 := by
  rw [solid_angle_sub]
  · rw [solid_angle_second_moment, solid_angle_const]
    split_ifs <;> ring
  · exact (continuous_apply i).mul (continuous_apply j)
  · exact continuous_const

theorem solid_angle_quadratic_tracefree (A : Tensor3) (i j : Fin 3)
    (hsym : A.transpose = A) (htrace : A.trace = 0) :
    solidAngleIntegral (fun n => (n ⬝ᵥ (A *ᵥ n)) *
      (n i * n j - (if i = j then (1 / 3 : ℝ) else 0))) =
      8 * Real.pi / 15 * A i j := by
  have hpoint (n : Vector3) :
      (n ⬝ᵥ (A *ᵥ n)) *
        (n i * n j - (if i = j then (1 / 3 : ℝ) else 0)) =
      (n ⬝ᵥ (A *ᵥ n)) * (n i * n j) -
        (if i = j then (1 / 3 : ℝ) else 0) * (n ⬝ᵥ (A *ᵥ n)) := by ring
  simp_rw [hpoint]
  rw [solid_angle_sub]
  · rw [solid_angle_quadratic_second, solid_angle_const_mul,
      solid_angle_quadratic, htrace]
    have hji : A j i = A i j := by
      have h := congrFun (congrFun hsym i) j
      simpa [Matrix.transpose_apply] using h
    rw [hji]
    split_ifs <;> ring
  · exact (quadratic_observable_continuous A).mul
      ((continuous_apply i).mul (continuous_apply j))
  · exact continuous_const.mul (quadratic_observable_continuous A)

theorem continuous_source_angular_moment (A : Tensor3) (M epsilon : ℝ)
    (hsym : A.transpose = A) (htrace : A.trace = 0) (i j : Fin 3) :
    solidAngleIntegral (fun n => continuousSourceDensity A M epsilon n *
      (n i * n j - (if i = j then (1 / 3 : ℝ) else 0))) =
      (2 * M * epsilon / 15) * A i j := by
  let obs : Vector3 → ℝ := fun n =>
    n i * n j - (if i = j then (1 / 3 : ℝ) else 0)
  have hobs : Continuous obs := by
    dsimp [obs]
    fun_prop
  have hpoint (n : Vector3) :
      continuousSourceDensity A M epsilon n * obs n =
        M / (4 * Real.pi) * obs n +
          (M / (4 * Real.pi) * epsilon) *
            ((n ⬝ᵥ (A *ᵥ n)) * obs n) := by
    unfold continuousSourceDensity
    ring
  change solidAngleIntegral (fun n => continuousSourceDensity A M epsilon n * obs n) = _
  simp_rw [hpoint]
  rw [solid_angle_add]
  · rw [solid_angle_const_mul, solid_angle_const_mul]
    change M / (4 * Real.pi) * solidAngleIntegral obs +
      M / (4 * Real.pi) * epsilon *
        solidAngleIntegral (fun n => (n ⬝ᵥ (A *ᵥ n)) * obs n) = _
    rw [show solidAngleIntegral obs = 0 from solid_angle_tracefree_observable i j,
      show solidAngleIntegral (fun n => (n ⬝ᵥ (A *ᵥ n)) * obs n) =
        8 * Real.pi / 15 * A i j from
          solid_angle_quadratic_tracefree A i j hsym htrace]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp
    ring
  · exact continuous_const.mul hobs
  · exact continuous_const.mul ((quadratic_observable_continuous A).mul hobs)

theorem continuous_source_moment_eq (A : Tensor3) (G M R epsilon : ℝ)
    (hsym : A.transpose = A) (htrace : A.trace = 0) :
    continuousSourceMoment A G M R epsilon =
      (2 * G * M * R ^ 2 * epsilon / 15) • A := by
  ext i j
  simp only [continuousSourceMoment]
  rw [continuous_source_angular_moment A M epsilon hsym htrace i j]
  simp [smul_eq_mul]
  ring

theorem solid_angle_quadratic_first (A : Tensor3) (i : Fin 3) :
    solidAngleIntegral (fun n => (n ⬝ᵥ (A *ᵥ n)) * n i) = 0 := by
  have hpoint (n : Vector3) :
      (n ⬝ᵥ (A *ᵥ n)) * n i =
        ∑ k : Fin 3, ∑ l : Fin 3, A k l * (n k * n l * n i) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hinner (k : Fin 3) :
      Continuous (fun n : Vector3 =>
        ∑ l : Fin 3, A k l * (n k * n l * n i)) := by
    apply continuous_finset_sum
    intro l _
    fun_prop
  calc
    _ = solidAngleIntegral (fun n => ∑ k : Fin 3, ∑ l : Fin 3,
          A k l * (n k * n l * n i)) := by
      congr 1
      funext n
      exact hpoint n
    _ = ∑ k : Fin 3, ∑ l : Fin 3,
          A k l * solidAngleIntegral (fun n => n k * n l * n i) := by
      rw [solid_angle_finset_sum Finset.univ _ hinner]
      apply Finset.sum_congr rfl
      intro k _
      rw [solid_angle_finset_sum Finset.univ _]
      · apply Finset.sum_congr rfl
        intro l _
        exact solid_angle_const_mul (A k l) _
      · intro l
        fun_prop
    _ = 0 := by simp [solid_angle_third_moment]

theorem continuous_source_total_dipole (A : Tensor3) (M epsilon : ℝ)
    (i : Fin 3) :
    solidAngleIntegral (fun n => continuousSourceDensity A M epsilon n * n i) = 0 := by
  have hpoint (n : Vector3) :
      continuousSourceDensity A M epsilon n * n i =
        M / (4 * Real.pi) * n i +
          (M / (4 * Real.pi) * epsilon) *
            ((n ⬝ᵥ (A *ᵥ n)) * n i) := by
    unfold continuousSourceDensity
    ring
  simp_rw [hpoint]
  rw [solid_angle_add]
  · rw [solid_angle_const_mul, solid_angle_const_mul,
      solid_angle_dipole, solid_angle_quadratic_first]
    ring
  · exact continuous_const.mul (continuous_apply i)
  · exact continuous_const.mul
      ((quadratic_observable_continuous A).mul (continuous_apply i))

end Continuance.OrbitalQuadrupole
