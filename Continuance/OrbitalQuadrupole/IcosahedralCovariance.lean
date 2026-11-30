import Continuance.OrbitalQuadrupole.IcosahedralMoments
import Continuance.OrbitalQuadrupole.TwoFullPhysicalInformation

/-!
# PUB06 Theorem 5.1: covariance of the six-plane inverse

An explicit finite probability model records independent, centered and
isotropic tangent errors for the six normalized plane readings. The exact
adjoint inverse transports that covariance to STF Frobenius coordinates.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

/-- The tensor error produced by applying the printed inverse to tangent
data errors. -/
noncomputable def icoNoiseTensor (e : Fin 6 → Vector3)
    (he : ∀ i, icoAxis i ⬝ᵥ e i = 0) : stfSubspace :=
  (5/6:ℝ) •
    ∑ i : Fin 6,
      (⟨planeSymOuter (e i) (icoAxis i),
        plane_sym_outer_is_stf _ _ (he i)⟩ : stfSubspace)

theorem plane_sym_outer_add (y z n : Vector3) :
    planeSymOuter (y+z) n = planeSymOuter y n + planeSymOuter z n := by
  ext a b
  simp [planeSymOuter, Matrix.vecMulVec,
    Matrix.add_apply, Matrix.smul_apply, Pi.add_apply]
  ring

/-- Applying the printed inverse to noisy plane readings equals the true
tensor plus the precisely defined reconstruction error. -/
theorem ico_noisy_reconstruction (Q : stfSubspace)
    (e : Fin 6 → Vector3)
    (he : ∀ i, icoAxis i ⬝ᵥ e i = 0) :
    (5/6:ℝ) •
      (∑ i : Fin 6,
        planeSymOuter
          (planeReadout Q.val (icoAxis i) + e i) (icoAxis i)) =
      Q.val + (icoNoiseTensor e he).val := by
  simp_rw [plane_sym_outer_add, Finset.sum_add_distrib,
    smul_add]
  rw [← ico_printed_inverse Q]
  rfl

theorem ico_noise_tensor_pair (R : stfSubspace)
    (e : Fin 6 → Vector3) (he : ∀ i, icoAxis i ⬝ᵥ e i = 0) :
    (R.val * (icoNoiseTensor e he).val).trace =
      (5/6:ℝ) *
        ∑ i : Fin 6,
          (planeReadout R.val (icoAxis i)) ⬝ᵥ e i := by
  simp only [icoNoiseTensor, Submodule.coe_smul,
    Submodule.coe_sum, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_sum, Matrix.trace_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact plane_sym_outer_adjoint_tangent R (e i) (icoAxis i) (he i)

/-- Finite weighted average; normalization and positivity are hypotheses of
the covariance theorem, rather than built into this algebraic operation. -/
noncomputable def icoExpectation {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω, p ω * f ω

theorem ico_noise_tensor_mean_zero {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (e : Ω → Fin 6 → Vector3)
    (he : ∀ ω i, icoAxis i ⬝ᵥ e ω i = 0)
    (hmean : ∀ i (u : Vector3),
      icoExpectation p (fun ω => u ⬝ᵥ e ω i) = 0)
    (R : stfSubspace) :
    icoExpectation p (fun ω =>
      (R.val * (icoNoiseTensor (e ω) (he ω)).val).trace) = 0 := by
  simp_rw [ico_noise_tensor_pair]
  simp only [icoExpectation, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  have h := hmean i (planeReadout R.val (icoAxis i))
  change (∑ ω, p ω *
    (planeReadout R.val (icoAxis i) ⬝ᵥ e ω i)) = 0 at h
  calc
    (∑ ω, p ω * ((5/6:ℝ) *
      (planeReadout R.val (icoAxis i) ⬝ᵥ e ω i))) =
        (5/6:ℝ) * ∑ ω, p ω *
          (planeReadout R.val (icoAxis i) ⬝ᵥ e ω i) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ω hω
            ring
    _ = 0 := by rw [h]; ring

theorem ico_weighted_sum_product {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (a b : Ω → Fin 6 → ℝ) :
    icoExpectation p (fun ω => (∑ i, a ω i) * (∑ j, b ω j)) =
      ∑ i : Fin 6, ∑ j : Fin 6,
        icoExpectation p (fun ω => a ω i * b ω j) := by
  simp only [icoExpectation]
  simp_rw [Fintype.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  funext i
  rw [Finset.sum_comm]

theorem ico_projection_of_readout (R : stfSubspace) (i : Fin 6) :
    planeProjection (icoAxis i)
      (planeReadout R.val (icoAxis i)) =
        planeReadout R.val (icoAxis i) := by
  simp [planeProjection, ico_readout_tangent R i]

/-- Component-free covariance contract for independent isotropic tangent
errors. It states the centered second moment for all vector test directions,
including the normal component projection. -/
def IcoTangentCovariance {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (e : Ω → Fin 6 → Vector3) (sigmaSq : ℝ) : Prop :=
  ∀ (i j : Fin 6) (u v : Vector3),
    icoExpectation p (fun ω =>
      (u ⬝ᵥ e ω i) * (v ⬝ᵥ e ω j)) =
      if i = j then
        sigmaSq * (planeProjection (icoAxis i) u ⬝ᵥ
          planeProjection (icoAxis j) v)
      else 0

/-- Covariance transport expressed only through a centered data covariance
table. This form applies to any noise distribution with the stated finite
second moments; the finite weighted model below is one realization. -/
noncomputable def icoCovarianceFromData
    (C : Fin 6 → Fin 6 → Vector3 → Vector3 → ℝ)
    (Q R : stfSubspace) : ℝ :=
  (25/36:ℝ) *
    ∑ i : Fin 6, ∑ j : Fin 6,
      C i j (planeReadout Q.val (icoAxis i))
        (planeReadout R.val (icoAxis j))

theorem ico_covariance_transport_isotropic
    (C : Fin 6 → Fin 6 → Vector3 → Vector3 → ℝ)
    (sigmaSq : ℝ)
    (hC : ∀ i j u v,
      C i j u v = if i = j then
        sigmaSq * (planeProjection (icoAxis i) u ⬝ᵥ
          planeProjection (icoAxis j) v)
      else 0)
    (Q R : stfSubspace) :
    icoCovarianceFromData C Q R =
      (5/6:ℝ) * sigmaSq * (Q.val * R.val).trace := by
  unfold icoCovarianceFromData
  simp_rw [hC]
  simp_rw [ico_projection_of_readout]
  simp [Finset.mul_sum]
  rw [← Finset.mul_sum]
  rw [← Finset.mul_sum]
  change (25/36:ℝ) * (sigmaSq * icoPlanePair Q R) = _
  rw [ico_plane_pair_frobenius]
  ring

theorem ico_noise_reading_sum_covariance {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (e : Ω → Fin 6 → Vector3)
    (sigmaSq : ℝ) (hcov : IcoTangentCovariance p e sigmaSq)
    (Q R : stfSubspace) :
    icoExpectation p (fun ω =>
      (∑ i : Fin 6, planeReadout Q.val (icoAxis i) ⬝ᵥ e ω i) *
      (∑ j : Fin 6, planeReadout R.val (icoAxis j) ⬝ᵥ e ω j)) =
      sigmaSq * icoPlanePair Q R := by
  rw [ico_weighted_sum_product]
  have hterm (i j : Fin 6) :
      icoExpectation p (fun ω =>
        (planeReadout Q.val (icoAxis i) ⬝ᵥ e ω i) *
        (planeReadout R.val (icoAxis j) ⬝ᵥ e ω j)) =
      if i = j then
        sigmaSq * ((planeReadout Q.val (icoAxis i)) ⬝ᵥ
          (planeReadout R.val (icoAxis j)))
      else 0 := by
    rw [hcov i j (planeReadout Q.val (icoAxis i))
      (planeReadout R.val (icoAxis j))]
    rw [ico_projection_of_readout Q i,
      ico_projection_of_readout R j]
  simp_rw [hterm]
  simp [icoPlanePair, Finset.mul_sum]

theorem ico_noise_tensor_covariance {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (e : Ω → Fin 6 → Vector3)
    (he : ∀ ω i, icoAxis i ⬝ᵥ e ω i = 0)
    (sigmaSq : ℝ) (hcov : IcoTangentCovariance p e sigmaSq)
    (Q R : stfSubspace) :
    icoExpectation p (fun ω =>
      ((Q.val * (icoNoiseTensor (e ω) (he ω)).val).trace) *
      ((R.val * (icoNoiseTensor (e ω) (he ω)).val).trace)) =
      (5/6:ℝ) * sigmaSq * (Q.val * R.val).trace := by
  simp_rw [ico_noise_tensor_pair]
  have hscale :
      icoExpectation p (fun ω =>
        ((5/6:ℝ) *
          (∑ i : Fin 6, planeReadout Q.val (icoAxis i) ⬝ᵥ e ω i)) *
        ((5/6:ℝ) *
          (∑ j : Fin 6, planeReadout R.val (icoAxis j) ⬝ᵥ e ω j))) =
      ((5/6:ℝ)^2) *
        icoExpectation p (fun ω =>
          (∑ i : Fin 6, planeReadout Q.val (icoAxis i) ⬝ᵥ e ω i) *
          (∑ j : Fin 6, planeReadout R.val (icoAxis j) ⬝ᵥ e ω j)) := by
    unfold icoExpectation
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω hω
    ring
  rw [hscale, ico_noise_reading_sum_covariance p e sigmaSq hcov Q R,
    ico_plane_pair_frobenius]
  ring

/-- The covariance is `(5/6) sigmaSq` times the identity in every
Frobenius-orthonormal STF coordinate frame. -/
theorem ico_noise_covariance_orthonormal_coordinates
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (e : Ω → Fin 6 → Vector3)
    (he : ∀ ω i, icoAxis i ⬝ᵥ e ω i = 0)
    (sigmaSq : ℝ) (hcov : IcoTangentCovariance p e sigmaSq)
    (E : Tensor3) (hE : E.transpose * E = 1)
    (u v : Fin 5 → ℝ) :
    let F := twoFullPhysicalCoordinateLinearEquiv E hE
    icoExpectation p (fun ω =>
      ((F u).val * (icoNoiseTensor (e ω) (he ω)).val).trace *
      ((F v).val * (icoNoiseTensor (e ω) (he ω)).val).trace) =
        (5/6:ℝ) * sigmaSq * (u ⬝ᵥ v) := by
  dsimp
  rw [ico_noise_tensor_covariance p e he sigmaSq hcov]
  rw [← two_full_physical_coordinate_frobenius_pair E hE u v]
  rfl

theorem ico_finite_noise_covariance_theorem
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (e : Ω → Fin 6 → Vector3)
    (_hp0 : ∀ ω, 0 ≤ p ω) (_hp1 : (∑ ω, p ω) = 1)
    (he : ∀ ω i, icoAxis i ⬝ᵥ e ω i = 0)
    (sigmaSq : ℝ) (_hsigma : 0 ≤ sigmaSq)
    (hmean : ∀ i (u : Vector3),
      icoExpectation p (fun ω => u ⬝ᵥ e ω i) = 0)
    (hcov : IcoTangentCovariance p e sigmaSq) :
    (∀ R : stfSubspace,
      icoExpectation p (fun ω =>
        (R.val * (icoNoiseTensor (e ω) (he ω)).val).trace) = 0) ∧
    (∀ (E : Tensor3) (hE : E.transpose * E = 1)
      (u v : Fin 5 → ℝ),
      let F := twoFullPhysicalCoordinateLinearEquiv E hE
      icoExpectation p (fun ω =>
        ((F u).val * (icoNoiseTensor (e ω) (he ω)).val).trace *
        ((F v).val * (icoNoiseTensor (e ω) (he ω)).val).trace) =
          (5/6:ℝ) * sigmaSq * (u ⬝ᵥ v)) := by
  exact ⟨ico_noise_tensor_mean_zero p e he hmean,
    fun E hE u v =>
      ico_noise_covariance_orthonormal_coordinates p e he sigmaSq hcov E hE u v⟩

end Continuance.OrbitalQuadrupole
