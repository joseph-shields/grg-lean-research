import Continuance.OrbitalQuadrupole.IcosahedralSmallRetained
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# PUB06 Corollary 5.2: retained-data normal equations

The information operator is the adjoint of the actual tangent readout
followed by that readout. This file records the physical pairing needed for
the least-squares inverse and its noise bound.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

/-- The retained information operator has the quadratic form of the actual
tangent readings. -/
theorem ico_retained_information_pair (S : Finset (Fin 6))
    (Q R : stfSubspace) :
    (R.val * (icoRetainedInformationOperator S Q).val).trace =
      ∑ i ∈ S,
        (planeReadout R.val (icoAxis i)) ⬝ᵥ
          (planeReadout Q.val (icoAxis i)) := by
  simp only [icoRetainedInformationOperator, LinearMap.sum_apply,
    Submodule.coe_sum, Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact plane_sym_outer_adjoint_tangent R _ _
    (ico_readout_tangent Q i)

/-- In particular the information quadratic form is the retained energy. -/
theorem ico_retained_information_self (S : Finset (Fin 6))
    (Q : stfSubspace) :
    (Q.val * (icoRetainedInformationOperator S Q).val).trace =
      icoRetainedEnergy S Q := by
  exact ico_retained_information_pair S Q Q

/-- Squared Euclidean size of the errors on the retained plane records. -/
def icoRetainedNoiseSq (S : Finset (Fin 6)) (e : Fin 6 → Vector3) : ℝ :=
  ∑ i ∈ S, e i ⬝ᵥ e i

/-- Cauchy-Schwarz for the actual retained vector readings and errors. -/
theorem ico_retained_readout_noise_cauchy
    (S : Finset (Fin 6)) (Q : stfSubspace) (e : Fin 6 → Vector3) :
    (∑ i ∈ S, planeReadout Q.val (icoAxis i) ⬝ᵥ e i)^2 ≤
      icoRetainedEnergy S Q * icoRetainedNoiseSq S e := by
  let f : Fin 6 × Fin 3 → ℝ := fun p =>
    planeReadout Q.val (icoAxis p.1) p.2
  let g : Fin 6 × Fin 3 → ℝ := fun p => e p.1 p.2
  have h := Finset.sum_mul_sq_le_sq_mul_sq
    (S.product (Finset.univ : Finset (Fin 3))) f g
  simpa [f, g, Finset.sum_product, dotProduct,
    icoRetainedEnergy, icoRetainedNoiseSq, pow_two] using h

/-- The exact squared error inequality from a retained information lower
bound and the normal equation. The normal equation is the defining
first-order condition of the recomputed least-squares solution. -/
theorem ico_retained_normal_error_sq_bound
    (S : Finset (Fin 6)) (lambda : ℝ)
    (hlower : ∀ R : stfSubspace,
      lambda * (R.val * R.val).trace ≤ icoRetainedEnergy S R)
    (D : stfSubspace) (e : Fin 6 → Vector3)
    (hnormal : icoRetainedEnergy S D =
      ∑ i ∈ S, planeReadout D.val (icoAxis i) ⬝ᵥ e i) :
    lambda * (D.val * D.val).trace ≤ icoRetainedNoiseSq S e := by
  have hE : 0 ≤ icoRetainedEnergy S D :=
    ico_retained_energy_nonneg S D
  have hcs := ico_retained_readout_noise_cauchy S D e
  rw [← hnormal] at hcs
  have hEN : icoRetainedEnergy S D ≤ icoRetainedNoiseSq S e := by
    by_cases hz : icoRetainedEnergy S D = 0
    · have hnoise : 0 ≤ icoRetainedNoiseSq S e := by
        unfold icoRetainedNoiseSq
        exact Finset.sum_nonneg fun i _ => by
          simpa using dotProduct_star_self_nonneg (e i)
      simpa [hz] using hnoise
    · have hp : 0 < icoRetainedEnergy S D := lt_of_le_of_ne hE (Ne.symm hz)
      exact le_of_mul_le_mul_left (by nlinarith [hcs]) hp
  exact (hlower D).trans hEN

private theorem retained_frobenius_nonneg (Q : stfSubspace) :
    0 ≤ (Q.val * Q.val).trace := by
  rw [← Q.property.1, ← Matrix.vec_dotProduct_vec]
  simpa [Q.property.1] using
    dotProduct_star_self_nonneg (Matrix.vec Q.val)

/-- A strictly positive retained sensitivity makes the physical information
operator invertible, hence the normal equation has a unique solution. -/
theorem ico_retained_information_injective
    (S : Finset (Fin 6)) (lambda : ℝ) (hpos : 0 < lambda)
    (hlower : ∀ R : stfSubspace,
      lambda * (R.val * R.val).trace ≤ icoRetainedEnergy S R) :
    Function.Injective (icoRetainedInformationOperator S) := by
  intro Q R hQR
  have hzero : icoRetainedInformationOperator S (Q-R) = 0 := by
    rw [map_sub, hQR, sub_self]
  have henergy : icoRetainedEnergy S (Q-R) = 0 := by
    rw [← ico_retained_information_self, hzero]
    simp
  have hnorm : ((Q-R).val * (Q-R).val).trace = 0 := by
    have hle := hlower (Q-R)
    rw [henergy] at hle
    have hge := retained_frobenius_nonneg (Q-R)
    nlinarith
  exact sub_eq_zero.mp (stf_frobenius_self_eq_zero (Q-R) hnorm)

/-- The recomputed inverse of the retained normal-equation operator. -/
noncomputable def icoRetainedNormalEquiv
    (S : Finset (Fin 6)) (lambda : ℝ) (hpos : 0 < lambda)
    (hlower : ∀ R : stfSubspace,
      lambda * (R.val * R.val).trace ≤ icoRetainedEnergy S R) :
    stfSubspace ≃ₗ[ℝ] stfSubspace :=
  LinearEquiv.ofInjectiveEndo (icoRetainedInformationOperator S)
    (ico_retained_information_injective S lambda hpos hlower)

/-- The adjoint of retained tangent data. Only entries on the retained set
enter the sum. -/
noncomputable def icoRetainedDataAdjoint
    (S : Finset (Fin 6)) (e : Fin 6 → Vector3)
    (he : ∀ i ∈ S, icoAxis i ⬝ᵥ e i = 0) : stfSubspace :=
  ∑ i : S,
    (⟨planeSymOuter (e i.val) (icoAxis i.val),
      plane_sym_outer_is_stf _ _ (he i.val i.property)⟩ : stfSubspace)

/-- The retained-data adjoint is paired with the physical tangent readout. -/
theorem ico_retained_data_adjoint_pair
    (S : Finset (Fin 6)) (e : Fin 6 → Vector3)
    (he : ∀ i ∈ S, icoAxis i ⬝ᵥ e i = 0)
    (R : stfSubspace) :
    (R.val * (icoRetainedDataAdjoint S e he).val).trace =
      ∑ i ∈ S, planeReadout R.val (icoAxis i) ⬝ᵥ e i := by
  simp only [icoRetainedDataAdjoint, Submodule.coe_sum,
    Matrix.mul_sum, Matrix.trace_sum]
  rw [← Finset.sum_attach S]
  apply Finset.sum_congr rfl
  intro i hi
  exact plane_sym_outer_adjoint_tangent R _ _ (he i.val i.property)

/-- Tangent data add before or after the retained adjoint. -/
theorem ico_retained_data_adjoint_add
    (S : Finset (Fin 6)) (x y : Fin 6 → Vector3)
    (hx : ∀ i ∈ S, icoAxis i ⬝ᵥ x i = 0)
    (hy : ∀ i ∈ S, icoAxis i ⬝ᵥ y i = 0) :
    icoRetainedDataAdjoint S (fun i => x i + y i)
      (fun i hi => by rw [dotProduct_add, hx i hi, hy i hi]; ring) =
    icoRetainedDataAdjoint S x hx + icoRetainedDataAdjoint S y hy := by
  apply Subtype.ext
  simp only [icoRetainedDataAdjoint, Submodule.coe_sum,
    Submodule.coe_add]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact plane_sym_outer_add _ _ _

/-- Applying the retained adjoint to exact physical readings yields the
retained information operator. -/
theorem ico_retained_data_adjoint_readout
    (S : Finset (Fin 6)) (Q : stfSubspace) :
    icoRetainedDataAdjoint S
      (fun i => planeReadout Q.val (icoAxis i))
      (fun i _ => ico_readout_tangent Q i) =
    icoRetainedInformationOperator S Q := by
  apply Subtype.ext
  simp only [icoRetainedDataAdjoint, icoRetainedInformationOperator,
    LinearMap.sum_apply, Submodule.coe_sum]
  rw [← Finset.sum_attach S]
  rw [Finset.attach_eq_univ]
  rfl

/-- The correction returned by the inverse recomputed for the retained set. -/
noncomputable def icoRetainedNoiseCorrection
    (S : Finset (Fin 6)) (lambda : ℝ) (hpos : 0 < lambda)
    (hlower : ∀ R : stfSubspace,
      lambda * (R.val * R.val).trace ≤ icoRetainedEnergy S R)
    (e : Fin 6 → Vector3)
    (he : ∀ i ∈ S, icoAxis i ⬝ᵥ e i = 0) : stfSubspace :=
  (icoRetainedNormalEquiv S lambda hpos hlower).symm
    (icoRetainedDataAdjoint S e he)

/-- The correction solves the retained normal equation exactly. -/
theorem ico_retained_noise_correction_normal
    (S : Finset (Fin 6)) (lambda : ℝ) (hpos : 0 < lambda)
    (hlower : ∀ R : stfSubspace,
      lambda * (R.val * R.val).trace ≤ icoRetainedEnergy S R)
    (e : Fin 6 → Vector3)
    (he : ∀ i ∈ S, icoAxis i ⬝ᵥ e i = 0) :
    icoRetainedInformationOperator S
      (icoRetainedNoiseCorrection S lambda hpos hlower e he) =
        icoRetainedDataAdjoint S e he := by
  exact (icoRetainedNormalEquiv S lambda hpos hlower).apply_symm_apply _

/-- The recomputed normal-equation inverse has the source's squared noise
stability estimate for every retained family with a proved lower eigenvalue. -/
theorem ico_retained_noise_correction_sq_bound
    (S : Finset (Fin 6)) (lambda : ℝ) (hpos : 0 < lambda)
    (hlower : ∀ R : stfSubspace,
      lambda * (R.val * R.val).trace ≤ icoRetainedEnergy S R)
    (e : Fin 6 → Vector3)
    (he : ∀ i ∈ S, icoAxis i ⬝ᵥ e i = 0) :
    lambda *
      ((icoRetainedNoiseCorrection S lambda hpos hlower e he).val *
       (icoRetainedNoiseCorrection S lambda hpos hlower e he).val).trace ≤
      icoRetainedNoiseSq S e := by
  let D := icoRetainedNoiseCorrection S lambda hpos hlower e he
  have hnormal : icoRetainedEnergy S D =
      ∑ i ∈ S, planeReadout D.val (icoAxis i) ⬝ᵥ e i := by
    rw [← ico_retained_information_self,
      ico_retained_noise_correction_normal S lambda hpos hlower e he,
      ico_retained_data_adjoint_pair]
  exact ico_retained_normal_error_sq_bound S lambda hlower D e hnormal

/-- Square-root form of the retained-data inverse error bound. The two
square roots are respectively the Frobenius and retained Euclidean norms. -/
theorem ico_retained_noise_correction_bound
    (S : Finset (Fin 6)) (lambda : ℝ) (hpos : 0 < lambda)
    (hlower : ∀ R : stfSubspace,
      lambda * (R.val * R.val).trace ≤ icoRetainedEnergy S R)
    (e : Fin 6 → Vector3)
    (he : ∀ i ∈ S, icoAxis i ⬝ᵥ e i = 0) :
    Real.sqrt
      ((icoRetainedNoiseCorrection S lambda hpos hlower e he).val *
       (icoRetainedNoiseCorrection S lambda hpos hlower e he).val).trace ≤
      Real.sqrt (icoRetainedNoiseSq S e) / Real.sqrt lambda := by
  have hs := Real.sqrt_le_sqrt
    (ico_retained_noise_correction_sq_bound S lambda hpos hlower e he)
  rw [Real.sqrt_mul hpos.le] at hs
  exact (le_div_iff₀ (Real.sqrt_pos.2 hpos)).2 (by
    simpa [mul_comm] using hs)

/-- The source's worst-subset coefficient for each recoverable retained
cardinality. -/
noncomputable def icoWorstRetainedMinimum (k : ℕ) : ℝ :=
  if k = 3 then icoThreePlaneMinimum else
  if k = 4 then 2/5 else
  if k = 5 then 7/10 else
  if k = 6 then 6/5 else 0

/-- The four proved exact Rayleigh rows assembled for every retained set. -/
theorem ico_recoverable_retained_lower_bound
    (S : Finset (Fin 6)) (hcard : 3 ≤ S.card)
    (Q : stfSubspace) :
    icoWorstRetainedMinimum S.card * (Q.val * Q.val).trace ≤
      icoRetainedEnergy S Q := by
  have hupper : S.card ≤ 6 := by
    simpa using Finset.card_le_card (Finset.subset_univ S)
  interval_cases h : S.card
  · simpa [icoWorstRetainedMinimum, h] using
      (ico_all_three_retained_min_sensitivity.1 S h Q)
  · have hc : (Finset.univ \ S).card = 2 := by
      simp [Finset.card_sdiff, h]
    obtain ⟨i, j, hij, hcomp⟩ := Finset.card_eq_two.mp hc
    have hS : S = Finset.univ \ ({i,j} : Finset (Fin 6)) := by
      ext x
      simp [← hcomp]
    rw [hS]
    simpa [icoWorstRetainedMinimum, h] using
      (ico_all_four_retained_min_sensitivity i j hij).1 Q
  · have hc : (Finset.univ \ S).card = 1 := by
      simp [Finset.card_sdiff, h]
    obtain ⟨i, hcomp⟩ := Finset.card_eq_one.mp hc
    have hS : S = Finset.univ.erase i := by
      ext x
      have hmem := congrArg (fun T : Finset (Fin 6) => x ∈ T) hcomp
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hmem
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      tauto
    rw [hS]
    simpa [icoWorstRetainedMinimum, h] using
      (ico_five_retained_min_sensitivity i).1 Q
  · have hS : S = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ S)
      simp [h]
    rw [hS]
    have ht := ico_plane_reading_tight_frame Q
    simp [icoWorstRetainedMinimum, icoRetainedEnergy] at ht ⊢
    exact ht.ge

theorem ico_recoverable_retained_minimum_pos
    (S : Finset (Fin 6)) (hcard : 3 ≤ S.card) :
    0 < icoWorstRetainedMinimum S.card := by
  have hupper : S.card ≤ 6 := by
    simpa using Finset.card_le_card (Finset.subset_univ S)
  interval_cases h : S.card
  · have hs : Real.sqrt 5 < 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
        Real.sqrt_nonneg (5 : ℝ)]
    simp [icoWorstRetainedMinimum, icoThreePlaneMinimum]
    linarith
  · norm_num [icoWorstRetainedMinimum, h]
  · norm_num [icoWorstRetainedMinimum, h]
  · norm_num [icoWorstRetainedMinimum, h]

/-- Noise correction for any recoverable source subset, using the exact
worst-cardinality coefficient in the recomputed normal inverse. -/
noncomputable def icoRecoverableNoiseCorrection
    (S : Finset (Fin 6)) (hcard : 3 ≤ S.card)
    (e : Fin 6 → Vector3)
    (he : ∀ i ∈ S, icoAxis i ⬝ᵥ e i = 0) : stfSubspace :=
  icoRetainedNoiseCorrection S (icoWorstRetainedMinimum S.card)
    (ico_recoverable_retained_minimum_pos S hcard)
    (ico_recoverable_retained_lower_bound S hcard) e he

/-- A retained-data estimator whose inputs are only the selected noisy
tangent readings. Its inverse is recomputed from the selected axes. -/
noncomputable def icoRetainedLeastSquaresEstimator
    (S : Finset (Fin 6)) (hcard : 3 ≤ S.card)
    (y : Fin 6 → Vector3)
    (hy : ∀ i ∈ S, icoAxis i ⬝ᵥ y i = 0) : stfSubspace :=
  (icoRetainedNormalEquiv S (icoWorstRetainedMinimum S.card)
    (ico_recoverable_retained_minimum_pos S hcard)
    (ico_recoverable_retained_lower_bound S hcard)).symm
      (icoRetainedDataAdjoint S y hy)

/-- Physical reading plus a tangent error remains tangent at every
retained axis. -/
theorem ico_noisy_retained_data_tangent
    (S : Finset (Fin 6)) (Q : stfSubspace)
    (e : Fin 6 → Vector3)
    (he : ∀ i ∈ S, icoAxis i ⬝ᵥ e i = 0) :
    ∀ i ∈ S,
      icoAxis i ⬝ᵥ (planeReadout Q.val (icoAxis i) + e i) = 0 := by
  intro i hi
  rw [dotProduct_add, ico_readout_tangent Q i, he i hi]
  ring

/-- The data-only retained inverse equals the true tensor plus the
normal-equation noise correction. This makes the prior residual and error
theorems statements about the actual estimator. -/
theorem ico_retained_estimator_noisy_eq
    (S : Finset (Fin 6)) (hcard : 3 ≤ S.card)
    (Q : stfSubspace) (e : Fin 6 → Vector3)
    (he : ∀ i ∈ S, icoAxis i ⬝ᵥ e i = 0) :
    icoRetainedLeastSquaresEstimator S hcard
      (fun i => planeReadout Q.val (icoAxis i) + e i)
      (ico_noisy_retained_data_tangent S Q e he) =
        Q + icoRecoverableNoiseCorrection S hcard e he := by
  let J := icoRetainedNormalEquiv S (icoWorstRetainedMinimum S.card)
    (ico_recoverable_retained_minimum_pos S hcard)
    (ico_recoverable_retained_lower_bound S hcard)
  change J.symm (icoRetainedDataAdjoint S
      (fun i => planeReadout Q.val (icoAxis i) + e i)
      (ico_noisy_retained_data_tangent S Q e he)) =
    Q + J.symm (icoRetainedDataAdjoint S e he)
  rw [ico_retained_data_adjoint_add S
    (fun i => planeReadout Q.val (icoAxis i)) e
    (fun i _ => ico_readout_tangent Q i) he,
    ico_retained_data_adjoint_readout]
  rw [map_add]
  have hJQ : J.symm (icoRetainedInformationOperator S Q) = Q := by
    change J.symm (J Q) = Q
    exact J.symm_apply_apply Q
  rw [hJQ]

/-- Uniform recomputed-inverse stability over all three- through six-axis
retained subsets, expressed as Frobenius and data Euclidean norms. -/
theorem ico_recoverable_noise_correction_bound
    (S : Finset (Fin 6)) (hcard : 3 ≤ S.card)
    (e : Fin 6 → Vector3)
    (he : ∀ i ∈ S, icoAxis i ⬝ᵥ e i = 0) :
    Real.sqrt
      ((icoRecoverableNoiseCorrection S hcard e he).val *
       (icoRecoverableNoiseCorrection S hcard e he).val).trace ≤
      Real.sqrt (icoRetainedNoiseSq S e) /
        Real.sqrt (icoWorstRetainedMinimum S.card) := by
  exact ico_retained_noise_correction_bound S _
    (ico_recoverable_retained_minimum_pos S hcard)
    (ico_recoverable_retained_lower_bound S hcard) e he

/-- Squared residual of the actual retained plane readings against data. -/
noncomputable def icoRetainedResidualSq (S : Finset (Fin 6))
    (P : stfSubspace) (y : Fin 6 → Vector3) : ℝ :=
  ∑ i ∈ S,
    (planeReadout P.val (icoAxis i) - y i) ⬝ᵥ
      (planeReadout P.val (icoAxis i) - y i)

/-- A normal-equation correction leaves a residual orthogonal to every
physical STF readout direction. -/
theorem ico_retained_noise_correction_orthogonal
    (S : Finset (Fin 6)) (lambda : ℝ) (hpos : 0 < lambda)
    (hlower : ∀ R : stfSubspace,
      lambda * (R.val * R.val).trace ≤ icoRetainedEnergy S R)
    (e : Fin 6 → Vector3)
    (he : ∀ i ∈ S, icoAxis i ⬝ᵥ e i = 0)
    (R : stfSubspace) :
    (∑ i ∈ S,
      planeReadout R.val (icoAxis i) ⬝ᵥ
        (planeReadout
          (icoRetainedNoiseCorrection S lambda hpos hlower e he).val
          (icoAxis i) - e i)) = 0 := by
  have h := congrArg (fun T : stfSubspace => (R.val * T.val).trace)
    (ico_retained_noise_correction_normal S lambda hpos hlower e he)
  rw [ico_retained_information_pair,
    ico_retained_data_adjoint_pair] at h
  simp_rw [dotProduct_sub, Finset.sum_sub_distrib]
  linarith

private theorem retained_residual_pythagorean
    (S : Finset (Fin 6)) (a c : Fin 6 → Vector3)
    (horth : (∑ i ∈ S, c i ⬝ᵥ a i) = 0) :
    (∑ i ∈ S, a i ⬝ᵥ a i) ≤
      ∑ i ∈ S, (a i + c i) ⬝ᵥ (a i + c i) := by
  have hterm (i : Fin 6) :
      (a i + c i) ⬝ᵥ (a i + c i) =
        a i ⬝ᵥ a i + 2 * (c i ⬝ᵥ a i) + c i ⬝ᵥ c i := by
    simp [dotProduct_add, dotProduct_comm]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, horth]
  have hp : 0 ≤ ∑ i ∈ S, c i ⬝ᵥ c i := by
    exact Finset.sum_nonneg fun i _ => by
      simpa using dotProduct_star_self_nonneg (c i)
  linarith

/-- The normal-equation inverse is the genuine least-squares estimate for
the noisy retained tangent data: no other STF tensor has smaller squared
residual. -/
theorem ico_recoverable_estimate_is_least_squares
    (S : Finset (Fin 6)) (hcard : 3 ≤ S.card)
    (Q R : stfSubspace) (e : Fin 6 → Vector3)
    (he : ∀ i ∈ S, icoAxis i ⬝ᵥ e i = 0) :
    icoRetainedResidualSq S
      (Q + icoRecoverableNoiseCorrection S hcard e he)
      (fun i => planeReadout Q.val (icoAxis i) + e i) ≤
    icoRetainedResidualSq S R
      (fun i => planeReadout Q.val (icoAxis i) + e i) := by
  let D := icoRecoverableNoiseCorrection S hcard e he
  let H := R - (Q + D)
  have hR : R = Q + D + H := by
    dsimp [H]
    abel
  have hleft (i : Fin 6) :
      planeReadout (Q + D).val (icoAxis i) -
        (planeReadout Q.val (icoAxis i) + e i) =
      planeReadout D.val (icoAxis i) - e i := by
    rw [show (Q + D).val = Q.val + D.val from rfl,
      plane_readout_add]
    abel
  have hright (i : Fin 6) :
      planeReadout R.val (icoAxis i) -
        (planeReadout Q.val (icoAxis i) + e i) =
      (planeReadout D.val (icoAxis i) - e i) +
        planeReadout H.val (icoAxis i) := by
    rw [hR, show (Q + D + H).val = Q.val + D.val + H.val from rfl,
      plane_readout_add, plane_readout_add]
    abel
  have horth := ico_retained_noise_correction_orthogonal S
    (icoWorstRetainedMinimum S.card)
    (ico_recoverable_retained_minimum_pos S hcard)
    (ico_recoverable_retained_lower_bound S hcard)
    e he H
  change (∑ i ∈ S,
    planeReadout H.val (icoAxis i) ⬝ᵥ
      (planeReadout D.val (icoAxis i) - e i)) = 0 at horth
  unfold icoRetainedResidualSq
  dsimp only [D] at hleft hright horth
  dsimp only
  simp_rw [hleft, hright]
  exact retained_residual_pythagorean S
    (fun i => planeReadout D.val (icoAxis i) - e i)
    (fun i => planeReadout H.val (icoAxis i)) horth

/-- The manuscript's retained-data least-squares error inequality, with
the source table's exact worst-cardinality coefficient. -/
theorem ico_recoverable_least_squares_error_bound
    (S : Finset (Fin 6)) (hcard : 3 ≤ S.card)
    (Q : stfSubspace) (e : Fin 6 → Vector3)
    (he : ∀ i ∈ S, icoAxis i ⬝ᵥ e i = 0) :
    let Qhat := Q + icoRecoverableNoiseCorrection S hcard e he
    Real.sqrt (((Qhat-Q).val * (Qhat-Q).val).trace) ≤
      Real.sqrt (icoRetainedNoiseSq S e) /
        Real.sqrt (icoWorstRetainedMinimum S.card) := by
  simpa using ico_recoverable_noise_correction_bound S hcard e he

/-- The estimator computed from noisy retained data minimizes the actual
least-squares objective over every STF competitor. -/
theorem ico_retained_estimator_least_squares
    (S : Finset (Fin 6)) (hcard : 3 ≤ S.card)
    (Q R : stfSubspace) (e : Fin 6 → Vector3)
    (he : ∀ i ∈ S, icoAxis i ⬝ᵥ e i = 0) :
    icoRetainedResidualSq S
      (icoRetainedLeastSquaresEstimator S hcard
        (fun i => planeReadout Q.val (icoAxis i) + e i)
        (ico_noisy_retained_data_tangent S Q e he))
      (fun i => planeReadout Q.val (icoAxis i) + e i) ≤
    icoRetainedResidualSq S R
      (fun i => planeReadout Q.val (icoAxis i) + e i) := by
  rw [ico_retained_estimator_noisy_eq]
  exact ico_recoverable_estimate_is_least_squares S hcard Q R e he

/-- The manuscript's error bound for the estimator computed solely from
the retained noisy data, with the exact worst-subset source coefficient. -/
theorem ico_retained_estimator_error_bound
    (S : Finset (Fin 6)) (hcard : 3 ≤ S.card)
    (Q : stfSubspace) (e : Fin 6 → Vector3)
    (he : ∀ i ∈ S, icoAxis i ⬝ᵥ e i = 0) :
    let y := fun i => planeReadout Q.val (icoAxis i) + e i
    let Qhat := icoRetainedLeastSquaresEstimator S hcard y
      (ico_noisy_retained_data_tangent S Q e he)
    Real.sqrt (((Qhat-Q).val * (Qhat-Q).val).trace) ≤
      Real.sqrt (icoRetainedNoiseSq S e) /
        Real.sqrt (icoWorstRetainedMinimum S.card) := by
  dsimp only
  rw [ico_retained_estimator_noisy_eq]
  exact ico_recoverable_least_squares_error_bound S hcard Q e he

end Continuance.OrbitalQuadrupole
