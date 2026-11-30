import Continuance.OrbitalQuadrupole.IcosahedralThreePlaneAll

/-!
# PUB06 Corollary 5.2: one or two retained axes

At most two actual tangent readings leave a nonzero STF tensor invisible.
Thus zero is attained as the least retained information Rayleigh value.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

/-- The physical information operator of one actual tangent reading. -/
noncomputable def icoSingleInformation (i : Fin 6) :
    stfSubspace →ₗ[ℝ] stfSubspace where
  toFun Q := ⟨planeSymOuter (planeReadout Q.val (icoAxis i)) (icoAxis i),
    plane_sym_outer_is_stf _ _ (ico_readout_tangent Q i)⟩
  map_add' := by
    intro Q R
    apply Subtype.ext
    simp only [Submodule.coe_add]
    rw [plane_readout_add, plane_sym_outer_add]
  map_smul' := by
    intro c Q
    apply Subtype.ext
    simp only [Submodule.coe_smul]
    rw [plane_readout_smul]
    ext a b
    simp [planeSymOuter, Matrix.vecMulVec]
    ring

/-- The retained-data information operator, recomputed on the selected axes. -/
noncomputable def icoRetainedInformationOperator (S : Finset (Fin 6)) :
    stfSubspace →ₗ[ℝ] stfSubspace :=
  ∑ i ∈ S, icoSingleInformation i

/-- Every retained collection has nonnegative physical reading energy. -/
theorem ico_retained_energy_nonneg (S : Finset (Fin 6))
    (Q : stfSubspace) : 0 ≤ icoRetainedEnergy S Q := by
  unfold icoRetainedEnergy
  exact Finset.sum_nonneg fun i _ => by
    simpa using dotProduct_star_self_nonneg
      (planeReadout Q.val (icoAxis i))

/-- One or two retained source axes attain zero information on a nonzero
physical STF tensor. The positive Frobenius square makes this a genuine
Rayleigh witness. -/
theorem ico_small_retained_zero_information
    (S : Finset (Fin 6)) (hcard : S.card ≤ 2) :
    (∀ Q : stfSubspace, 0 ≤ icoRetainedEnergy S Q) ∧
    ∃ Q : stfSubspace, 0 < (Q.val * Q.val).trace ∧
      icoRetainedEnergy S Q = 0 := by
  constructor
  · exact ico_retained_energy_nonneg S
  · have hle : Module.finrank ℝ
        (Submodule.span ℝ
          (Set.range (fun j : S => icoAxis j.val))) ≤ 2 := by
      have h := finrank_range_le_card (R := ℝ)
        (fun j : S => icoAxis j.val)
      simpa [Set.finrank] using h.trans (by simpa using hcard)
    have hproper : Submodule.span ℝ
        (Set.range (fun j : S => icoAxis j.val)) ≠ ⊤ := by
      intro htop
      rw [htop] at hle
      norm_num [Vector3] at hle
    obtain ⟨A, hA, hA0, hzero⟩ :=
      plane_kernel_proper_span_noninjective
        (fun j : S => icoAxis j.val)
        (fun j => ico_axis_unit j.val) hproper
    let Q : stfSubspace := ⟨A, hA⟩
    have hQ0 : Q ≠ 0 := by
      intro h
      exact hA0 (congrArg Subtype.val h)
    have hnorm : 0 < (Q.val * Q.val).trace := by
      have hnonneg : 0 ≤ (Q.val * Q.val).trace := by
        rw [← Q.property.1, ← Matrix.vec_dotProduct_vec]
        simpa [Q.property.1] using
          dotProduct_star_self_nonneg (Matrix.vec Q.val)
      exact lt_of_le_of_ne hnonneg (by
        intro hz
        exact hQ0 (stf_frobenius_self_eq_zero Q hz.symm))
    refine ⟨Q, hnorm, ?_⟩
    unfold icoRetainedEnergy
    apply Finset.sum_eq_zero
    intro i hi
    rw [hzero ⟨i, hi⟩]
    simp

/-- Zero is an actual eigenvalue of the retained information operator for
every selection of at most two printed axes. -/
theorem ico_small_retained_zero_eigenvalue
    (S : Finset (Fin 6)) (hcard : S.card ≤ 2) :
    ∃ Q : stfSubspace, Q ≠ 0 ∧
      icoRetainedInformationOperator S Q = (0 : ℝ) • Q := by
  obtain ⟨Q, hQpos, henergy⟩ :=
    (ico_small_retained_zero_information S hcard).2
  have hQ0 : Q ≠ 0 := by
    intro h
    subst Q
    norm_num at hQpos
  have hzero : ∀ i ∈ S, planeReadout Q.val (icoAxis i) = 0 := by
    intro i hi
    have hsum := henergy
    unfold icoRetainedEnergy at hsum
    have hsingle :
        planeReadout Q.val (icoAxis i) ⬝ᵥ
          planeReadout Q.val (icoAxis i) = 0 := by
      apply (Finset.sum_eq_zero_iff_of_nonneg ?_).mp hsum i hi
      intro j hj
      simpa using dotProduct_star_self_nonneg
        (planeReadout Q.val (icoAxis j))
    exact dotProduct_self_eq_zero.mp hsingle
  refine ⟨Q, hQ0, ?_⟩
  simp only [zero_smul]
  simp only [icoRetainedInformationOperator, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  apply Subtype.ext
  change planeSymOuter (planeReadout Q.val (icoAxis i)) (icoAxis i) = 0
  rw [hzero i hi]
  simp [planeSymOuter]

end Continuance.OrbitalQuadrupole
