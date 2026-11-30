import Continuance.OrbitalQuadrupole.TwoFullPhysicalCoordinates

/-!
# PUB06 Proposition 4.2: information operator on physical STF tensors

The coordinate equivalence transports the canonical information matrix to
an endomorphism of the physical STF space. Its quadratic form is the squared
norm of the actual two-vector readout. The bilinear readout pairing and
operator uniqueness are established below.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

/-- The actual Euclidean pairing of two full-vector readouts. -/
def twoFullReadingPair (n m : Vector3) (Q R : stfSubspace) : ℝ :=
  (Q.val *ᵥ n) ⬝ᵥ (R.val *ᵥ n) +
    (Q.val *ᵥ m) ⬝ᵥ (R.val *ᵥ m)

/-- Frobenius pairing on physical STF tensors. -/
def twoFullFrobeniusPair (Q R : stfSubspace) : ℝ :=
  (Q.val * R.val).trace

theorem two_full_frobenius_pair_self (Q : stfSubspace) :
    twoFullFrobeniusPair Q Q = (Q.val * Q.val).trace := rfl

theorem two_full_frobenius_pair_add_left (Q R S : stfSubspace) :
    twoFullFrobeniusPair (Q+R) S =
      twoFullFrobeniusPair Q S + twoFullFrobeniusPair R S := by
  simp [twoFullFrobeniusPair, Matrix.add_mul, Matrix.trace_add]

theorem two_full_frobenius_pair_add_right (Q R S : stfSubspace) :
    twoFullFrobeniusPair Q (R+S) =
      twoFullFrobeniusPair Q R + twoFullFrobeniusPair Q S := by
  simp [twoFullFrobeniusPair, Matrix.mul_add, Matrix.trace_add]

theorem two_full_frobenius_pair_comm (Q R : stfSubspace) :
    twoFullFrobeniusPair Q R = twoFullFrobeniusPair R Q := by
  exact Matrix.trace_mul_comm Q.val R.val

theorem two_full_reading_pair_self (n m : Vector3) (Q : stfSubspace) :
    twoFullReadingPair n m Q Q = twoFullReadingNormSquared n m Q := rfl

theorem two_full_reading_pair_add_left (n m : Vector3)
    (Q R S : stfSubspace) :
    twoFullReadingPair n m (Q+R) S =
      twoFullReadingPair n m Q S + twoFullReadingPair n m R S := by
  simp [twoFullReadingPair, Matrix.add_mulVec, add_dotProduct]
  ring

theorem two_full_reading_pair_add_right (n m : Vector3)
    (Q R S : stfSubspace) :
    twoFullReadingPair n m Q (R+S) =
      twoFullReadingPair n m Q R + twoFullReadingPair n m Q S := by
  simp [twoFullReadingPair, Matrix.add_mulVec, dotProduct_add]
  ring

theorem two_full_reading_pair_comm (n m : Vector3)
    (Q R : stfSubspace) :
    twoFullReadingPair n m Q R = twoFullReadingPair n m R Q := by
  simp [twoFullReadingPair, dotProduct_comm]

theorem two_full_diagonal_information_symmetric (a b : ℝ) :
    (twoFullDiagonalInformationMatrix a b).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [twoFullDiagonalInformationMatrix]

theorem two_full_physical_coordinate_frobenius_norm
    (E : Tensor3) (hE : E.transpose * E = 1)
    (v : Fin 5 → ℝ) :
    twoFullFrobeniusPair
      (twoFullPhysicalCoordinateLinearEquiv E hE v)
      (twoFullPhysicalCoordinateLinearEquiv E hE v) = v ⬝ᵥ v := by
  change ((rotatePrintedTensor E hE
    ⟨stfMatrix (twoFullFrobeniusCoordinates v), stf_matrix_is_stf _⟩).val *
    (rotatePrintedTensor E hE
    ⟨stfMatrix (twoFullFrobeniusCoordinates v), stf_matrix_is_stf _⟩).val).trace = _
  rw [two_full_frobenius_norm_orthogonal_invariant,
    two_full_frobenius_coordinates_norm]
  simp [dotProduct, Fin.sum_univ_succ, pow_two]
  ring

theorem two_full_physical_coordinate_frobenius_pair
    (E : Tensor3) (hE : E.transpose * E = 1)
    (v w : Fin 5 → ℝ) :
    twoFullFrobeniusPair
      (twoFullPhysicalCoordinateLinearEquiv E hE v)
      (twoFullPhysicalCoordinateLinearEquiv E hE w) = v ⬝ᵥ w := by
  let F := twoFullPhysicalCoordinateLinearEquiv E hE
  have hq (x : Fin 5 → ℝ) :
      twoFullFrobeniusPair (F x) (F x) = x ⬝ᵥ x :=
    two_full_physical_coordinate_frobenius_norm E hE x
  have hsum :
      twoFullFrobeniusPair (F (v+w)) (F (v+w)) =
      twoFullFrobeniusPair (F v) (F v) +
        2 * twoFullFrobeniusPair (F v) (F w) +
        twoFullFrobeniusPair (F w) (F w) := by
    rw [map_add]
    rw [two_full_frobenius_pair_add_left,
      two_full_frobenius_pair_add_right,
      two_full_frobenius_pair_add_right]
    rw [two_full_frobenius_pair_comm (F w) (F v)]
    ring
  have hdot : (v+w) ⬝ᵥ (v+w) =
      v ⬝ᵥ v + 2 * (v ⬝ᵥ w) + w ⬝ᵥ w := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm w v]
    ring
  rw [hq] at hsum
  rw [hq, hq, hdot] at hsum
  linarith

/-- An endomorphism of the physical STF space transported through the
Frobenius-normalized coordinates of an orthogonal frame. -/
noncomputable def twoFullPhysicalInformationOperator
    (E : Tensor3) (hE : E.transpose * E = 1) (c : ℝ) :
    stfSubspace →ₗ[ℝ] stfSubspace :=
  (twoFullPhysicalCoordinateLinearEquiv E hE).toLinearMap.comp
    ((twoFullDiagonalInformationMatrix (1+c) (1-c)).toLin'.comp
      (twoFullPhysicalCoordinateLinearEquiv E hE).symm.toLinearMap)

theorem two_full_physical_information_action
    (E : Tensor3) (hE : E.transpose * E = 1) (c : ℝ)
    (v : Fin 5 → ℝ) :
    twoFullPhysicalInformationOperator E hE c
      (twoFullPhysicalCoordinateLinearEquiv E hE v) =
      twoFullPhysicalCoordinateLinearEquiv E hE
        (twoFullDiagonalInformationMatrix (1+c) (1-c) *ᵥ v) := by
  simp [twoFullPhysicalInformationOperator, Matrix.toLin'_apply]

theorem two_full_physical_information_readout_form
    (n m : Vector3) (E : Tensor3) (hE : E.transpose * E = 1)
    (hdiag : E.transpose * twoFullNormalGram n m * E =
      twoFullDiagonalNormalGram (1+|twoFullC n m|)
        (1-|twoFullC n m|))
    (v : Fin 5 → ℝ) :
    v ⬝ᵥ ((twoFullPhysicalCoordinateLinearEquiv E hE).symm
      (twoFullPhysicalInformationOperator E hE |twoFullC n m|
        (twoFullPhysicalCoordinateLinearEquiv E hE v))) =
      twoFullReadingNormSquared n m
        (twoFullPhysicalCoordinateLinearEquiv E hE v) := by
  rw [two_full_physical_information_action]
  simp only [LinearEquiv.symm_apply_apply]
  exact two_full_actual_information_in_frame n m E hE hdiag v

/-- Polarization identifies the full bilinear readout pairing, not merely its
diagonal quadratic values, with the canonical information matrix. -/
theorem two_full_physical_information_readout_pair
    (n m : Vector3) (E : Tensor3) (hE : E.transpose * E = 1)
    (hdiag : E.transpose * twoFullNormalGram n m * E =
      twoFullDiagonalNormalGram (1+|twoFullC n m|)
        (1-|twoFullC n m|))
    (v w : Fin 5 → ℝ) :
    twoFullReadingPair n m
      (twoFullPhysicalCoordinateLinearEquiv E hE v)
      (twoFullPhysicalCoordinateLinearEquiv E hE w) =
      v ⬝ᵥ (twoFullDiagonalInformationMatrix
        (1+|twoFullC n m|) (1-|twoFullC n m|) *ᵥ w) := by
  let F := twoFullPhysicalCoordinateLinearEquiv E hE
  let M := twoFullDiagonalInformationMatrix
    (1+|twoFullC n m|) (1-|twoFullC n m|)
  have hM : M.IsSymm := two_full_diagonal_information_symmetric _ _
  have hq (x : Fin 5 → ℝ) :
      twoFullReadingPair n m (F x) (F x) = x ⬝ᵥ (M *ᵥ x) := by
    exact (two_full_reading_pair_self n m (F x)).trans
      (two_full_actual_information_in_frame n m E hE hdiag x).symm
  have hsum :
      twoFullReadingPair n m (F (v+w)) (F (v+w)) =
      twoFullReadingPair n m (F v) (F v) +
        2 * twoFullReadingPair n m (F v) (F w) +
        twoFullReadingPair n m (F w) (F w) := by
    rw [map_add]
    rw [two_full_reading_pair_add_left,
      two_full_reading_pair_add_right,
      two_full_reading_pair_add_right]
    rw [two_full_reading_pair_comm n m (F w) (F v)]
    ring
  have hmatsum :
      (v+w) ⬝ᵥ (M *ᵥ (v+w)) =
      v ⬝ᵥ (M *ᵥ v) + 2 * (v ⬝ᵥ (M *ᵥ w)) +
        w ⬝ᵥ (M *ᵥ w) := by
    rw [Matrix.mulVec_add, add_dotProduct,
      dotProduct_add, dotProduct_add]
    rw [hM.dotProduct_mulVec_comm (x := w) (y := v)]
    ring
  rw [hq] at hsum
  rw [hq, hq, hmatsum] at hsum
  linarith

/-- This is the information operator of the actual linear readout: its
Frobenius pairing represents the Euclidean pairing of all two-vector data. -/
theorem two_full_physical_information_is_readout_operator
    (n m : Vector3) (E : Tensor3) (hE : E.transpose * E = 1)
    (hdiag : E.transpose * twoFullNormalGram n m * E =
      twoFullDiagonalNormalGram (1+|twoFullC n m|)
        (1-|twoFullC n m|))
    (Q R : stfSubspace) :
    twoFullFrobeniusPair Q
      (twoFullPhysicalInformationOperator E hE |twoFullC n m| R) =
      twoFullReadingPair n m Q R := by
  let F := twoFullPhysicalCoordinateLinearEquiv E hE
  obtain ⟨v,rfl⟩ := F.surjective Q
  obtain ⟨w,rfl⟩ := F.surjective R
  rw [two_full_physical_information_action]
  rw [two_full_physical_coordinate_frobenius_pair]
  exact (two_full_physical_information_readout_pair n m E hE hdiag v w).symm

theorem two_full_physical_information_unique
    (n m : Vector3) (E : Tensor3) (hE : E.transpose * E = 1)
    (hdiag : E.transpose * twoFullNormalGram n m * E =
      twoFullDiagonalNormalGram (1+|twoFullC n m|)
        (1-|twoFullC n m|))
    (A : stfSubspace →ₗ[ℝ] stfSubspace)
    (hA : ∀ Q R, twoFullFrobeniusPair Q (A R) =
      twoFullReadingPair n m Q R) :
    A = twoFullPhysicalInformationOperator E hE |twoFullC n m| := by
  apply LinearMap.ext
  intro R
  let F := twoFullPhysicalCoordinateLinearEquiv E hE
  obtain ⟨v,hv⟩ := F.surjective
    (A R - twoFullPhysicalInformationOperator E hE |twoFullC n m| R)
  have hzero := hA (F v) R
  rw [← two_full_physical_information_is_readout_operator n m E hE hdiag] at hzero
  have hpair : twoFullFrobeniusPair (F v)
      (A R - twoFullPhysicalInformationOperator E hE |twoFullC n m| R) = 0 := by
    simp only [twoFullFrobeniusPair, Submodule.coe_sub,
      Matrix.mul_sub, Matrix.trace_sub]
    exact sub_eq_zero.mpr hzero
  rw [← hv, two_full_physical_coordinate_frobenius_norm] at hpair
  have hv0 : v = 0 := by
    exact dotProduct_self_eq_zero.mp hpair
  apply sub_eq_zero.mp
  rw [← hv, hv0]
  simp

theorem two_full_physical_information_frame_independent
    (n m : Vector3)
    (E H : Tensor3) (hE : E.transpose * E = 1)
    (hH : H.transpose * H = 1)
    (hdiagE : E.transpose * twoFullNormalGram n m * E =
      twoFullDiagonalNormalGram (1+|twoFullC n m|)
        (1-|twoFullC n m|))
    (hdiagH : H.transpose * twoFullNormalGram n m * H =
      twoFullDiagonalNormalGram (1+|twoFullC n m|)
        (1-|twoFullC n m|)) :
    twoFullPhysicalInformationOperator E hE |twoFullC n m| =
      twoFullPhysicalInformationOperator H hH |twoFullC n m| := by
  exact two_full_physical_information_unique n m H hH hdiagH _
    (two_full_physical_information_is_readout_operator n m E hE hdiagE)

theorem two_full_physical_information_eigenvector
    (E : Tensor3) (hE : E.transpose * E = 1)
    (c lambda : ℝ) (v : Fin 5 → ℝ)
    (hv : twoFullDiagonalInformationMatrix (1+c) (1-c) *ᵥ v =
      lambda • v) :
    twoFullPhysicalInformationOperator E hE c
      (twoFullPhysicalCoordinateLinearEquiv E hE v) =
      lambda • twoFullPhysicalCoordinateLinearEquiv E hE v := by
  rw [two_full_physical_information_action, hv, map_smul]

theorem two_full_physical_information_five_eigenpairs
    (E : Tensor3) (hE : E.transpose * E = 1) (c : ℝ) :
    let F := twoFullPhysicalCoordinateLinearEquiv E hE
    let I := twoFullPhysicalInformationOperator E hE c
    I (F (twoFullUpperEigenvector c)) =
        twoFullUpperEigenvalue c • F (twoFullUpperEigenvector c) ∧
    I (F (twoFullLowerEigenvector c)) =
        twoFullLowerEigenvalue c • F (twoFullLowerEigenvector c) ∧
    I (F ![(0:ℝ),0,1,0,0]) = (1:ℝ) • F ![(0:ℝ),0,1,0,0] ∧
    I (F ![(0:ℝ),0,0,1,0]) = ((1+c)/2) • F ![(0:ℝ),0,0,1,0] ∧
    I (F ![(0:ℝ),0,0,0,1]) = ((1-c)/2) • F ![(0:ℝ),0,0,0,1] := by
  dsimp
  refine ⟨two_full_physical_information_eigenvector E hE c _ _
      (two_full_upper_eigenvector_equation c),
    two_full_physical_information_eigenvector E hE c _ _
      (two_full_lower_eigenvector_equation c), ?_, ?_, ?_⟩
  · apply two_full_physical_information_eigenvector E hE c 1
    convert (two_full_diagonal_information_offdiag_eigenvectors (1+c) (1-c)).1
      using 1 <;> ring
  · apply two_full_physical_information_eigenvector E hE c ((1+c)/2)
    exact (two_full_diagonal_information_offdiag_eigenvectors (1+c) (1-c)).2.1
  · apply two_full_physical_information_eigenvector E hE c ((1-c)/2)
    exact (two_full_diagonal_information_offdiag_eigenvectors (1+c) (1-c)).2.2

theorem two_full_physical_eigenvectors_span
    (E : Tensor3) (hE : E.transpose * E = 1) (c : ℝ)
    (Q : stfSubspace) :
    let F := twoFullPhysicalCoordinateLinearEquiv E hE
    ∃ alpha beta : ℝ,
      Q = alpha • F (twoFullUpperEigenvector c) +
        beta • F (twoFullLowerEigenvector c) +
        ((F.symm Q) 2) • F ![(0:ℝ),0,1,0,0] +
        ((F.symm Q) 3) • F ![(0:ℝ),0,0,1,0] +
        ((F.symm Q) 4) • F ![(0:ℝ),0,0,0,1] := by
  let F := twoFullPhysicalCoordinateLinearEquiv E hE
  obtain ⟨alpha,beta,h⟩ :=
    two_full_canonical_eigenvectors_span c (F.symm Q)
  refine ⟨alpha,beta,?_⟩
  have hh := congrArg F h
  simpa only [LinearEquiv.apply_symm_apply, map_add, map_smul] using hh

theorem two_full_physical_eigenvectors_independent
    (E : Tensor3) (hE : E.transpose * E = 1)
    (c alpha beta gamma delta epsilon : ℝ)
    (h : let F := twoFullPhysicalCoordinateLinearEquiv E hE
      alpha • F (twoFullUpperEigenvector c) +
        beta • F (twoFullLowerEigenvector c) +
        gamma • F ![(0:ℝ),0,1,0,0] +
        delta • F ![(0:ℝ),0,0,1,0] +
        epsilon • F ![(0:ℝ),0,0,0,1] = 0) :
    alpha = 0 ∧ beta = 0 ∧ gamma = 0 ∧
      delta = 0 ∧ epsilon = 0 := by
  let F := twoFullPhysicalCoordinateLinearEquiv E hE
  have hF : F (alpha • twoFullUpperEigenvector c +
        beta • twoFullLowerEigenvector c +
        gamma • ![(0:ℝ),0,1,0,0] +
        delta • ![(0:ℝ),0,0,1,0] +
        epsilon • ![(0:ℝ),0,0,0,1]) = F 0 := by
    simpa only [map_add, map_smul, map_zero] using h
  exact two_full_canonical_eigenvectors_independent
    c alpha beta gamma delta epsilon (F.injective hF)

/-- Every nonzero eigenvector of the physical readout information operator
has one of the five eigenvalues listed in Proposition 4.2. -/
theorem two_full_physical_information_eigenvalue_list
    (E : Tensor3) (hE : E.transpose * E = 1) (c lambda : ℝ)
    (Q : stfSubspace) (hQ : Q ≠ 0)
    (heig : twoFullPhysicalInformationOperator E hE c Q = lambda • Q) :
    lambda = twoFullUpperEigenvalue c ∨
    lambda = twoFullLowerEigenvalue c ∨
    lambda = 1 ∨ lambda = (1+c)/2 ∨ lambda = (1-c)/2 := by
  let F := twoFullPhysicalCoordinateLinearEquiv E hE
  let v := F.symm Q
  have hv0 : v ≠ 0 := by
    intro h
    apply hQ
    have := congrArg F h
    simpa [v, F] using this
  have hcoord : twoFullDiagonalInformationMatrix (1+c) (1-c) *ᵥ v =
      lambda • v := by
    have hh := two_full_physical_information_action E hE c v
    have hF : F v = Q := F.apply_symm_apply Q
    rw [hF, heig, ← hF, ← map_smul] at hh
    exact F.injective hh.symm
  obtain ⟨alpha,beta,hv⟩ := two_full_canonical_eigenvectors_span c v
  have hlin :
      ((twoFullUpperEigenvalue c - lambda) * alpha) •
          twoFullUpperEigenvector c +
        ((twoFullLowerEigenvalue c - lambda) * beta) •
          twoFullLowerEigenvector c +
        ((1-lambda) * v 2) • ![(0:ℝ),0,1,0,0] +
        (((1+c)/2-lambda) * v 3) • ![(0:ℝ),0,0,1,0] +
        (((1-c)/2-lambda) * v 4) • ![(0:ℝ),0,0,0,1] = 0 := by
    have h2 : twoFullDiagonalInformationMatrix (1+c) (1-c) *ᵥ
        ![(0:ℝ),0,1,0,0] = (1:ℝ) • ![(0:ℝ),0,1,0,0] := by
      convert (two_full_diagonal_information_offdiag_eigenvectors (1+c) (1-c)).1
        using 1 <;> ring
    have h3 :=
      (two_full_diagonal_information_offdiag_eigenvectors (1+c) (1-c)).2.1
    have h4 :=
      (two_full_diagonal_information_offdiag_eigenvectors (1+c) (1-c)).2.2
    have hh := hcoord
    rw [hv] at hh
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul,
      two_full_upper_eigenvector_equation,
      two_full_lower_eigenvector_equation, h2, h3, h4,
      smul_add, smul_smul] at hh
    apply sub_eq_zero.mpr at hh
    convert hh using 1 <;> module
  obtain ⟨hup,hlo,h2,h3,h4⟩ :=
    two_full_canonical_eigenvectors_independent c _ _ _ _ _ hlin
  by_cases ha : alpha ≠ 0
  · left
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hup).resolve_right ha)).symm
  by_cases hb : beta ≠ 0
  · right; left
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hlo).resolve_right hb)).symm
  by_cases htwo : v 2 ≠ 0
  · right; right; left
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right htwo)).symm
  by_cases hthree : v 3 ≠ 0
  · right; right; right; left
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hthree)).symm
  by_cases hfour : v 4 ≠ 0
  · right; right; right; right
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right hfour)).symm
  apply False.elim (hv0 ?_)
  have ha0 : alpha = 0 := not_ne_iff.mp ha
  have hb0 : beta = 0 := not_ne_iff.mp hb
  have h20 : v 2 = 0 := not_ne_iff.mp htwo
  have h30 : v 3 = 0 := not_ne_iff.mp hthree
  have h40 : v 4 = 0 := not_ne_iff.mp hfour
  simpa [ha0, hb0, h20, h30, h40] using hv

theorem two_full_physical_information_lower_is_least
    (E : Tensor3) (hE : E.transpose * E = 1)
    (c : ℝ) (hc : 0 ≤ c) :
    (∃ Q : stfSubspace, Q ≠ 0 ∧
      twoFullPhysicalInformationOperator E hE c Q =
        twoFullLowerEigenvalue c • Q) ∧
    (∀ (lambda : ℝ) (Q : stfSubspace), Q ≠ 0 →
      twoFullPhysicalInformationOperator E hE c Q = lambda • Q →
      twoFullLowerEigenvalue c ≤ lambda) := by
  constructor
  · let F := twoFullPhysicalCoordinateLinearEquiv E hE
    refine ⟨F (twoFullLowerEigenvector c), ?_, ?_⟩
    · exact fun h => two_full_lower_eigenvector_ne_zero c
        (F.injective (by simpa using h))
    · exact (two_full_physical_information_five_eigenpairs E hE c).2.1
  · intro lambda Q hQ heig
    rcases two_full_physical_information_eigenvalue_list E hE c lambda Q hQ heig with
      h | h | h | h | h
    · rw [h]; exact (two_full_canonical_lowest_candidate c hc).1
    · rw [h]
    · rw [h]; exact (two_full_canonical_lowest_candidate c hc).2.1
    · rw [h]; exact (two_full_canonical_lowest_candidate c hc).2.2.1
    · rw [h]; exact (two_full_canonical_lowest_candidate c hc).2.2.2

/-- For every pair of unit normals, a physical STF information operator
represents the actual readout pairing and has the exact five-dimensional
eigenbasis and least eigenvalue of the manuscript. -/
theorem two_full_actual_information_spectrum
    (n m : Vector3) (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) :
    ∃ E : Tensor3, ∃ hE : E.transpose * E = 1,
      let c := |twoFullC n m|
      let F := twoFullPhysicalCoordinateLinearEquiv E hE
      let I := twoFullPhysicalInformationOperator E hE c
      (∀ Q R : stfSubspace,
        twoFullFrobeniusPair Q (I R) = twoFullReadingPair n m Q R) ∧
      (I (F (twoFullUpperEigenvector c)) =
          twoFullUpperEigenvalue c • F (twoFullUpperEigenvector c) ∧
        I (F (twoFullLowerEigenvector c)) =
          twoFullLowerEigenvalue c • F (twoFullLowerEigenvector c) ∧
        I (F ![(0:ℝ),0,1,0,0]) = (1:ℝ) • F ![(0:ℝ),0,1,0,0] ∧
        I (F ![(0:ℝ),0,0,1,0]) = ((1+c)/2) • F ![(0:ℝ),0,0,1,0] ∧
        I (F ![(0:ℝ),0,0,0,1]) = ((1-c)/2) • F ![(0:ℝ),0,0,0,1]) ∧
      (∃ Q : stfSubspace, Q ≠ 0 ∧ I Q = twoFullLowerEigenvalue c • Q) ∧
      (∀ (lambda : ℝ) (Q : stfSubspace), Q ≠ 0 →
        I Q = lambda • Q → twoFullLowerEigenvalue c ≤ lambda) := by
  obtain ⟨E,hE,hdiag⟩ := two_full_diagonal_frame_exists n m hn hm
  refine ⟨E,hE,?_,two_full_physical_information_five_eigenpairs E hE _,
    (two_full_physical_information_lower_is_least E hE _ (abs_nonneg _)).1,
    (two_full_physical_information_lower_is_least E hE _ (abs_nonneg _)).2⟩
  exact two_full_physical_information_is_readout_operator n m E hE hdiag

theorem two_full_actual_least_sensitivity_optimum
    (n m : Vector3) (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) :
    twoFullLowerEigenvalue |twoFullC n m| ≤ (1/3:ℝ) ∧
    (twoFullLowerEigenvalue |twoFullC n m| = (1/3:ℝ) ↔
      twoFullC n m = 0) := by
  constructor
  · exact weakest_two_full_max_at_zero _
  · simpa [twoFullLowerEigenvalue, weakestTwoFullSensitivity]
      using (weakest_two_full_eq_max_iff |twoFullC n m|).trans abs_eq_zero

end Continuance.OrbitalQuadrupole
