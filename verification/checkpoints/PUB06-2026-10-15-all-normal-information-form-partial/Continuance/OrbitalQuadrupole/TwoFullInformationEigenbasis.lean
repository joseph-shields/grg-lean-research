import Continuance.OrbitalQuadrupole.TwoFullInformationCoordinates
import Continuance.OrbitalQuadrupole.TwoFullSensitivityBounds

/-!
# PUB06 Proposition 4.2: complete spectrum in a diagonal normal-Gram frame

The explicit two-by-two STF block has two nonzero, independent eigenvectors.
Together with the three scalar-block coordinate vectors, they span all five
Frobenius-normalized STF coordinates. The lower root is the least of the five
listed values for nonnegative c. Transport from an arbitrary physical pair of
unit normals into this diagonal frame remains a separate obligation.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

noncomputable def twoFullUpperEigenvalue (c : ℝ) : ℝ :=
  (2 + Real.sqrt (1 + 3*c^2)) / 3
noncomputable def twoFullLowerEigenvalue (c : ℝ) : ℝ :=
  (2 - Real.sqrt (1 + 3*c^2)) / 3
noncomputable def twoFullBlockCoupling (c : ℝ) : ℝ := c / Real.sqrt 3
noncomputable def twoFullUpperEigenvector (c : ℝ) : Fin 5 → ℝ :=
  ![twoFullUpperEigenvalue c - 1/3, twoFullBlockCoupling c, 0, 0, 0]
noncomputable def twoFullLowerEigenvector (c : ℝ) : Fin 5 → ℝ :=
  ![twoFullBlockCoupling c, twoFullLowerEigenvalue c - 1, 0, 0, 0]

private theorem coupling_sq (c : ℝ) :
    (twoFullBlockCoupling c)^2 = c^2 / 3 := by
  have h3 : (Real.sqrt 3)^2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  have hn3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  simp [twoFullBlockCoupling]
  field_simp
  rw [h3]

private theorem upper_det (c : ℝ) :
    (1 - twoFullUpperEigenvalue c) * (1/3 - twoFullUpperEigenvalue c) -
      (twoFullBlockCoupling c)^2 = 0 := by
  have h := (two_full_diagonal_block_characteristic c).1
  rw [coupling_sq]
  exact h

private theorem lower_det (c : ℝ) :
    (1 - twoFullLowerEigenvalue c) * (1/3 - twoFullLowerEigenvalue c) -
      (twoFullBlockCoupling c)^2 = 0 := by
  have h := (two_full_diagonal_block_characteristic c).2
  rw [coupling_sq]
  exact h

theorem two_full_diagonal_information_block_action (a b x y : ℝ) :
    twoFullDiagonalInformationMatrix a b *ᵥ ![x, y, 0, 0, 0] =
      ![(a+b)/2*x + (a-b)/(2*Real.sqrt 3)*y,
        (a-b)/(2*Real.sqrt 3)*x + (a+b)/6*y, 0, 0, 0] := by
  ext i
  fin_cases i <;>
    simp [twoFullDiagonalInformationMatrix, Matrix.mulVec,
      vecHead, vecTail]

theorem two_full_canonical_block_action (c x y : ℝ) :
    twoFullDiagonalInformationMatrix (1+c) (1-c) *ᵥ ![x,y,0,0,0] =
      ![x + twoFullBlockCoupling c*y,
        twoFullBlockCoupling c*x + y/3, 0,0,0] := by
  rw [two_full_diagonal_information_block_action]
  ext i
  fin_cases i <;> norm_num [twoFullBlockCoupling, vecHead, vecTail] <;> ring <;> simp

private theorem upper_block_pair (lambda t : ℝ)
    (hd : (1-lambda)*(1/3-lambda)-t^2=0) :
    ![(lambda-1/3)+t*t, t*(lambda-1/3)+t/3, (0:ℝ),0,0] =
      lambda • ![lambda-1/3,t,(0:ℝ),0,0] := by
  ext i
  fin_cases i <;> simp <;> nlinarith [hd]

theorem two_full_upper_eigenvector_equation (c : ℝ) :
    twoFullDiagonalInformationMatrix (1+c) (1-c) *ᵥ
      twoFullUpperEigenvector c =
        twoFullUpperEigenvalue c • twoFullUpperEigenvector c := by
  rw [twoFullUpperEigenvector, two_full_canonical_block_action]
  exact upper_block_pair _ _ (upper_det c)

private theorem lower_block_pair (lambda t : ℝ)
    (hd : (1-lambda)*(1/3-lambda)-t^2=0) :
    ![t+t*(lambda-1), t*t+(lambda-1)/3, (0:ℝ),0,0] =
      lambda • ![t,lambda-1,(0:ℝ),0,0] := by
  ext i
  fin_cases i <;> simp <;> nlinarith [hd]

theorem two_full_lower_eigenvector_equation (c : ℝ) :
    twoFullDiagonalInformationMatrix (1+c) (1-c) *ᵥ
      twoFullLowerEigenvector c =
        twoFullLowerEigenvalue c • twoFullLowerEigenvector c := by
  rw [twoFullLowerEigenvector, two_full_canonical_block_action]
  exact lower_block_pair _ _ (lower_det c)

theorem two_full_upper_eigenvector_ne_zero (c : ℝ) :
    twoFullUpperEigenvector c ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : Fin 5 → ℝ => v 0) h
  simp [twoFullUpperEigenvector, twoFullUpperEigenvalue] at h0
  have hr := Real.sqrt_nonneg (1 + 3*c^2)
  linarith

theorem two_full_lower_eigenvector_ne_zero (c : ℝ) :
    twoFullLowerEigenvector c ≠ 0 := by
  intro h
  have h1 := congrArg (fun v : Fin 5 → ℝ => v 1) h
  simp [twoFullLowerEigenvector, twoFullLowerEigenvalue] at h1
  have hr := Real.sqrt_nonneg (1 + 3*c^2)
  linarith

theorem two_full_block_eigenvector_determinant_neg (c : ℝ) :
    (twoFullUpperEigenvalue c - 1/3) *
      (twoFullLowerEigenvalue c - 1) -
      (twoFullBlockCoupling c)^2 < 0 := by
  have hr := Real.sqrt_nonneg (1 + 3*c^2)
  have hupper : 0 < twoFullUpperEigenvalue c - 1/3 := by
    dsimp [twoFullUpperEigenvalue]
    linarith
  have hlower : twoFullLowerEigenvalue c - 1 < 0 := by
    dsimp [twoFullLowerEigenvalue]
    linarith
  have hprod := mul_neg_of_pos_of_neg hupper hlower
  nlinarith [sq_nonneg (twoFullBlockCoupling c)]

theorem two_full_block_eigenvectors_independent (c alpha beta : ℝ)
    (h : alpha • twoFullUpperEigenvector c +
      beta • twoFullLowerEigenvector c = 0) :
    alpha = 0 ∧ beta = 0 := by
  have h0 := congrArg (fun v : Fin 5 → ℝ => v 0) h
  have h1 := congrArg (fun v : Fin 5 → ℝ => v 1) h
  simp [twoFullUpperEigenvector, twoFullLowerEigenvector,
    Pi.add_apply] at h0 h1
  have hdet := two_full_block_eigenvector_determinant_neg c
  have ha : alpha * ((twoFullUpperEigenvalue c - 1/3) *
      (twoFullLowerEigenvalue c - 1) -
      (twoFullBlockCoupling c)^2) = 0 := by
    linear_combination (twoFullLowerEigenvalue c - 1) * h0 -
      twoFullBlockCoupling c * h1
  have halpha : alpha = 0 := by
    exact (mul_eq_zero.mp ha).resolve_right (ne_of_lt hdet)
  constructor
  · exact halpha
  · rw [halpha] at h1
    have hD : twoFullLowerEigenvalue c - 1 ≠ 0 := by
      have hr := Real.sqrt_nonneg (1 + 3*c^2)
      dsimp [twoFullLowerEigenvalue]
      linarith
    exact (mul_eq_zero.mp (by simpa using h1)).resolve_right hD

private theorem solve_symmetric_two_by_two (u d t x y : ℝ)
    (hdet : u*d-t^2 ≠ 0) :
    let alpha := (d*x-t*y)/(u*d-t^2)
    let beta := (u*y-t*x)/(u*d-t^2)
    alpha*u + beta*t = x ∧ alpha*t + beta*d = y := by
  have hdet' : d*u-t^2 ≠ 0 := by simpa [mul_comm] using hdet
  dsimp
  constructor <;> field_simp [hdet, hdet'] <;> ring

theorem two_full_block_eigenvectors_span_coordinates (c x y : ℝ) :
    ∃ alpha beta : ℝ,
      alpha * (twoFullUpperEigenvalue c - 1/3) +
        beta * twoFullBlockCoupling c = x ∧
      alpha * twoFullBlockCoupling c +
        beta * (twoFullLowerEigenvalue c - 1) = y := by
  let u := twoFullUpperEigenvalue c - 1/3
  let d := twoFullLowerEigenvalue c - 1
  let t := twoFullBlockCoupling c
  have hdet : u*d-t^2 ≠ 0 := ne_of_lt (by
    simpa [u,d,t] using two_full_block_eigenvector_determinant_neg c)
  let alpha := (d*x-t*y)/(u*d-t^2)
  let beta := (u*y-t*x)/(u*d-t^2)
  refine ⟨alpha,beta,?_⟩
  exact solve_symmetric_two_by_two u d t x y hdet

theorem two_full_canonical_eigenvectors_span (c : ℝ) (v : Fin 5 → ℝ) :
    ∃ alpha beta : ℝ,
      v = alpha • twoFullUpperEigenvector c +
        beta • twoFullLowerEigenvector c +
        (v 2) • ![(0:ℝ),0,1,0,0] +
        (v 3) • ![(0:ℝ),0,0,1,0] +
        (v 4) • ![(0:ℝ),0,0,0,1] := by
  obtain ⟨alpha,beta,h0,h1⟩ :=
    two_full_block_eigenvectors_span_coordinates c (v 0) (v 1)
  refine ⟨alpha,beta,?_⟩
  ext i
  fin_cases i <;>
    simp [twoFullUpperEigenvector, twoFullLowerEigenvector,
      Pi.add_apply, vecHead, vecTail] <;>
      first | simpa [one_div] using h0.symm | exact h1.symm

theorem two_full_canonical_eigenvectors_independent
    (c alpha beta gamma delta epsilon : ℝ)
    (h : alpha • twoFullUpperEigenvector c +
      beta • twoFullLowerEigenvector c +
      gamma • ![(0:ℝ),0,1,0,0] +
      delta • ![(0:ℝ),0,0,1,0] +
      epsilon • ![(0:ℝ),0,0,0,1] = 0) :
    alpha = 0 ∧ beta = 0 ∧ gamma = 0 ∧ delta = 0 ∧ epsilon = 0 := by
  have h0 := congrArg (fun v : Fin 5 → ℝ => v 0) h
  have h1 := congrArg (fun v : Fin 5 → ℝ => v 1) h
  have h2 := congrArg (fun v : Fin 5 → ℝ => v 2) h
  have h3 := congrArg (fun v : Fin 5 → ℝ => v 3) h
  have h4 := congrArg (fun v : Fin 5 → ℝ => v 4) h
  simp [twoFullUpperEigenvector, twoFullLowerEigenvector,
    Pi.add_apply, vecHead, vecTail] at h0 h1 h2 h3 h4
  have hblock : alpha • twoFullUpperEigenvector c +
      beta • twoFullLowerEigenvector c = 0 := by
    ext i
    fin_cases i <;>
      simp [twoFullUpperEigenvector, twoFullLowerEigenvector,
        Pi.add_apply, vecHead, vecTail] <;>
        first | simpa [one_div] using h0 | exact h1
  obtain ⟨ha,hb⟩ := two_full_block_eigenvectors_independent c alpha beta hblock
  exact ⟨ha,hb,h2,h3,h4⟩

theorem two_full_canonical_lowest_candidate (c : ℝ)
    (hc0 : 0 ≤ c) :
    twoFullLowerEigenvalue c ≤ twoFullUpperEigenvalue c ∧
    twoFullLowerEigenvalue c ≤ 1 ∧
    twoFullLowerEigenvalue c ≤ (1+c)/2 ∧
    twoFullLowerEigenvalue c ≤ (1-c)/2 := by
  have hgap : twoFullLowerEigenvalue c ≤ (1-c)/2 := by
    simpa [twoFullLowerEigenvalue, weakestTwoFullSensitivity] using
      weakest_two_full_le_half_gap c hc0
  have hroot := Real.sqrt_nonneg (1 + 3*c^2)
  constructor
  · dsimp [twoFullUpperEigenvalue, twoFullLowerEigenvalue]
    linarith
  constructor
  · linarith
  constructor
  · linarith
  · exact hgap

end Continuance.OrbitalQuadrupole
