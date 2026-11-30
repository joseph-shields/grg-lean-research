import Continuance.OrbitalQuadrupole.TwoFullInformationCoordinates

/-!
# PUB06 Proposition 4.2: normalized STF coordinates cover the tensor space

The supplement's Frobenius-normalized five coordinates have an explicit inverse
to the raw STF coordinates. Every STF tensor is represented by exactly one
normalized coordinate vector.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

noncomputable def twoFullFrobeniusInverse (q : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![(q 0-q 1)*Real.sqrt 2/2,
    (q 0+q 1)*Real.sqrt 6/2,
    q 2*Real.sqrt 2, q 3*Real.sqrt 2, q 4*Real.sqrt 2]

theorem two_full_frobenius_coordinates_right_inverse (q : Fin 5 → ℝ) :
    twoFullFrobeniusCoordinates (twoFullFrobeniusInverse q) = q := by
  funext i
  fin_cases i <;>
    simp [twoFullFrobeniusCoordinates, twoFullFrobeniusInverse]
  all_goals
    have h2 : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
    have h6 : (Real.sqrt 6)^2 = (6:ℝ) := Real.sq_sqrt (by norm_num)
    have hn2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    have hn6 : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    field_simp <;> ring_nf

theorem two_full_frobenius_coordinates_left_inverse (v : Fin 5 → ℝ) :
    twoFullFrobeniusInverse (twoFullFrobeniusCoordinates v) = v := by
  funext i
  fin_cases i <;>
    simp [twoFullFrobeniusCoordinates, twoFullFrobeniusInverse]
  all_goals
    have h2 : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
    have h6 : (Real.sqrt 6)^2 = (6:ℝ) := Real.sq_sqrt (by norm_num)
    have hn2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    have hn6 : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    field_simp <;> ring_nf

noncomputable def twoFullFrobeniusEquiv :
    (Fin 5 → ℝ) ≃ (Fin 5 → ℝ) where
  toFun := twoFullFrobeniusCoordinates
  invFun := twoFullFrobeniusInverse
  left_inv := two_full_frobenius_coordinates_left_inverse
  right_inv := two_full_frobenius_coordinates_right_inverse

theorem two_full_frobenius_stf_surjective (Q : stfSubspace) :
    ∃ v : Fin 5 → ℝ,
      stfMatrix (twoFullFrobeniusCoordinates v) = Q.val := by
  refine ⟨twoFullFrobeniusInverse (stfCoordinates Q), ?_⟩
  rw [two_full_frobenius_coordinates_right_inverse,
    stf_coordinates_reconstruct]

end Continuance.OrbitalQuadrupole
