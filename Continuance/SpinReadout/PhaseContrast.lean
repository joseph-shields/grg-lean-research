import Continuance.SpinReadout.FourRotations

/-!
# PUB05: opposite-phase correlation contrast

The optional two-phase measurement in the paper removes the marginal
terms exactly. This is an algebraic identity for the same fixed
preparation and input state, not a statement about shot noise.
-/

namespace Continuance.SpinReadout

/-- The opposite-phase contrast labelled `eq:phasecontrast` in PUB05, for every
preparation matrix and every Bloch-coordinate input. -/
theorem prepared_opposite_phase_contrast
    (R : Correlation3) (a b : Bloch3) (T : Correlation3)
    (i : Fin 3) :
    (preparedHistory R a b T (Real.pi / 2) i -
        preparedHistory R a b T (3 * Real.pi / 2) i) / 2 =
      orientedCorrelation (R * T) i := by
  have harg : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [harg, Real.sin_add]
    simp
  have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [harg, Real.cos_add]
    simp
  simp [preparedHistory, freeHistory, hsin, hcos,
    Real.sin_pi_div_two, Real.cos_pi_div_two]

end Continuance.SpinReadout
