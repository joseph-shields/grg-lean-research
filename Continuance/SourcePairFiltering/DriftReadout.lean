import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# PUB04 unnumbered drift and fixed-profile force

The logarithmic slope of a screened response acquires the derivative of
a separation-dependent amplitude. The radial derivative of a fixed single-sector
potential has the paper's force normalization. Positivity, differentiability
and nonzero calibration are explicit hypotheses; no physical drift diagnosis follows.
-/

namespace Continuance.SourcePairFiltering

/-- A screened single-sector response with a separation-dependent amplitude. -/
noncomputable def rangeSignalWithAmplitude (A : ℝ → ℝ) (κ : ℝ) (R : ℝ) : ℝ :=
  A R * Real.exp (-κ * R)

theorem logarithmic_rate_with_amplitude_drift
    (A : ℝ → ℝ) (κ R : ℝ)
    (hA : 0 < A R) (hDiff : DifferentiableAt ℝ A R) :
    deriv (fun x => -Real.log (rangeSignalWithAmplitude A κ x)) R =
      κ - deriv A R / A R := by
  have hAderiv : HasDerivAt A (deriv A R) R := hDiff.hasDerivAt
  have hLin : HasDerivAt (fun x : ℝ => -κ * x) (-κ) R := by
    convert (hasDerivAt_id R).const_mul (-κ) using 1
    · funext x; simp
    · ring
  have hExp : HasDerivAt (fun x : ℝ => Real.exp (-κ * x))
      (-κ * Real.exp (-κ * R)) R := by
    convert (Real.hasDerivAt_exp (-κ * R)).comp R hLin using 1
    · funext x; simp
    · ring
  have hF : HasDerivAt (rangeSignalWithAmplitude A κ)
      (deriv A R * Real.exp (-κ * R) + A R * (-κ * Real.exp (-κ * R))) R := by
    convert hAderiv.mul hExp using 1
    funext x
    rfl
  have hFnonzero : rangeSignalWithAmplitude A κ R ≠ 0 :=
    ne_of_gt (mul_pos hA (Real.exp_pos _))
  have hLog := (Real.hasDerivAt_log hFnonzero).comp R hF
  have hNeg : HasDerivAt (fun x => -Real.log (rangeSignalWithAmplitude A κ x))
      (-((rangeSignalWithAmplitude A κ R)⁻¹ *
        (deriv A R * Real.exp (-κ * R) + A R * (-κ * Real.exp (-κ * R))))) R := by
    convert hLog.neg using 1
    funext x
    rfl
  rw [hNeg.deriv]
  dsimp [rangeSignalWithAmplitude]
  field_simp [ne_of_gt hA, Real.exp_ne_zero]
  ring

noncomputable def fixedSectorPotential (C A κ : ℝ) (R : ℝ) : ℝ :=
  C * A * Real.exp (-κ * R) / R

theorem fixed_sector_force_normalization
    (C A κ R : ℝ) (hC : C ≠ 0) (hR : 0 < R) :
    -(deriv (fixedSectorPotential C A κ) R) * R ^ 2 / C =
      A * Real.exp (-κ * R) * (1 + κ * R) := by
  have hLin : HasDerivAt (fun x : ℝ => -κ * x) (-κ) R := by
    convert (hasDerivAt_id R).const_mul (-κ) using 1
    · funext x; simp
    · ring
  have hExp : HasDerivAt (fun x : ℝ => Real.exp (-κ * x))
      (-κ * Real.exp (-κ * R)) R := by
    convert (Real.hasDerivAt_exp (-κ * R)).comp R hLin using 1
    · funext x; simp
    · ring
  have hNumer : HasDerivAt (fun x : ℝ => C * A * Real.exp (-κ * x))
      (C * A * (-κ * Real.exp (-κ * R))) R := by
    simpa only [mul_assoc] using hExp.const_mul (C * A)
  have hPot : HasDerivAt (fixedSectorPotential C A κ)
      ((C * A * (-κ * Real.exp (-κ * R)) * R -
        (C * A * Real.exp (-κ * R))) / R ^ 2) R := by
    convert hNumer.div (hasDerivAt_id R) (ne_of_gt hR) using 1
    · funext x; rfl
    · simp
  rw [hPot.deriv]
  field_simp [hC, ne_of_gt hR]
  ring
end Continuance.SourcePairFiltering
