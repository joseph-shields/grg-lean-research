import Continuance.SourcePairFiltering.RootGreenBridge
import Mathlib.Tactic

/-!
# PUB04: kinetic-weighted small-sphere Green flux

The actual 240-root Green matrix has the correct identity coefficient in
its shrinking-sphere flux. This is a necessary finite-dimensional part of
the point-source distributional claim. `GreenMatrixSpatialSource.lean` proves
that claim directly on spatial tests; this flux is a separate coefficient check.
-/

namespace Continuance.SourcePairFiltering

/-- At every positive radius, weighting the Green derivative by the
kinetic matrix cancels its sector denominators exactly. -/
theorem root_green_weighted_flux_formula
    (mu eta radius : ℝ) (heta : 0 ≤ eta) (hr : 0 < radius) :
    ((1 : Matrix (Fin 240) (Fin 240) ℝ) + eta • rootGraphLaplacian) *
      ((-(4 * Real.pi * radius ^ 2)) •
        greenMatrixFirst rootTableProjector rootLaplacianEigenvalue
          (rootScreeningRate mu eta) eta radius) =
    spectralKernel rootTableProjector
      (fun l => Real.exp (-rootScreeningRate mu eta l * radius) *
        (rootScreeningRate mu eta l * radius + 1)) := by
  have hscaled :
      (-(4 * Real.pi * radius ^ 2)) •
        greenMatrixFirst rootTableProjector rootLaplacianEigenvalue
          (rootScreeningRate mu eta) eta radius =
      spectralKernel rootTableProjector (fun l =>
        -(4 * Real.pi * radius ^ 2) *
          (yukawaRadialFirst (rootScreeningRate mu eta l) radius /
            (4 * Real.pi * (1 + eta * rootLaplacianEigenvalue l)))) := by
    simp [greenMatrixFirst, spectralKernel, Finset.smul_sum, smul_smul]
  rw [← root_kinetic_operator eta, hscaled]
  rw [spectral_kernel_product rootTableProjector
    root_table_projector_orthogonal]
  congr 1
  funext l
  have hden := root_kinetic_positive eta heta l
  have hdenne : 1 + eta * rootLaplacianEigenvalue l ≠ 0 := ne_of_gt hden
  have hrne : radius ≠ 0 := ne_of_gt hr
  have hpine : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  unfold yukawaRadialFirst
  field_simp [hdenne, hrne, hpine]

/-- The complete 240-root kinetic-weighted flux tends entrywise to the
identity matrix as the sphere shrinks to the source point. -/
theorem root_green_weighted_flux_tendsto_identity
    (mu eta : ℝ) (heta : 0 ≤ eta) (i j : Fin 240) :
    Filter.Tendsto
      (fun radius : ℝ =>
        (((1 : Matrix (Fin 240) (Fin 240) ℝ) +
          eta • rootGraphLaplacian) *
          ((-(4 * Real.pi * radius ^ 2)) •
            greenMatrixFirst rootTableProjector rootLaplacianEigenvalue
              (rootScreeningRate mu eta) eta radius)) i j)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds ((1 : Matrix (Fin 240) (Fin 240) ℝ) i j)) := by
  have hsector (l : Fin 5) :
      Filter.Tendsto
        (fun radius : ℝ =>
          Real.exp (-rootScreeningRate mu eta l * radius) *
            (rootScreeningRate mu eta l * radius + 1))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 1) := by
    have hc : ContinuousAt
        (fun radius : ℝ =>
          Real.exp (-rootScreeningRate mu eta l * radius) *
            (rootScreeningRate mu eta l * radius + 1)) 0 := by
      fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsum : Filter.Tendsto
      (fun radius : ℝ => ∑ l : Fin 5,
        (Real.exp (-rootScreeningRate mu eta l * radius) *
          (rootScreeningRate mu eta l * radius + 1)) *
            rootTableProjector l i j)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (∑ l : Fin 5, rootTableProjector l i j)) := by
    have h := tendsto_finsetSum Finset.univ (fun l _ =>
      (hsector l).mul_const (rootTableProjector l i j))
    simpa using h
  have hcomplete : (∑ l : Fin 5, rootTableProjector l i j) =
      (1 : Matrix (Fin 240) (Fin 240) ℝ) i j := by
    change (∑ l : Fin 5, rootTableProjector l) i j = _
    rw [root_table_projector_complete]
  rw [← hcomplete]
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with radius hr
  rw [root_green_weighted_flux_formula mu eta radius heta hr]
  simp only [spectralKernel, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]

end Continuance.SourcePairFiltering
