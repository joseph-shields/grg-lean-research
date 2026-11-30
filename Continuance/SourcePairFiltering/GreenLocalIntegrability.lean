import Continuance.SourcePairFiltering.GreenMatrixFlux
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-!
# PUB04: local integrability at the Green point source

The three-dimensional Yukawa singularity is only inverse radius. Mathlib's
power bound criterion makes it locally integrable, so it may act on compactly
supported test functions. The distributional field equation is separate.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory

private abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)

/-- The unnormalized point Yukawa factor, with Lean's total division assigning
value zero at the origin; this value is irrelevant to Lebesgue integration. -/
noncomputable def pointYukawaRadial (kappa : ℝ) (x : EuclideanThree) : ℝ :=
  yukawaRadial kappa ‖x‖

/-- In three dimensions, the inverse-radius Yukawa factor is locally
integrable at the source for every nonnegative screening rate. -/
theorem point_yukawa_locally_integrable
    (kappa : ℝ) (hk : 0 ≤ kappa) :
    LocallyIntegrable (pointYukawaRadial kappa)
      (volume : Measure EuclideanThree) := by
  have hdim : 1 ≤ Module.finrank ℝ EuclideanThree := by
    norm_num [finrank_euclideanSpace_fin]
  have hpow : (1 : ℝ) < Module.finrank ℝ EuclideanThree := by
    norm_num [finrank_euclideanSpace_fin]
  apply locallyIntegrable_of_norm_le_rpow hdim hpow
  · exact Filter.Eventually.of_forall (fun x => by
      have hn : 0 ≤ ‖x‖ := norm_nonneg x
      have he : Real.exp (-kappa * ‖x‖) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [mul_nonneg hk hn]
      have hnonneg : 0 ≤ Real.exp (-kappa * ‖x‖) / ‖x‖ :=
        div_nonneg (Real.exp_pos _).le hn
      change ‖Real.exp (-kappa * ‖x‖) / ‖x‖‖ ≤
        (1 : ℝ) * ‖x‖ ^ (-(1 : ℝ))
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, one_mul,
        Real.rpow_neg_one]
      simpa only [one_div] using div_le_div_of_nonneg_right he hn)
  · have hm : Measurable (pointYukawaRadial kappa) := by
      unfold pointYukawaRadial yukawaRadial
      fun_prop
    exact hm.aestronglyMeasurable

/-- Every entry of the actual 240-root Green matrix is locally integrable
in physical three-space, including its singular source point. -/
theorem root_green_entry_locally_integrable
    (mu eta : ℝ) (hmu : 0 ≤ mu) (i j : Fin 240) :
    LocallyIntegrable (fun x : EuclideanThree =>
      rootGreenMatrix mu eta ‖x‖ i j) volume := by
  change LocallyIntegrable (fun x : EuclideanThree =>
    ∑ l : Fin 5,
      (yukawaRadial (rootScreeningRate mu eta l) ‖x‖ /
        (4 * Real.pi * (1 + eta * rootLaplacianEigenvalue l))) *
          rootTableProjector l i j) volume
  apply locallyIntegrable_finsetSum Finset.univ
  intro l _
  have hloc := point_yukawa_locally_integrable
    (rootScreeningRate mu eta l)
    (root_screening_rate_nonnegative mu eta hmu l)
  have hscaled := hloc.smul
    (rootTableProjector l i j /
      (4 * Real.pi * (1 + eta * rootLaplacianEigenvalue l)))
  convert hscaled using 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, pointYukawaRadial]
  ring

/-- The Green matrix entry defines a genuine distribution on smooth compactly
supported tests, rather than Mathlib's fallback zero for nonintegrable data. -/
noncomputable def rootGreenEntryDistribution
    (mu eta : ℝ) (i j : Fin 240) :
    Distribution (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤ :=
  Distribution.ofFun ⊤ (fun x : EuclideanThree =>
    rootGreenMatrix mu eta ‖x‖ i j) volume ⊤

theorem root_green_entry_distribution_apply
    (mu eta : ℝ) (hmu : 0 ≤ mu) (i j : Fin 240)
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤) :
    rootGreenEntryDistribution mu eta i j φ =
      ∫ x : EuclideanThree,
        φ x * rootGreenMatrix mu eta ‖x‖ i j := by
  exact Distribution.ofFun_apply
    (locallyIntegrableOn_univ.mpr
      (root_green_entry_locally_integrable mu eta hmu i j))

end Continuance.SourcePairFiltering
