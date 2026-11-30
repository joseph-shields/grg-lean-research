import Continuance.SourcePairFiltering.GreenPointSourceCompetitor
import Mathlib.Analysis.Matrix.Normed

/-!
# PUB04: locally integrable same-source subtraction

The point-source weak equation uses compactly supported smooth spatial tests.
Its integrands are therefore integrable when each matrix entry of the
competitor difference is only locally integrable. No global L¹ bound,
continuity, or differentiability is needed for this subtraction step.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev RM := Matrix (Fin 240) (Fin 240) ℝ

private theorem matrix_left_entry_locallyIntegrable
    (A : RM) (D : E3 → RM)
    (hD : ∀ i j : Fin 240, LocallyIntegrable (fun x : E3 => D x i j) volume)
    (i j : Fin 240) :
    LocallyIntegrable (fun x : E3 => (A * D x) i j) volume := by
  simpa only [Matrix.mul_apply] using
    (locallyIntegrable_finsetSum Finset.univ (fun k _ => by
      convert (hD k j).smul (A i k) using 1))

/-- Every weak integrand of an entrywise locally integrable matrix
difference is integrable, because each test and its Laplacian have compact
support. -/
theorem pointWeakIntegrand_locally_integrable
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240, LocallyIntegrable (fun x : E3 => D x i j) volume)
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (mu eta : ℝ) (i j : Fin 240) :
    Integrable (pointWeakIntegrand φ mu eta D i j) volume := by
  let Z : RM := 1 + eta • rootGraphLaplacian
  have hZ := matrix_left_entry_locallyIntegrable Z D hD i j
  have hL := matrix_left_entry_locallyIntegrable rootGraphLaplacian D hD i j
  have hfirst : Integrable (fun x : E3 =>
      (-greenTestLaplacian φ x) * (Z * D x) i j) volume := by
    simpa [Pi.neg_apply, smul_eq_mul] using
      hZ.integrable_smul_left_of_hasCompactSupport
        (greenTestLaplacian φ).continuous.neg
        (greenTestLaplacian φ).hasCompactSupport.neg
  have hsecond : Integrable (fun x : E3 =>
      mu ^ 2 * φ x * (rootGraphLaplacian * D x) i j) volume := by
    have htest : HasCompactSupport (fun x : E3 => mu ^ 2 * φ x) :=
      φ.hasCompactSupport.mul_left
    simpa [Pi.mul_apply, smul_eq_mul, mul_assoc] using
      hL.integrable_smul_left_of_hasCompactSupport
        (continuous_const.mul φ.continuous) htest
  exact hfirst.add hsecond

/-- An entrywise locally integrable competitor with the same compact-test
point source as the concrete Green matrix has zero homogeneous weak source.
This is a subtraction theorem, not a uniqueness theorem: eliminating the
massless harmonic sector still needs an admissibility condition at infinity. -/
theorem root_local_same_source_weak_difference_zero
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240, LocallyIntegrable (fun x : E3 => D x i j) volume)
    (mu eta : ℝ) (hmu : 0 ≤ mu) (heta : 0 ≤ eta)
    (hsource : ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand φ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * φ 0) :
    ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand φ mu eta D i j x) = 0 := by
  exact root_same_source_weak_difference_zero D mu eta hmu heta
    (fun φ i j => pointWeakIntegrand_locally_integrable D hD φ mu eta i j)
    hsource

end Continuance.SourcePairFiltering
