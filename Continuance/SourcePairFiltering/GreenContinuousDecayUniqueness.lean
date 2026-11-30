import Continuance.SourcePairFiltering.GreenWeakHarmonicTranslatedBridge

/-!
# PUB04: pointwise uniqueness for continuous decaying Green differences

The exact normalized mollifications are smooth, classically harmonic and
still decay. The real maximum principle eliminates their real and imaginary
parts. Pointwise recovery eliminates the original zero-projected entry.
The already checked positive-sector tempered zeros become pointwise zeros by
the compact-test fundamental lemma and continuity. Projector completeness
then eliminates the whole matrix difference.
-/

namespace Continuance.SourcePairFiltering

noncomputable section

open Filter MeasureTheory
open scoped Laplacian Topology SchwartzMap Convolution
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev RM := Matrix (Fin 240) (Fin 240) ℝ
/-- A C² complex harmonic spatial field that decays off compact sets is zero.
Apply the checked real maximum-principle theorem to both components. -/
theorem harmonic_complex_spatial_unique (u : E3 → ℂ) (hs : ContDiff ℝ 2 u)
    (hd : Tendsto u (cocompact E3) (nhds 0))
    (hh : ∀ x, Laplacian.laplacian u x = 0) : ∀ x, u x = 0 := by
  have hrS : ContDiff ℝ 2 (fun x : E3 => (u x).re) :=
    Complex.reCLM.contDiff.comp hs
  have hiS : ContDiff ℝ 2 (fun x : E3 => (u x).im) :=
    Complex.imCLM.contDiff.comp hs
  have hrD : Tendsto (fun x : E3 => (u x).re) (cocompact E3) (nhds 0) := by
    simpa only [Function.comp_def, Complex.reCLM_apply, map_zero] using (Complex.reCLM.continuous.tendsto (0 : ℂ)).comp hd
  have hiD : Tendsto (fun x : E3 => (u x).im) (cocompact E3) (nhds 0) := by
    simpa only [Function.comp_def, Complex.imCLM_apply, map_zero] using (Complex.imCLM.continuous.tendsto (0 : ℂ)).comp hd
  have hrH : ∀ x, Laplacian.laplacian (fun y : E3 => (u y).re) x = 0 := by
    intro x
    have h := (hs.contDiffAt (x := x)).laplacian_CLM_comp_left (l := Complex.reCLM)
    simpa only [Function.comp_def, Complex.reCLM_apply, hh x, map_zero] using h
  have hiH : ∀ x, Laplacian.laplacian (fun y : E3 => (u y).im) x = 0 := by
    intro x
    have h := (hs.contDiffAt (x := x)).laplacian_CLM_comp_left (l := Complex.imCLM)
    simpa only [Function.comp_def, Complex.imCLM_apply, hh x, map_zero] using h
  have hr := harmonic_spatial_unique hrS hrD hrH
  have hi := harmonic_spatial_unique hiS hiD hiH
  intro x
  exact Complex.ext (hr x) (hi x)
open MeasureTheory
open scoped Convolution
/-- Every actual zero-projected entry of a globally continuous decaying
same-source matrix difference is pointwise zero. -/
theorem root_zero_projected_continuous_decay_entry_zero
    (D : E3 → Matrix (Fin 240) (Fin 240) ℝ) (hcont : Continuous D)
    (hdecay : Tendsto D (cocompact E3) (nhds 0))
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand ψ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : Matrix (Fin 240) (Fin 240) ℝ) i j * ψ 0)
    (i j : Fin 240) (x : E3) :
    ((rootTableProjector 0 * D x) i j : ℂ) = 0 := by
  let u : E3 → ℂ := fun y => ((rootTableProjector 0 * D y) i j : ℂ)
  have hc := (root_projected_entry_continuous_decay D hcont hdecay 0 i j).1
  apply continuous_zero_of_greenWeakBump_convolution_zero u hc
  · intro n y
    apply harmonic_complex_spatial_unique
    · exact root_zero_projected_mollifier_smooth D hcont i j n
    · exact root_zero_projected_mollifier_decay D hcont hdecay i j n
    · exact root_zero_projected_mollifier_harmonic
        D hcont hdecay mu eta hmu heta hsource i j n

/-- A positive graph projection of a globally continuous decaying same-source
difference is zero at every spatial point. The checked tempered zero action
becomes a compact-test integral, then local integrability and continuity fix
the pointwise representative. -/
theorem root_positive_projected_continuous_decay_entry_zero (D : E3 → RM) (hcont : Continuous D)
    (hdecay : Tendsto D (cocompact E3) (nhds 0))
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand ψ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * ψ 0)
    (l : Fin 5) (hl : l ≠ 0) (i j : Fin 240) (x : E3) :
    ((rootTableProjector l * D x) i j : ℂ) = 0 := by
  let u : E3 → ℂ := fun y => ((rootTableProjector l * D y) i j : ℂ)
  have hc := (root_projected_entry_continuous_decay D hcont hdecay l i j).1
  have hTD := root_continuous_decaying_same_source_positive_projected_zero
    D hcont hdecay mu eta hmu heta hsource l hl i j
  have hD := continuous_decay_matrix_entry_memLp_top D hcont hdecay
  have hae : ∀ᵐ y ∂(volume : Measure E3), u y = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hc.locallyIntegrable
    intro g hg hs
    let φ : 𝓢(E3, ℂ) := complexifySchwartz (hs.toSchwartzMap hg)
    have hact := congrArg (fun T => T φ) hTD
    simp only [zero_apply] at hact
    rw [root_bounded_projected_entry_action D hD l i j φ] at hact
    change (∫ y : E3, (g y : ℂ) * u y) = 0 at hact
    simpa only [Complex.real_smul] using hact
  exact congrFun ((hc.ae_eq_iff_eq volume continuous_zero).mp hae) x
/-- Any globally continuous matrix difference that tends to zero at spatial
infinity and preserves the concrete Green matrix point-source equation is
zero at every spatial point. This needs no C² or global L¹ premise. -/
theorem root_continuous_decaying_admissible_point_source_unique
    (D : E3 → RM) (hcont : Continuous D)
    (hdecay : Tendsto D (cocompact E3) (nhds 0))
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand ψ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * ψ 0) :
    ∀ x : E3, D x = 0 := by
  apply root_matrix_eq_zero_of_projected_eq_zero D
  intro l x
  ext i j
  have hc : ((rootTableProjector l * D x) i j : ℂ) = 0 := by
    by_cases hl : l = 0
    · subst l
      exact root_zero_projected_continuous_decay_entry_zero
        D hcont hdecay mu eta hmu heta hsource i j x
    · exact root_positive_projected_continuous_decay_entry_zero D hcont hdecay mu eta hmu heta hsource l hl i j x
  exact_mod_cast hc

end

end Continuance.SourcePairFiltering
