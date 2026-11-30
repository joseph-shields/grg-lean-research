import Continuance.SourcePairFiltering.GreenSchwartzCutoff
import Mathlib.Analysis.Distribution.TestFunction

/-!
# PUB04: real and complex compact-test bridge

Complex compact Schwartz tests split into real and imaginary compact tests.
Every real compact Schwartz test is a smooth compact test function. Thus a
complex-linear continuous functional is determined by its values on the
real compact test functions used in the concrete source identity.
-/

namespace Continuance.SourcePairFiltering

open scoped SchwartzMap

noncomputable section

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private def realPartSchwartz (φ : 𝓢(E3, ℂ)) : 𝓢(E3, ℝ) :=
  φ.postcompCLM Complex.reCLM

private def imagPartSchwartz (φ : 𝓢(E3, ℂ)) : 𝓢(E3, ℝ) :=
  φ.postcompCLM Complex.imCLM

/-- Include a real Schwartz test in the complex Schwartz space. -/
def complexifySchwartz (φ : 𝓢(E3, ℝ)) : 𝓢(E3, ℂ) :=
  φ.postcompCLM Complex.ofRealCLM

private theorem complex_schwartz_decompose (φ : 𝓢(E3, ℂ)) :
    φ = complexifySchwartz (realPartSchwartz φ) +
      Complex.I • complexifySchwartz (imagPartSchwartz φ) := by
  ext x
  simp [complexifySchwartz, realPartSchwartz, imagPartSchwartz]
  apply Complex.ext <;> simp

private theorem realPartSchwartz_compact (φ : 𝓢(E3, ℂ))
    (hφ : HasCompactSupport (φ : E3 → ℂ)) :
    HasCompactSupport (realPartSchwartz φ : E3 → ℝ) := by
  change HasCompactSupport (Complex.reCLM ∘ (φ : E3 → ℂ))
  exact hφ.comp_left (by simp)

private theorem imagPartSchwartz_compact (φ : 𝓢(E3, ℂ))
    (hφ : HasCompactSupport (φ : E3 → ℂ)) :
    HasCompactSupport (imagPartSchwartz φ : E3 → ℝ) := by
  change HasCompactSupport (Complex.imCLM ∘ (φ : E3 → ℂ))
  exact hφ.comp_left (by simp)

theorem complex_linear_zero_of_real_compact_schwartz
    (v : 𝓢(E3, ℂ) →ₗ[ℂ] ℂ)
    (hzero : ∀ ψ : 𝓢(E3, ℝ), HasCompactSupport (ψ : E3 → ℝ) →
      v (complexifySchwartz ψ) = 0)
    (φ : 𝓢(E3, ℂ)) (hφ : HasCompactSupport (φ : E3 → ℂ)) :
    v φ = 0 := by
  rw [complex_schwartz_decompose φ, map_add, map_smul,
    hzero _ (realPartSchwartz_compact φ hφ),
    hzero _ (imagPartSchwartz_compact φ hφ)]
  simp

private def compactRealSchwartzTest (ψ : 𝓢(E3, ℝ))
    (hψ : HasCompactSupport (ψ : E3 → ℝ)) :
    TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤ :=
  { toFun := ψ
    contDiff' := ψ.smooth (⊤ : ℕ∞)
    hasCompactSupport' := hψ
    tsupport_subset' := by intro x hx; trivial }

private theorem compactRealSchwartzTest_apply (ψ : 𝓢(E3, ℝ))
    (hψ : HasCompactSupport (ψ : E3 → ℝ)) (x : E3) :
    compactRealSchwartzTest ψ hψ x = ψ x := rfl

/-- Regard a real smooth compact test as a Schwartz test. -/
def realTestToSchwartz
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤) :
    𝓢(E3, ℝ) :=
  ψ.hasCompactSupport.toSchwartzMap ψ.contDiff

private theorem realTestToSchwartz_apply
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤) (x : E3) :
    realTestToSchwartz ψ x = ψ x := rfl

private theorem realTestToSchwartz_compactRealSchwartzTest
    (ψ : 𝓢(E3, ℝ)) (hψ : HasCompactSupport (ψ : E3 → ℝ)) :
    realTestToSchwartz (compactRealSchwartzTest ψ hψ) = ψ := by
  ext x
  rfl

theorem complex_linear_zero_of_real_smooth_compact_test
    (v : 𝓢(E3, ℂ) →ₗ[ℂ] ℂ)
    (hzero : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      v (complexifySchwartz (realTestToSchwartz ψ)) = 0)
    (φ : 𝓢(E3, ℂ)) (hφ : HasCompactSupport (φ : E3 → ℂ)) :
    v φ = 0 := by
  apply complex_linear_zero_of_real_compact_schwartz v ?_ φ hφ
  intro ψ hψ
  simpa [realTestToSchwartz_compactRealSchwartzTest ψ hψ] using
    hzero (compactRealSchwartzTest ψ hψ)

theorem continuous_linear_zero_of_real_smooth_compact_test
    (v : 𝓢(E3, ℂ) →L[ℂ] ℂ)
    (hzero : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      v (complexifySchwartz (realTestToSchwartz ψ)) = 0)
    (φ : 𝓢(E3, ℂ)) : v φ = 0 := by
  apply continuous_zero_of_compact_schwartz_tests v v.continuous ?_ φ
  intro ψ hψ
  exact complex_linear_zero_of_real_smooth_compact_test
    v.toLinearMap hzero ψ hψ

end

end Continuance.SourcePairFiltering
