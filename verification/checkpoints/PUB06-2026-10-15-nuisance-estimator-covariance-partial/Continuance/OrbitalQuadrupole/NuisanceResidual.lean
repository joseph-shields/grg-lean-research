import Continuance.OrbitalQuadrupole.NuisanceCovariance

/-!
# PUB06 Proposition 7.1: residual geometry

The fitted residual is the orthogonal projection of whitened error away from
the combined tensor/nuisance column space. Its rank is the source's residual
degrees-of-freedom count. The Gaussian-to-chi-square distribution step is
separate and is not asserted by these deterministic theorems.
-/

namespace Continuance.OrbitalQuadrupole

section General

variable {E Y Θ : Type*}
  [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [AddCommGroup Θ] [Module ℝ Θ]

/-- The source's stacked `[LD LB]` design as one linear map. -/
def combinedWhitenedDesign
    (D : E →ₗ[ℝ] Y) (B : Θ →ₗ[ℝ] Y)
    (L : Y →ₗ[ℝ] Y) : (E × Θ) →ₗ[ℝ] Y where
  toFun x := L (D x.1 + B x.2)
  map_add' x y := by simp [map_add, add_add_add_comm]
  map_smul' a x := by simp [map_smul, smul_add]

omit [FiniteDimensional ℝ Y] in
theorem combined_whitened_design_apply
    (D : E →ₗ[ℝ] Y) (B : Θ →ₗ[ℝ] Y)
    (L : Y →ₗ[ℝ] Y) (q : E) (θ : Θ) :
    combinedWhitenedDesign D B L (q,θ) =
      L (D q + B θ) := rfl

/-- Orthogonal fitting removes exactly the modeled signal, leaving the
residual projection of whitened error. -/
theorem combined_fitted_residual_eq_error
    (D : E →ₗ[ℝ] Y) (B : Θ →ₗ[ℝ] Y)
    (L : Y →ₗ[ℝ] Y) (q : E) (θ : Θ) (e : Y) :
    let C := combinedWhitenedDesign D B L
    let R := nuisanceOrthogonalResidual C
    R (L (D q + B θ + e)) = R (L e) := by
  dsimp
  rw [map_add, map_add]
  have hkill := (nuisance_orthogonal_residual_removes_exactly
    (combinedWhitenedDesign D B L)) (L (D q + B θ))
  have hz : nuisanceOrthogonalResidual
      (combinedWhitenedDesign D B L) (L (D q + B θ)) = 0 :=
    hkill.mpr ⟨(q,θ), rfl⟩
  rw [hz, zero_add]

/-- The deterministic dimension behind the paper's residual chi-square
degrees of freedom. For `Y=ℝ^(2N)`, the right side is `2N`. -/
theorem combined_residual_dimension
    (D : E →ₗ[ℝ] Y) (B : Θ →ₗ[ℝ] Y)
    (L : Y →ₗ[ℝ] Y) :
    Module.finrank ℝ
      (LinearMap.range
        (nuisanceOrthogonalResidual (combinedWhitenedDesign D B L))) +
      Module.finrank ℝ
        (LinearMap.range (combinedWhitenedDesign D B L)) =
      Module.finrank ℝ Y :=
  nuisance_residual_dimension (combinedWhitenedDesign D B L)

end General

section TwoN

variable {E Θ : Type*}
  [AddCommGroup E] [Module ℝ E]
  [AddCommGroup Θ] [Module ℝ Θ]

/-- For the paper's `2N` tangent scalar means, the residual dimension is
literally `2N - rank[LD LB]`. This is a dimension result, not yet a law. -/
theorem combined_residual_dimension_two_n
    (N : ℕ)
    (D : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (2*N)))
    (B : Θ →ₗ[ℝ] EuclideanSpace ℝ (Fin (2*N)))
    (L : EuclideanSpace ℝ (Fin (2*N)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (2*N))) :
    Module.finrank ℝ
      (LinearMap.range
        (nuisanceOrthogonalResidual
          (combinedWhitenedDesign D B L))) =
      2*N - Module.finrank ℝ
        (LinearMap.range (combinedWhitenedDesign D B L)) := by
  have h := combined_residual_dimension D B L
  have hdim : Module.finrank ℝ
      (EuclideanSpace ℝ (Fin (2*N))) = 2*N := by simp
  rw [hdim] at h
  omega

end TwoN

end Continuance.OrbitalQuadrupole
