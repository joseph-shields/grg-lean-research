import Continuance.OrbitalQuadrupole.NuisanceIdentifiability
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# PUB06 Proposition 7.1: full-column-rank least-squares inverse

This module constructs the source's `(AᵀA)⁻¹Aᵀ` from the actual adjoint of a
finite-dimensional real Hilbert-space design, rather than assuming a left
inverse with unspecified noise properties.
-/

namespace Continuance.OrbitalQuadrupole

variable {E Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Full column rank makes the normal operator `AᵀA` an isomorphism. -/
noncomputable def profileNormalEquiv
    (A : E →ₗ[ℝ] Y) (hA : Function.Injective A) : E ≃ₗ[ℝ] E :=
  (A.adjoint.comp A).linearEquivOfInjective
    (by
      change Function.Injective (A.adjoint ∘ A)
      exact (LinearMap.adjoint_comp_self_injective_iff A).mpr hA)
    rfl

/-- The source's full-column-rank Moore–Penrose/least-squares expression
`A⁺ = (AᵀA)⁻¹Aᵀ`. -/
noncomputable def profilePseudoInverse
    (A : E →ₗ[ℝ] Y) (hA : Function.Injective A) : Y →ₗ[ℝ] E :=
  (profileNormalEquiv A hA).symm.toLinearMap.comp A.adjoint

/-- The inverse normal operator appearing in the printed covariance. -/
noncomputable def profileNormalInverse
    (A : E →ₗ[ℝ] Y) (hA : Function.Injective A) : E →ₗ[ℝ] E :=
  (profileNormalEquiv A hA).symm.toLinearMap

theorem profile_normal_inverse_self_adjoint
    (A : E →ₗ[ℝ] Y) (hA : Function.Injective A) :
    (profileNormalInverse A hA).adjoint =
      profileNormalInverse A hA := by
  have hsym : (profileNormalEquiv A hA).IsSymmetric := by
    intro x y
    exact (LinearMap.isSymmetric_adjoint_comp_self A) x y
  exact hsym.toLinearMap_symm.adjoint_eq

theorem profile_pseudoinverse_adjoint
    (A : E →ₗ[ℝ] Y) (hA : Function.Injective A) :
    (profilePseudoInverse A hA).adjoint =
      A.comp (profileNormalInverse A hA) := by
  unfold profilePseudoInverse
  rw [LinearMap.adjoint_comp]
  change A.adjoint.adjoint ∘ₗ
    (profileNormalInverse A hA).adjoint =
      A.comp (profileNormalInverse A hA)
  rw [profile_normal_inverse_self_adjoint A hA,
    LinearMap.adjoint_adjoint]

/-- The printed pseudoinverse is a left inverse of the actual design. -/
theorem profile_pseudoinverse_left_inverse
    (A : E →ₗ[ℝ] Y) (hA : Function.Injective A) (x : E) :
    profilePseudoInverse A hA (A x) = x := by
  change (profileNormalEquiv A hA).symm
    ((profileNormalEquiv A hA) x) = x
  exact (profileNormalEquiv A hA).symm_apply_apply x

/-- The printed inverse solves the actual least-squares normal equation. -/
theorem profile_pseudoinverse_normal_equation
    (A : E →ₗ[ℝ] Y) (hA : Function.Injective A) (z : Y) :
    A.adjoint (A (profilePseudoInverse A hA z)) = A.adjoint z := by
  have h := (profileNormalEquiv A hA).apply_symm_apply (A.adjoint z)
  change (profileNormalEquiv A hA)
    ((profileNormalEquiv A hA).symm (A.adjoint z)) = A.adjoint z
  exact h

/-- The least-squares residual is orthogonal to every fitted column. -/
theorem profile_pseudoinverse_residual_orthogonal
    (A : E →ₗ[ℝ] Y) (hA : Function.Injective A)
    (z : Y) (x : E) :
    inner ℝ (z - A (profilePseudoInverse A hA z)) (A x) = 0 := by
  rw [← LinearMap.adjoint_inner_left A x
    (z - A (profilePseudoInverse A hA z))]
  rw [map_sub, profile_pseudoinverse_normal_equation A hA z]
  simp

/-- The source's `A⁺z` is a global least-squares minimizer among all tensor
coordinates, not merely an algebraic left inverse. -/
theorem profile_pseudoinverse_least_squares
    (A : E →ₗ[ℝ] Y) (hA : Function.Injective A)
    (z : Y) (x : E) :
    ‖z - A (profilePseudoInverse A hA z)‖ ^ 2 ≤
      ‖z - A x‖ ^ 2 := by
  let xhat := profilePseudoInverse A hA z
  have horth : inner ℝ (z - A xhat) (A (xhat - x)) = 0 :=
    profile_pseudoinverse_residual_orthogonal A hA z (xhat - x)
  have hsplit : z - A x = (z - A xhat) + A (xhat - x) := by
    rw [map_sub]
    abel
  rw [hsplit]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  nlinarith [sq_nonneg (‖A (xhat - x)‖)]

/-- The actual data-only source estimator `A⁺PLz` for a projected, whitened
design `A = PLD`. -/
noncomputable def profileLeastSquaresEstimate
    (A : E →ₗ[ℝ] Y) (hA : Function.Injective A)
    (L P : Y →ₗ[ℝ] Y) (z : Y) : E :=
  profilePseudoInverse A hA (P (L z))

/-- Under the exact linear measurement model, the printed estimator removes
the modeled nuisance and leaves only the projected whitened noise. -/
theorem profile_least_squares_noisy_eq
    {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (D : E →ₗ[ℝ] Y) (B : Θ →ₗ[ℝ] Y)
    (L P : Y →ₗ[ℝ] Y)
    (hkill : ∀ θ, P (L (B θ)) = 0)
    (hA : Function.Injective (P.comp (L.comp D)))
    (q : E) (θ : Θ) (e : Y) :
    profileLeastSquaresEstimate (P.comp (L.comp D)) hA L P
      (D q + B θ + e) =
      q + profilePseudoInverse (P.comp (L.comp D)) hA
        (P (L e)) := by
  simp [profileLeastSquaresEstimate, map_add, hkill]
  change profilePseudoInverse (P.comp (L.comp D)) hA
    ((P.comp (L.comp D)) q) = q
  exact profile_pseudoinverse_left_inverse _ hA q

/-- The printed least-squares estimator with the actual orthogonal residual
projector, an invertible whitening map and an arbitrary nuisance matrix. -/
theorem orthogonal_profile_least_squares_noisy_eq
    {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (D : E →ₗ[ℝ] Y) (B : Θ →ₗ[ℝ] Y)
    (L : Y ≃ₗ[ℝ] Y)
    (hA : Function.Injective
      ((nuisanceOrthogonalResidual (L.toLinearMap.comp B)).comp
        (L.toLinearMap.comp D)))
    (q : E) (θ : Θ) (e : Y) :
    let P := nuisanceOrthogonalResidual (L.toLinearMap.comp B)
    let A := P.comp (L.toLinearMap.comp D)
    profileLeastSquaresEstimate A hA L.toLinearMap P
      (D q + B θ + e) =
      q + profilePseudoInverse A hA (P (L e)) := by
  dsimp
  apply profile_least_squares_noisy_eq
  intro t
  exact ((nuisance_orthogonal_residual_removes_exactly
    (L.toLinearMap.comp B)) (L (B t))).mpr ⟨t, rfl⟩

end Continuance.OrbitalQuadrupole
