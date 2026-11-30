import Continuance.OrbitalQuadrupole.NuisanceLeastSquares

/-!
# PUB06 Proposition 7.1: profiled covariance under whitened noise

Finite weighted noise moments encode the covariance identity after whitening.
The algebraic proof only needs the moments; interpreting the weights as a
probability also requires the explicit normalization and positivity conditions.
-/

namespace Continuance.OrbitalQuadrupole

variable {E Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Whitened data error has identity second moment in every test direction. -/
def FiniteWhiteNoise {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (ξ : Ω → Y) : Prop :=
  ∀ u v : Y,
    icoExpectation p (fun ω =>
      inner ℝ u (ξ ω) * inner ℝ v (ξ ω)) = inner ℝ u v

/-- Raw centered data error covariance represented as a self-map `Sigma`. -/
def FiniteNoiseCovariance {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (e : Ω → Y) (Sigma : Y →ₗ[ℝ] Y) : Prop :=
  ∀ u v : Y,
    icoExpectation p (fun ω =>
      inner ℝ u (e ω) * inner ℝ v (e ω)) =
      inner ℝ u (Sigma v)

def FiniteCenteredNoise {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (e : Ω → Y) : Prop :=
  ∀ u : Y, icoExpectation p (fun ω => inner ℝ u (e ω)) = 0

/-- The source's `L Sigma Lᵀ = I` converts the raw covariance to identity
covariance for the actual whitened random vector. -/
theorem finite_noise_whitening
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (e : Ω → Y)
    (Sigma L : Y →ₗ[ℝ] Y)
    (hcov : FiniteNoiseCovariance p e Sigma)
    (hwhiten : L.comp (Sigma.comp L.adjoint) = LinearMap.id) :
    FiniteWhiteNoise p (fun ω => L (e ω)) := by
  intro u v
  simp_rw [← LinearMap.adjoint_inner_left L]
  rw [hcov (L.adjoint u) (L.adjoint v)]
  rw [LinearMap.adjoint_inner_left L]
  have h := congrFun (congrArg DFunLike.coe hwhiten) v
  simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h ▸ rfl

theorem finite_centered_linear_image
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (e : Ω → Y)
    (hcenter : FiniteCenteredNoise p e)
    (T : Y →ₗ[ℝ] E) :
    ∀ u : E,
      icoExpectation p (fun ω => inner ℝ u (T (e ω))) = 0 := by
  intro u
  simp_rw [← LinearMap.adjoint_inner_left T]
  exact hcenter (T.adjoint u)

theorem finite_white_noise_linear_image
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (ξ : Ω → Y)
    (hwhite : FiniteWhiteNoise p ξ)
    (T : Y →ₗ[ℝ] E) (u v : E) :
    icoExpectation p (fun ω =>
      inner ℝ u (T (ξ ω)) * inner ℝ v (T (ξ ω))) =
      inner ℝ (T.adjoint u) (T.adjoint v) := by
  simp_rw [← LinearMap.adjoint_inner_left T]
  exact hwhite (T.adjoint u) (T.adjoint v)

/-- With `PA=A` and `Pᵀ=P`, the covariance operator of the profiled
least-squares inverse is the inverse normal operator. -/
theorem profile_projected_covariance_operator
    (A : E →ₗ[ℝ] Y) (hA : Function.Injective A)
    (P : Y →ₗ[ℝ] Y)
    (hPsym : P.adjoint = P)
    (hPA : P.comp A = A) :
    ((profilePseudoInverse A hA).comp P).comp
      (((profilePseudoInverse A hA).comp P).adjoint) =
      profileNormalInverse A hA := by
  ext v
  have hfix (x : E) : P (A x) = A x :=
    congrFun (congrArg DFunLike.coe hPA) x
  simp only [LinearMap.comp_apply, LinearMap.adjoint_comp,
    hPsym, profile_pseudoinverse_adjoint]
  rw [hfix, hfix]
  exact profile_pseudoinverse_left_inverse A hA
    (profileNormalInverse A hA v)

/-- The source's covariance `(AᵀA)⁻¹` in coordinate-free form. For a
Frobenius-orthonormal five-coordinate frame it is the printed matrix. -/
theorem profile_projected_white_covariance
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (ξ : Ω → Y)
    (hwhite : FiniteWhiteNoise p ξ)
    (A : E →ₗ[ℝ] Y) (hA : Function.Injective A)
    (P : Y →ₗ[ℝ] Y)
    (hPsym : P.adjoint = P)
    (hPA : P.comp A = A)
    (u v : E) :
    icoExpectation p (fun ω =>
      inner ℝ u (profilePseudoInverse A hA (P (ξ ω))) *
      inner ℝ v (profilePseudoInverse A hA (P (ξ ω)))) =
      inner ℝ u (profileNormalInverse A hA v) := by
  let T := (profilePseudoInverse A hA).comp P
  change icoExpectation p (fun ω =>
    inner ℝ u (T (ξ ω)) * inner ℝ v (T (ξ ω))) = _
  rw [finite_white_noise_linear_image p ξ hwhite T u v]
  rw [LinearMap.adjoint_inner_left T (T.adjoint v) u]
  change inner ℝ u ((T.comp T.adjoint) v) = _
  rw [profile_projected_covariance_operator A hA P hPsym hPA]

/-- The covariance formula for the *source's actual* nuisance projector and
projected design, given identity covariance of the whitened error. -/
theorem orthogonal_profile_white_covariance
    {Ω Θ : Type*} [Fintype Ω]
    [AddCommGroup Θ] [Module ℝ Θ]
    (p : Ω → ℝ) (ξ : Ω → Y)
    (hwhite : FiniteWhiteNoise p ξ)
    (D : E →ₗ[ℝ] Y) (B : Θ →ₗ[ℝ] Y)
    (L : Y ≃ₗ[ℝ] Y)
    (hA : Function.Injective
      ((nuisanceOrthogonalResidual (L.toLinearMap.comp B)).comp
        (L.toLinearMap.comp D)))
    (u v : E) :
    let P := nuisanceOrthogonalResidual (L.toLinearMap.comp B)
    let A := P.comp (L.toLinearMap.comp D)
    icoExpectation p (fun ω =>
      inner ℝ u (profilePseudoInverse A hA (P (ξ ω))) *
      inner ℝ v (profilePseudoInverse A hA (P (ξ ω)))) =
      inner ℝ u (profileNormalInverse A hA v) := by
  dsimp
  let Bwhite := L.toLinearMap.comp B
  let P := nuisanceOrthogonalResidual Bwhite
  let A := P.comp (L.toLinearMap.comp D)
  have hPsym : P.adjoint = P := by
    apply LinearMap.IsSymmetric.adjoint_eq
    intro x y
    exact nuisance_orthogonal_residual_self_adjoint Bwhite x y
  have hPA : P.comp A = A := by
    ext x
    change P (P (L (D x))) = P (L (D x))
    have h := nuisance_orthogonal_residual_idempotent Bwhite
    exact congrFun (congrArg DFunLike.coe h) (L (D x))
  exact profile_projected_white_covariance p ξ hwhite
    A hA P hPsym hPA u v

/-- Centered profiled estimator covariance under the manuscript's raw
measurement covariance and exact whitening equation. The first conjunct
ensures that the second moment in the second conjunct is truly a covariance. -/
theorem orthogonal_profile_raw_covariance
    {Ω Θ : Type*} [Fintype Ω]
    [AddCommGroup Θ] [Module ℝ Θ]
    (p : Ω → ℝ) (e : Ω → Y)
    (Sigma : Y →ₗ[ℝ] Y)
    (hcenter : FiniteCenteredNoise p e)
    (hcov : FiniteNoiseCovariance p e Sigma)
    (D : E →ₗ[ℝ] Y) (B : Θ →ₗ[ℝ] Y)
    (L : Y ≃ₗ[ℝ] Y)
    (hwhiten : L.toLinearMap.comp
      (Sigma.comp L.toLinearMap.adjoint) = LinearMap.id)
    (hA : Function.Injective
      ((nuisanceOrthogonalResidual (L.toLinearMap.comp B)).comp
        (L.toLinearMap.comp D))) :
    let P := nuisanceOrthogonalResidual (L.toLinearMap.comp B)
    let A := P.comp (L.toLinearMap.comp D)
    (∀ u : E,
      icoExpectation p (fun ω =>
        inner ℝ u (profilePseudoInverse A hA (P (L (e ω))))) = 0) ∧
    (∀ u v : E,
      icoExpectation p (fun ω =>
        inner ℝ u (profilePseudoInverse A hA (P (L (e ω)))) *
        inner ℝ v (profilePseudoInverse A hA (P (L (e ω))))) =
        inner ℝ u (profileNormalInverse A hA v)) := by
  dsimp
  constructor
  · intro u
    let P := nuisanceOrthogonalResidual (L.toLinearMap.comp B)
    let A := P.comp (L.toLinearMap.comp D)
    let T := (profilePseudoInverse A hA).comp (P.comp L.toLinearMap)
    change icoExpectation p (fun ω => inner ℝ u (T (e ω))) = 0
    exact finite_centered_linear_image p e hcenter T u
  · intro u v
    exact orthogonal_profile_white_covariance p
      (fun ω => L (e ω))
      (finite_noise_whitening p e Sigma L.toLinearMap hcov hwhiten)
      D B L hA u v

end Continuance.OrbitalQuadrupole
