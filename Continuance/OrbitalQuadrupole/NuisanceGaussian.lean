import Continuance.OrbitalQuadrupole.NuisanceResidual
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# PUB06 Proposition 7.1: Gaussian residual law

The chi-square law is defined by the sum of squared independent standard
real Gaussian coordinates. The remaining work links it to the orthogonally
projected multivariate Gaussian residual from the source measurement model.
-/

namespace Continuance.OrbitalQuadrupole
open MeasureTheory ProbabilityTheory WithLp

/-- Chi-square law with `d` degrees of freedom: the pushforward of `d`
independent standard real Gaussian coordinates through their square sum. -/
noncomputable def chiSquareLaw (d : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map
    (fun x : Fin d → ℝ => ∑ i, (x i)^2)

/-- The same law is the squared Euclidean norm of a standard Gaussian vector. -/
theorem chi_square_eq_standard_gaussian_norm_sq (d : ℕ) :
    chiSquareLaw d =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun x => ‖x‖^2) := by
  rw [← map_pi_eq_stdGaussian]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  unfold chiSquareLaw
  congr 1
  funext x
  change (∑ i, (x i)^2) =
    ‖(toLp 2 x : EuclideanSpace ℝ (Fin d))‖^2
  rw [EuclideanSpace.real_norm_sq_eq]

/-- An orthogonal projection of a standard Gaussian onto a finite-dimensional
subspace is a standard Gaussian *in that subspace*. -/
theorem standard_gaussian_orthogonal_projection
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (K : Submodule ℝ Y) :
    (stdGaussian Y).map K.orthogonalProjectionOnto = stdGaussian K := by
  apply Measure.ext_of_charFun
  ext t
  calc
    charFun ((stdGaussian Y).map K.orthogonalProjectionOnto) t =
        charFun (stdGaussian Y) (t : Y) := by
          rw [charFun_apply, charFun_apply]
          rw [integral_map (by fun_prop) (by fun_prop)]
          simp
    _ = Complex.exp (-‖(t : Y)‖^2/2) := charFun_stdGaussian _
    _ = Complex.exp (-‖t‖^2/2) := by simp
    _ = charFun (stdGaussian K) t := (charFun_stdGaussian _).symm

/-- On any finite-dimensional real inner-product space, the squared norm of
a standard Gaussian has chi-square law with the space's dimension. -/
theorem standard_gaussian_norm_sq_chi_square
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] :
    (stdGaussian Y).map (fun y => ‖y‖^2) =
      chiSquareLaw (Module.finrank ℝ Y) := by
  let b := stdOrthonormalBasis ℝ Y
  let f : EuclideanSpace ℝ (Fin (Module.finrank ℝ Y)) ≃ₗᵢ[ℝ] Y :=
    (EuclideanSpace.basisFun _ ℝ).equiv b (Equiv.refl _)
  have hmap :
      (stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ Y)))).map f =
        stdGaussian Y := stdGaussian_map f
  rw [← hmap, Measure.map_map (by fun_prop) (by fun_prop)]
  have hfun : ((fun y : Y => ‖y‖^2) ∘ f) =
      (fun x : EuclideanSpace ℝ (Fin (Module.finrank ℝ Y)) => ‖x‖^2) := by
    funext x
    simp [f.norm_map]
  rw [hfun]
  rw [← chi_square_eq_standard_gaussian_norm_sq]

/-- Projecting standard Gaussian data onto a subspace gives a chi-square
squared residual with degrees of freedom equal to that subspace's dimension. -/
theorem projected_standard_gaussian_norm_sq_chi_square
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (K : Submodule ℝ Y) :
    (stdGaussian Y).map (fun y => ‖K.starProjection y‖^2) =
      chiSquareLaw (Module.finrank ℝ K) := by
  calc
    (stdGaussian Y).map (fun y => ‖K.starProjection y‖^2) =
        ((stdGaussian Y).map K.orthogonalProjectionOnto).map
          (fun x : K => ‖x‖^2) := by
            rw [Measure.map_map (by fun_prop) (by fun_prop)]
            congr 1
    _ = (stdGaussian K).map (fun x : K => ‖x‖^2) := by
      rw [standard_gaussian_orthogonal_projection K]
    _ = chiSquareLaw (Module.finrank ℝ K) :=
      standard_gaussian_norm_sq_chi_square

/-- The source's combined fitted residual has chi-square law under standard
Gaussian whitened data, with its exact `2N-rank[LD LB]` degrees of freedom. -/
theorem combined_standard_gaussian_residual_chi_square
    {E Θ : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup Θ] [Module ℝ Θ]
    (N : ℕ)
    (D : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (2*N)))
    (B : Θ →ₗ[ℝ] EuclideanSpace ℝ (Fin (2*N)))
    (L : EuclideanSpace ℝ (Fin (2*N)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (2*N))) :
    let C := combinedWhitenedDesign D B L
    (stdGaussian (EuclideanSpace ℝ (Fin (2*N)))).map
      (fun ξ => ‖nuisanceOrthogonalResidual C ξ‖^2) =
      chiSquareLaw (2*N - Module.finrank ℝ (LinearMap.range C)) := by
  dsimp
  let C := combinedWhitenedDesign D B L
  change (stdGaussian (EuclideanSpace ℝ (Fin (2*N)))).map
      (fun ξ => ‖((LinearMap.range C)ᗮ).starProjection ξ‖^2) =
      chiSquareLaw (2*N - Module.finrank ℝ (LinearMap.range C))
  rw [projected_standard_gaussian_norm_sq_chi_square
    ((LinearMap.range C)ᗮ)]
  have hdim := (LinearMap.range C).finrank_add_finrank_orthogonal
  have hambient : Module.finrank ℝ
      (EuclideanSpace ℝ (Fin (2*N))) = 2*N := by simp
  rw [hambient] at hdim
  congr 1
  omega

/-- The chi-square result for the **measured** data residual. Correct
specification is expressed as the exact standard-Gaussian law of the whitened
error, which is stronger than a covariance identity alone. -/
theorem combined_measured_gaussian_residual_chi_square
    {Ω E Θ : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup Θ] [Module ℝ Θ]
    (N : ℕ)
    (D : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (2*N)))
    (B : Θ →ₗ[ℝ] EuclideanSpace ℝ (Fin (2*N)))
    (L : EuclideanSpace ℝ (Fin (2*N)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (2*N)))
    (μ : Measure Ω) (e : Ω → EuclideanSpace ℝ (Fin (2*N)))
    (he : Measurable e)
    (hwhite : μ.map (fun ω => L (e ω)) =
      stdGaussian (EuclideanSpace ℝ (Fin (2*N))))
    (q : E) (θ : Θ) :
    let C := combinedWhitenedDesign D B L
    let R := nuisanceOrthogonalResidual C
    μ.map (fun ω => ‖R (L (D q + B θ + e ω))‖^2) =
      chiSquareLaw (2*N - Module.finrank ℝ (LinearMap.range C)) := by
  dsimp
  let C := combinedWhitenedDesign D B L
  let R := nuisanceOrthogonalResidual C
  have hfun : (fun ω => ‖R (L (D q + B θ + e ω))‖^2) =
      (fun ω => ‖R (L (e ω))‖^2) := by
    funext ω
    exact congrArg (fun x => ‖x‖^2)
      (combined_fitted_residual_eq_error D B L q θ (e ω))
  rw [hfun]
  have hmap : μ.map (fun ω => ‖R (L (e ω))‖^2) =
      (μ.map (fun ω => L (e ω))).map (fun ξ => ‖R ξ‖^2) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hmap, hwhite]
  exact combined_standard_gaussian_residual_chi_square N D B L

/-- A centered Gaussian with covariance `Sigma` becomes standard Gaussian
under the source's exact whitening equation `L Sigma Lᵀ = I`. -/
theorem raw_gaussian_whitening
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [IsGaussian ν]
    (Sigma L : Y →ₗ[ℝ] Y)
    (hmean : ν[id] = 0)
    (hcov : ∀ u v : Y, covarianceBilin ν u v = inner ℝ u (Sigma v))
    (hwhiten : L.comp (Sigma.comp L.adjoint) = LinearMap.id) :
    ν.map L = stdGaussian Y := by
  let Lc : Y →L[ℝ] Y := L.toContinuousLinearMap
  change ν.map Lc = stdGaussian Y
  apply IsGaussian.ext
  · simp only [id]
    rw [Lc.integral_id_map IsGaussian.integrable_id]
    have hm : (∫ x : Y, x ∂ν) = 0 := by simpa only [id] using hmean
    rw [hm]
    simp [integral_id_stdGaussian]
  · ext u v
    rw [covarianceBilin_map IsGaussian.memLp_two_id Lc u v]
    change covarianceBilin ν (L.adjoint u) (L.adjoint v) = _
    rw [hcov, covarianceBilin_stdGaussian]
    have h := congrFun (congrArg DFunLike.coe hwhiten) v
    change L (Sigma (L.adjoint v)) = v at h
    rw [LinearMap.adjoint_inner_left L]
    rw [h]
    rfl

/-- The full residual-law clause of Proposition 7.1, starting from the
paper's raw zero-mean Gaussian noise, covariance, and whitening equation. -/
theorem combined_measured_raw_gaussian_residual_chi_square
    {Ω E Θ : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup Θ] [Module ℝ Θ]
    (N : ℕ)
    (D : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (2*N)))
    (B : Θ →ₗ[ℝ] EuclideanSpace ℝ (Fin (2*N)))
    (Sigma L : EuclideanSpace ℝ (Fin (2*N)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (2*N)))
    (μ : Measure Ω) (e : Ω → EuclideanSpace ℝ (Fin (2*N)))
    (he : Measurable e)
    [IsGaussian (μ.map e)]
    (hmean : (μ.map e)[id] = 0)
    (hcov : ∀ u v, covarianceBilin (μ.map e) u v = inner ℝ u (Sigma v))
    (hwhiten : L.comp (Sigma.comp L.adjoint) = LinearMap.id)
    (q : E) (θ : Θ) :
    let C := combinedWhitenedDesign D B L
    let R := nuisanceOrthogonalResidual C
    μ.map (fun ω => ‖R (L (D q + B θ + e ω))‖^2) =
      chiSquareLaw (2*N - Module.finrank ℝ (LinearMap.range C)) := by
  apply combined_measured_gaussian_residual_chi_square N D B L μ e he
  calc
    μ.map (fun ω => L (e ω)) = (μ.map e).map L := by
      rw [Measure.map_map (by fun_prop : Measurable L) he]
      rfl
    _ = stdGaussian _ :=
      raw_gaussian_whitening (μ.map e) Sigma L hmean hcov hwhiten

end Continuance.OrbitalQuadrupole
