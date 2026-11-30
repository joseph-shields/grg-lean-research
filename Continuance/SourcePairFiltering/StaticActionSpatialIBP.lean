import Continuance.SourcePairFiltering.StaticActionVariation
import Continuance.SourcePairFiltering.GreenWeakClassical
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# PUB04 compact-test spatial integration by parts

This module supplies the scalar directional boundary identity needed to close
the static action's first variation with compactly supported spatial tests.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory
noncomputable section

private abbrev Spatial3 := EuclideanSpace ℝ (Fin 3)

/-- One spatial integration by parts, with the boundary term killed by the
compact support of the test function. -/
theorem static_scalar_directional_ibp
    (h : TestFunction (⊤ : TopologicalSpace.Opens Spatial3) ℝ ⊤)
    (u : Spatial3 → ℝ) (hu : ContDiff ℝ 2 u) (v : Spatial3) :
    (∫ x : Spatial3,
      fderiv ℝ (h : Spatial3 → ℝ) x v * fderiv ℝ u x v) =
    -(∫ x : Spatial3,
      h x * fderiv ℝ (fun y => fderiv ℝ u y v) x v) := by
  let u₁ : Spatial3 → ℝ := fun x => fderiv ℝ u x v
  have hu₁ : ContDiff ℝ 1 u₁ :=
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hh₁ : Continuous (fun x : Spatial3 =>
      fderiv ℝ (h : Spatial3 → ℝ) x v) :=
    ((h.contDiff.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  have hu₂ : Continuous (fun x : Spatial3 => fderiv ℝ u₁ x v) :=
    ((hu₁.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
  have hsupp : HasCompactSupport (fun x : Spatial3 =>
      fderiv ℝ (h : Spatial3 → ℝ) x v) :=
    h.hasCompactSupport.fderiv_apply ℝ v
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := (h : Spatial3 → ℝ)) (g := u₁) (v := v) (μ := volume)
      ((hh₁.mul hu₁.continuous).integrable_of_hasCompactSupport
        hsupp.mul_right)
      ((h.continuous.mul hu₂).integrable_of_hasCompactSupport
        h.hasCompactSupport.mul_right)
      ((h.continuous.mul hu₁.continuous).integrable_of_hasCompactSupport
        h.hasCompactSupport.mul_right)
      (fun x _ => h.contDiff.differentiable (by simp) x)
      (fun x _ => hu₁.differentiable (by simp) x)
  change (∫ x : Spatial3, h x * fderiv ℝ u₁ x v) =
    -(∫ x : Spatial3, fderiv ℝ (h : Spatial3 → ℝ) x v * u₁ x) at hparts
  rw [hparts]
  simp [u₁]

private theorem derivative_product_integrable
    (h : TestFunction (⊤ : TopologicalSpace.Opens Spatial3) ℝ ⊤)
    (u : Spatial3 → ℝ) (hu : ContDiff ℝ 2 u) (v : Spatial3) :
    Integrable (fun x : Spatial3 =>
      fderiv ℝ (h : Spatial3 → ℝ) x v * fderiv ℝ u x v) volume := by
  have hh₁ : Continuous (fun x : Spatial3 =>
      fderiv ℝ (h : Spatial3 → ℝ) x v) :=
    ((h.contDiff.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  have hu₁ : Continuous (fun x : Spatial3 => fderiv ℝ u x v) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous
  exact (hh₁.mul hu₁).integrable_of_hasCompactSupport
    (h.hasCompactSupport.fderiv_apply ℝ v).mul_right

private theorem second_product_integrable
    (h : TestFunction (⊤ : TopologicalSpace.Opens Spatial3) ℝ ⊤)
    (u : Spatial3 → ℝ) (hu : ContDiff ℝ 2 u) (v : Spatial3) :
    Integrable (fun x : Spatial3 => h x *
      fderiv ℝ (fun y => fderiv ℝ u y v) x v) volume := by
  have hu₁ : ContDiff ℝ 1 (fun x : Spatial3 => fderiv ℝ u x v) :=
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hu₂ : Continuous (fun x : Spatial3 =>
      fderiv ℝ (fun y => fderiv ℝ u y v) x v) :=
    ((hu₁.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
  exact (h.continuous.mul hu₂).integrable_of_hasCompactSupport
    h.hasCompactSupport.mul_right

/-- Componentwise matrix integration by parts in any fixed spatial direction. -/
theorem static_matrix_directional_ibp {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ)
    (h : Fin n → TestFunction (⊤ : TopologicalSpace.Opens Spatial3) ℝ ⊤)
    (phi : Fin n → Spatial3 → ℝ)
    (hphi : ∀ j, ContDiff ℝ 2 (phi j)) (v : Spatial3) :
    (∫ x : Spatial3,
      ∑ i : Fin n, ∑ j : Fin n,
        Z i j * fderiv ℝ (h i : Spatial3 → ℝ) x v *
          fderiv ℝ (phi j) x v) =
    -(∫ x : Spatial3,
      ∑ i : Fin n, ∑ j : Fin n,
        Z i j * (h i x) *
          fderiv ℝ (fun y => fderiv ℝ (phi j) y v) x v) := by
  let f : Fin n → Fin n → Spatial3 → ℝ := fun i j x =>
    Z i j * fderiv ℝ (h i : Spatial3 → ℝ) x v * fderiv ℝ (phi j) x v
  let g : Fin n → Fin n → Spatial3 → ℝ := fun i j x =>
    Z i j * (h i x) * fderiv ℝ (fun y => fderiv ℝ (phi j) y v) x v
  have hf (i j : Fin n) : Integrable (f i j) volume := by
    simpa only [f, mul_assoc] using
      (derivative_product_integrable (h i) (phi j) (hphi j) v).const_mul (Z i j)
  have hg (i j : Fin n) : Integrable (g i j) volume := by
    simpa only [g, mul_assoc] using
      (second_product_integrable (h i) (phi j) (hphi j) v).const_mul (Z i j)
  have hpair (i j : Fin n) : (∫ x : Spatial3, f i j x) =
      -(∫ x : Spatial3, g i j x) := by
    simp only [f, g, mul_assoc, integral_const_mul]
    rw [static_scalar_directional_ibp (h i) (phi j) (hphi j) v]
    ring
  change (∫ x : Spatial3, ∑ i : Fin n, ∑ j : Fin n, f i j x) =
    -(∫ x : Spatial3, ∑ i : Fin n, ∑ j : Fin n, g i j x)
  simp_rw [integral_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => hf i j))]
  simp_rw [integral_finsetSum Finset.univ (fun j _ => hf _ j)]
  simp_rw [integral_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => hg i j))]
  simp_rw [integral_finsetSum Finset.univ (fun j _ => hg _ j)]
  simp_rw [hpair]
  simp

private abbrev SpatialDirections := Fin (Module.finrank ℝ Spatial3)

private def direction (a : SpatialDirections) : Spatial3 :=
  (stdOrthonormalBasis ℝ Spatial3) a

/-- Actual coordinate derivatives along an orthonormal spatial basis. -/
def staticSpatialGradient {n : ℕ} (phi : Fin n → Spatial3 → ℝ)
    (a : SpatialDirections) (x : Spatial3) : Fin n → ℝ :=
  fun i => fderiv ℝ (phi i) x (direction a)

/-- The Laplacian is the sum of second directional derivatives in that basis. -/
def staticSpatialLaplacian {n : ℕ} (phi : Fin n → Spatial3 → ℝ)
    (x : Spatial3) : Fin n → ℝ :=
  fun i => ∑ a : SpatialDirections,
    fderiv ℝ (fun y => fderiv ℝ (phi i) y (direction a)) x (direction a)

theorem static_spatial_laplacian_eq_laplacian {n : ℕ}
    (phi : Fin n → Spatial3 → ℝ)
    (hphi : ∀ i, ContDiff ℝ 2 (phi i)) (x : Spatial3) (i : Fin n) :
    staticSpatialLaplacian phi x i = Laplacian.laplacian (phi i) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  unfold staticSpatialLaplacian
  apply Finset.sum_congr rfl
  intro a _
  rw [iteratedFDeriv_two_apply]
  have hd : DifferentiableAt ℝ (fderiv ℝ (phi i)) x :=
    ((hphi i).fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num) x
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp [direction]

theorem static_spatial_gradient_variation {n : ℕ}
    (phi : Fin n → Spatial3 → ℝ)
    (hphi : ∀ i, ContDiff ℝ 2 (phi i))
    (h : Fin n → TestFunction (⊤ : TopologicalSpace.Opens Spatial3) ℝ ⊤)
    (t : ℝ) (a : SpatialDirections) (x : Spatial3) :
    staticSpatialGradient (fun i y => phi i y + t * h i y) a x =
      staticSpatialGradient phi a x +
        t • staticSpatialGradient (fun i => (h i : Spatial3 → ℝ)) a x := by
  ext i
  simp only [staticSpatialGradient, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  have hh : DifferentiableAt ℝ (h i : Spatial3 → ℝ) x :=
    (h i).contDiff.differentiable (by simp) x
  have hpath : (fun y : Spatial3 => phi i y + t * h i y) =
      phi i + (fun y => t * h i y) := by
    funext y
    rfl
  rw [hpath]
  rw [fderiv_add ((hphi i).differentiable (by norm_num) x)
    (hh.const_mul t)]
  rw [fderiv_const_mul hh t]
  simp

/-- The compactly supported test field supplies the boundary condition in
each of the three spatial directions and every internal component. -/
theorem static_spatial_matrix_ibp {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (eta : ℝ)
    (phi : Fin n → Spatial3 → ℝ)
    (hphi : ∀ i, ContDiff ℝ 2 (phi i))
    (h : Fin n → TestFunction (⊤ : TopologicalSpace.Opens Spatial3) ℝ ⊤) :
    (∫ x : Spatial3, staticGradientPairing L eta
      (fun a : SpatialDirections => staticSpatialGradient phi a x)
      (fun a : SpatialDirections => staticSpatialGradient
        (fun i => (h i : Spatial3 → ℝ)) a x)) =
    -(∫ x : Spatial3, staticLaplacianPairing L eta
      (fun i => h i x) (staticSpatialLaplacian phi x)) := by
  let Z := staticKineticMatrix L eta
  let f : SpatialDirections → Fin n → Fin n → Spatial3 → ℝ :=
    fun a i j x => Z i j *
      fderiv ℝ (h i : Spatial3 → ℝ) x (direction a) *
      fderiv ℝ (phi j) x (direction a)
  let g : SpatialDirections → Fin n → Fin n → Spatial3 → ℝ :=
    fun a i j x => Z i j * h i x *
      fderiv ℝ (fun y => fderiv ℝ (phi j) y (direction a)) x (direction a)
  have hf (a : SpatialDirections) (i j : Fin n) : Integrable (f a i j) volume := by
    simpa only [f, mul_assoc] using
      (derivative_product_integrable (h i) (phi j) (hphi j) (direction a)).const_mul
        (Z i j)
  have hg (a : SpatialDirections) (i j : Fin n) : Integrable (g a i j) volume := by
    simpa only [g, mul_assoc] using
      (second_product_integrable (h i) (phi j) (hphi j) (direction a)).const_mul
        (Z i j)
  have hfmat (a : SpatialDirections) : Integrable
      (fun x : Spatial3 => ∑ i : Fin n, ∑ j : Fin n, f a i j x) volume :=
    integrable_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ (fun j _ => hf a i j))
  have hgmat (a : SpatialDirections) : Integrable
      (fun x : Spatial3 => ∑ i : Fin n, ∑ j : Fin n, g a i j x) volume :=
    integrable_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ (fun j _ => hg a i j))
  have hpair (a : SpatialDirections) :
      (∫ x : Spatial3, ∑ i : Fin n, ∑ j : Fin n, f a i j x) =
      -(∫ x : Spatial3, ∑ i : Fin n, ∑ j : Fin n, g a i j x) :=
    static_matrix_directional_ibp Z h phi hphi (direction a)
  calc
    (∫ x : Spatial3, staticGradientPairing L eta
      (fun a : SpatialDirections => staticSpatialGradient phi a x)
      (fun a : SpatialDirections => staticSpatialGradient
        (fun i => (h i : Spatial3 → ℝ)) a x)) =
        ∫ x : Spatial3, ∑ a : SpatialDirections,
          ∑ i : Fin n, ∑ j : Fin n, f a i j x := by
            apply integral_congr_ae
            filter_upwards with x
            simpa only [f, Z, staticSpatialGradient, direction] using
              static_gradient_pairing_components L eta
                (fun a : SpatialDirections => staticSpatialGradient phi a x)
                (fun a : SpatialDirections => staticSpatialGradient
                  (fun i => (h i : Spatial3 → ℝ)) a x)
    _ = ∑ a : SpatialDirections,
          ∫ x : Spatial3, ∑ i : Fin n, ∑ j : Fin n, f a i j x :=
            integral_finsetSum Finset.univ (fun a _ => hfmat a)
    _ = ∑ a : SpatialDirections,
          -(∫ x : Spatial3, ∑ i : Fin n, ∑ j : Fin n, g a i j x) := by
            apply Finset.sum_congr rfl
            intro a _
            exact hpair a
    _ = -(∫ x : Spatial3, ∑ a : SpatialDirections,
          ∑ i : Fin n, ∑ j : Fin n, g a i j x) := by
            rw [integral_finsetSum Finset.univ (fun a _ => hgmat a)]
            rw [← Finset.sum_neg_distrib]
    _ = -(∫ x : Spatial3, staticLaplacianPairing L eta
          (fun i => h i x) (staticSpatialLaplacian phi x)) := by
            congr 1
            apply integral_congr_ae
            filter_upwards with x
            change (∑ a : SpatialDirections, ∑ i : Fin n, ∑ j : Fin n,
              g a i j x) =
              staticLaplacianPairing L eta (fun i => h i x)
                (fun j => ∑ a : SpatialDirections,
                  fderiv ℝ (fun y => fderiv ℝ (phi j) y (direction a)) x
                    (direction a))
            simpa only [g, Z, direction] using
              (static_laplacian_pairing_components L eta
                (fun i => h i x)
                (fun a : SpatialDirections => fun j =>
                  fderiv ℝ (fun y => fderiv ℝ (phi j) y (direction a)) x
                    (direction a))).symm

/-- The source functional with genuine spatial derivatives of each field component. -/
def staticSpatialAction {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (eta mass : ℝ) (phi j : Fin n → Spatial3 → ℝ) : ℝ :=
  staticAction L eta mass (fun x i => phi i x) (fun x i => j i x)
    (fun a x => staticSpatialGradient phi a x)

theorem static_spatial_action_variation_path {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (eta mass : ℝ)
    (phi j : Fin n → Spatial3 → ℝ)
    (hphi : ∀ i, ContDiff ℝ 2 (phi i))
    (h : Fin n → TestFunction (⊤ : TopologicalSpace.Opens Spatial3) ℝ ⊤)
    (t : ℝ) :
    staticSpatialAction L eta mass
      (fun i y => phi i y + t * h i y) j =
    staticAction L eta mass
      (fun x => (fun i => phi i x) + t • (fun i => h i x))
      (fun x i => j i x)
      (fun a x => staticSpatialGradient phi a x +
        t • staticSpatialGradient (fun i => (h i : Spatial3 → ℝ)) a x) := by
  unfold staticSpatialAction
  congr 1
  funext a x
  exact static_spatial_gradient_variation phi hphi h t a x

/-- The first derivative of the actual spatial action is the weak pairing
with `-Z ΔΦ + mass² L Φ - j`, using compactly supported field variations. -/
theorem static_spatial_action_deriv_eq_field_residual {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (hL : L.transpose = L)
    (eta mass : ℝ) (phi j : Fin n → Spatial3 → ℝ)
    (hphi : ∀ i, ContDiff ℝ 2 (phi i))
    (h : Fin n → TestFunction (⊤ : TopologicalSpace.Opens Spatial3) ℝ ⊤)
    (hbase : Integrable (fun x : Spatial3 =>
      staticEnergyDensity L eta mass (fun i => phi i x) (fun i => j i x)
        (fun a : SpatialDirections => staticSpatialGradient phi a x)))
    (hfirst : Integrable (fun x : Spatial3 =>
      staticFirstVariationDensity L eta mass
        (fun i => phi i x) (fun i => j i x) (fun i => h i x)
        (fun a : SpatialDirections => staticSpatialGradient phi a x)
        (fun a : SpatialDirections => staticSpatialGradient
          (fun i => (h i : Spatial3 → ℝ)) a x)))
    (hsecond : Integrable (fun x : Spatial3 =>
      staticSecondVariationDensity L eta mass (fun i => h i x)
        (fun a : SpatialDirections => staticSpatialGradient
          (fun i => (h i : Spatial3 → ℝ)) a x)))
    (hg : Integrable (fun x : Spatial3 =>
      staticGradientPairing L eta
        (fun a : SpatialDirections => staticSpatialGradient phi a x)
        (fun a : SpatialDirections => staticSpatialGradient
          (fun i => (h i : Spatial3 → ℝ)) a x)))
    (hr : Integrable (fun x : Spatial3 =>
      (fun i => h i x) ⬝ᵥ staticFieldResidual L eta mass
        (fun i => phi i x) (staticSpatialLaplacian phi x)
        (fun i => j i x)))
    (hk : Integrable (fun x : Spatial3 =>
      staticLaplacianPairing L eta (fun i => h i x)
        (staticSpatialLaplacian phi x))) :
    deriv (fun t : ℝ => staticSpatialAction L eta mass
      (fun i y => phi i y + t * h i y) j) 0 =
    ∫ x : Spatial3, (fun i => h i x) ⬝ᵥ
      staticFieldResidual L eta mass
        (fun i => phi i x) (staticSpatialLaplacian phi x)
        (fun i => j i x) := by
  have hpath : (fun t : ℝ => staticSpatialAction L eta mass
      (fun i y => phi i y + t * h i y) j) =
      (fun t : ℝ => staticAction L eta mass
        (fun x => (fun i => phi i x) + t • (fun i => h i x))
        (fun x i => j i x)
        (fun a x => staticSpatialGradient phi a x +
          t • staticSpatialGradient (fun i => (h i : Spatial3 → ℝ)) a x)) := by
    funext t
    exact static_spatial_action_variation_path L eta mass phi j hphi h t
  rw [hpath]
  exact static_action_deriv_eq_weak_residual L hL eta mass
    (fun x i => phi i x) (fun x i => j i x) (fun x i => h i x)
    (staticSpatialLaplacian phi)
    (fun a x => staticSpatialGradient phi a x)
    (fun a x => staticSpatialGradient (fun i => (h i : Spatial3 → ℝ)) a x)
    hbase hfirst hsecond hg hr hk
    (static_spatial_matrix_ibp L eta phi hphi h)

/-- Componentwise fundamental lemma for the finite internal field. -/
theorem static_weak_zero_vector_pointwise {n : ℕ}
    (F : Spatial3 → Fin n → ℝ)
    (hF : ∀ i, Continuous (fun x => F x i))
    (hweak : ∀ h : Fin n →
      TestFunction (⊤ : TopologicalSpace.Opens Spatial3) ℝ ⊤,
      (∫ x : Spatial3, (fun i => h i x) ⬝ᵥ F x) = 0) :
    ∀ x, F x = 0 := by
  intro x
  funext i
  have hi : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens Spatial3) ℝ ⊤,
      (∫ y : Spatial3, ψ y * F y i) = 0 := by
    intro ψ
    let h : Fin n → TestFunction (⊤ : TopologicalSpace.Opens Spatial3) ℝ ⊤ :=
      fun j => if j = i then ψ else 0
    have hw := hweak h
    have hpoint (y : Spatial3) : (fun j => h j y) ⬝ᵥ F y = ψ y * F y i := by
      change (∑ j : Fin n, (if j = i then ψ else 0) y * F y j) = _
      calc
        (∑ j : Fin n, (if j = i then ψ else 0) y * F y j) =
            ∑ j : Fin n, if j = i then ψ y * F y j else 0 := by
              apply Finset.sum_congr rfl
              intro j _
              by_cases hj : j = i <;> simp [hj]
        _ = ψ y * F y i := by simp
    simpa only [hpoint] using hw
  exact weak_zero_continuous_pointwise (fun y => F y i) (hF i) hi x

/-- Analytic admission for one compactly supported variation. These finite
integrability conditions make the full-space action and its first derivative
well defined; compact support supplies the boundary cancellation. -/
structure StaticSpatialVariationAdmissible {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (eta mass : ℝ)
    (phi j : Fin n → Spatial3 → ℝ)
    (h : Fin n → TestFunction (⊤ : TopologicalSpace.Opens Spatial3) ℝ ⊤) : Prop where
  base : Integrable (fun x : Spatial3 =>
    staticEnergyDensity L eta mass (fun i => phi i x) (fun i => j i x)
      (fun a : SpatialDirections => staticSpatialGradient phi a x))
  first : Integrable (fun x : Spatial3 =>
    staticFirstVariationDensity L eta mass
      (fun i => phi i x) (fun i => j i x) (fun i => h i x)
      (fun a : SpatialDirections => staticSpatialGradient phi a x)
      (fun a : SpatialDirections => staticSpatialGradient
        (fun i => (h i : Spatial3 → ℝ)) a x))
  second : Integrable (fun x : Spatial3 =>
    staticSecondVariationDensity L eta mass (fun i => h i x)
      (fun a : SpatialDirections => staticSpatialGradient
        (fun i => (h i : Spatial3 → ℝ)) a x))
  gradient : Integrable (fun x : Spatial3 =>
    staticGradientPairing L eta
      (fun a : SpatialDirections => staticSpatialGradient phi a x)
      (fun a : SpatialDirections => staticSpatialGradient
        (fun i => (h i : Spatial3 → ℝ)) a x))
  residual : Integrable (fun x : Spatial3 =>
    (fun i => h i x) ⬝ᵥ staticFieldResidual L eta mass
      (fun i => phi i x) (staticSpatialLaplacian phi x)
      (fun i => j i x))
  laplacian : Integrable (fun x : Spatial3 =>
    staticLaplacianPairing L eta (fun i => h i x)
      (staticSpatialLaplacian phi x))

/-- Stationarity against every admitted compact test is equivalent to the
weak Euler-Lagrange equation for the displayed static field operator. -/
theorem static_stationary_iff_weak_equation {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (hL : L.transpose = L)
    (eta mass : ℝ) (phi j : Fin n → Spatial3 → ℝ)
    (hphi : ∀ i, ContDiff ℝ 2 (phi i))
    (hadm : ∀ h : Fin n →
      TestFunction (⊤ : TopologicalSpace.Opens Spatial3) ℝ ⊤,
      StaticSpatialVariationAdmissible L eta mass phi j h) :
    (∀ h : Fin n → TestFunction (⊤ : TopologicalSpace.Opens Spatial3) ℝ ⊤,
      deriv (fun t : ℝ => staticSpatialAction L eta mass
        (fun i y => phi i y + t * h i y) j) 0 = 0) ↔
    (∀ h : Fin n → TestFunction (⊤ : TopologicalSpace.Opens Spatial3) ℝ ⊤,
      (∫ x : Spatial3, (fun i => h i x) ⬝ᵥ
        staticFieldResidual L eta mass
          (fun i => phi i x) (staticSpatialLaplacian phi x)
          (fun i => j i x)) = 0) := by
  constructor <;> intro hall h
  · rw [← static_spatial_action_deriv_eq_field_residual L hL eta mass
      phi j hphi h (hadm h).base (hadm h).first (hadm h).second
      (hadm h).gradient (hadm h).residual (hadm h).laplacian]
    exact hall h
  · rw [static_spatial_action_deriv_eq_field_residual L hL eta mass
      phi j hphi h (hadm h).base (hadm h).first (hadm h).second
      (hadm h).gradient (hadm h).residual (hadm h).laplacian]
    exact hall h

/-- For a continuous residual (for example a smooth source), stationarity
against all compact tests forces the printed equation at every point. -/
theorem static_stationary_implies_pointwise_field_equation {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (hL : L.transpose = L)
    (eta mass : ℝ) (phi j : Fin n → Spatial3 → ℝ)
    (hphi : ∀ i, ContDiff ℝ 2 (phi i))
    (hadm : ∀ h : Fin n →
      TestFunction (⊤ : TopologicalSpace.Opens Spatial3) ℝ ⊤,
      StaticSpatialVariationAdmissible L eta mass phi j h)
    (hresid : ∀ i, Continuous (fun x =>
      staticFieldResidual L eta mass
        (fun k => phi k x) (staticSpatialLaplacian phi x)
        (fun k => j k x) i))
    (hstationary : ∀ h : Fin n →
      TestFunction (⊤ : TopologicalSpace.Opens Spatial3) ℝ ⊤,
      deriv (fun t : ℝ => staticSpatialAction L eta mass
        (fun i y => phi i y + t * h i y) j) 0 = 0) :
    ∀ x, staticFieldResidual L eta mass
      (fun i => phi i x) (staticSpatialLaplacian phi x)
      (fun i => j i x) = 0 := by
  apply static_weak_zero_vector_pointwise _ hresid
  exact (static_stationary_iff_weak_equation L hL eta mass phi j hphi hadm).mp
    hstationary

end
end Continuance.SourcePairFiltering
