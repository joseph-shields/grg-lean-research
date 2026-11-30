import Mathlib

/-!
# PUB04 static quadratic action: algebraic first variation

The manuscript's spatial integral has a quadratic density. This file checks
its first variation for arbitrary finite internal dimension and the actual
kinetic matrix `I + η L`. Integration by parts and boundary conditions are
not hidden in the algebraic statement.
-/

namespace Continuance.SourcePairFiltering

open Matrix
open MeasureTheory
variable {spatial : ℕ}
noncomputable section

private abbrev FieldVec (n : ℕ) := Fin n → ℝ
private abbrev FieldMat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The exact kinetic matrix printed in the source. -/
def staticKineticMatrix {n : ℕ} (L : FieldMat n) (eta : ℝ) : FieldMat n :=
  1 + eta • L

theorem staticKineticMatrix_symm {n : ℕ} (L : FieldMat n) (eta : ℝ)
    (hL : L.transpose = L) :
    (staticKineticMatrix L eta).transpose = staticKineticMatrix L eta := by
  simp [staticKineticMatrix, hL]

private def quad {n : ℕ} (M : FieldMat n) (v : FieldVec n) : ℝ :=
  v ⬝ᵥ (M *ᵥ v)

private theorem quad_path {n : ℕ} (M : FieldMat n)
    (hM : M.transpose = M) (v w : FieldVec n) (t : ℝ) :
    quad M (v + t • w) =
      quad M v + 2 * t * (w ⬝ᵥ (M *ᵥ v)) + t ^ 2 * quad M w := by
  have hcomm : v ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ (M *ᵥ v) :=
    (show M.IsSymm from hM).dotProduct_mulVec_comm
  simp only [quad, Matrix.mulVec_add, Matrix.mulVec_smul,
    add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  rw [hcomm]
  ring

/-- The integrand inside one half of the paper's static functional. -/
def staticEnergyDensity {n : ℕ} (L : FieldMat n) (eta mu : ℝ)
    (phi j : FieldVec n) (grad : Fin spatial → FieldVec n) : ℝ :=
  (1 / 2 : ℝ) *
    ((∑ a : Fin spatial, quad (staticKineticMatrix L eta) (grad a)) +
      mu ^ 2 * quad L phi - 2 * (j ⬝ᵥ phi))

/-- Pointwise coefficient of a field variation and its three spatial gradients. -/
def staticFirstVariationDensity {n : ℕ} (L : FieldMat n) (eta mu : ℝ)
    (phi j h : FieldVec n) (grad dgrad : Fin spatial → FieldVec n) : ℝ :=
  (∑ a : Fin spatial, dgrad a ⬝ᵥ
      (staticKineticMatrix L eta *ᵥ grad a)) +
    mu ^ 2 * (h ⬝ᵥ (L *ᵥ phi)) - j ⬝ᵥ h

/-- Pointwise second-order coefficient, independent of the base field. -/
def staticSecondVariationDensity {n : ℕ} (L : FieldMat n) (eta mu : ℝ)
    (h : FieldVec n) (dgrad : Fin spatial → FieldVec n) : ℝ :=
  (∑ a : Fin spatial, quad (staticKineticMatrix L eta) (dgrad a)) +
    mu ^ 2 * quad L h

theorem static_energy_density_expansion {n : ℕ} (L : FieldMat n)
    (hL : L.transpose = L) (eta mu t : ℝ)
    (phi j h : FieldVec n) (grad dgrad : Fin spatial → FieldVec n) :
    staticEnergyDensity L eta mu (phi + t • h) j
      (fun a => grad a + t • dgrad a) =
    staticEnergyDensity L eta mu phi j grad +
      t * staticFirstVariationDensity L eta mu phi j h grad dgrad +
      t ^ 2 / 2 * staticSecondVariationDensity L eta mu h dgrad := by
  have hZ := staticKineticMatrix_symm L eta hL
  have hsum :
      (∑ a : Fin spatial, quad (staticKineticMatrix L eta)
        (grad a + t • dgrad a)) =
        (∑ a : Fin spatial, quad (staticKineticMatrix L eta) (grad a)) +
          2 * t * (∑ a : Fin spatial,
            dgrad a ⬝ᵥ (staticKineticMatrix L eta *ᵥ grad a)) +
          t ^ 2 * (∑ a : Fin spatial,
            quad (staticKineticMatrix L eta) (dgrad a)) := by
    simp_rw [quad_path _ hZ]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [staticEnergyDensity, staticFirstVariationDensity,
    staticSecondVariationDensity, hsum, quad_path L hL,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

theorem static_energy_density_first_derivative {n : ℕ} (L : FieldMat n)
    (hL : L.transpose = L) (eta mu : ℝ)
    (phi j h : FieldVec n) (grad dgrad : Fin spatial → FieldVec n) :
    HasDerivAt
      (fun t : ℝ => staticEnergyDensity L eta mu (phi + t • h) j
        (fun a => grad a + t • dgrad a))
      (staticFirstVariationDensity L eta mu phi j h grad dgrad) 0 := by
  have hfun : (fun t : ℝ => staticEnergyDensity L eta mu (phi + t • h) j
      (fun a => grad a + t • dgrad a)) =
      (fun t : ℝ => staticEnergyDensity L eta mu phi j grad +
        t * staticFirstVariationDensity L eta mu phi j h grad dgrad +
        t ^ 2 / 2 * staticSecondVariationDensity L eta mu h dgrad) := by
    funext t
    exact static_energy_density_expansion L hL eta mu t phi j h grad dgrad
  rw [hfun]
  convert
    (hasDerivAt_const (0 : ℝ) (staticEnergyDensity L eta mu phi j grad)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const
        (staticFirstVariationDensity L eta mu phi j h grad dgrad) |>.add
        (((hasDerivAt_id (0 : ℝ)).pow 2).div_const 2 |>.mul_const
          (staticSecondVariationDensity L eta mu h dgrad))) using 1
  · ext t
    dsimp
    ring
  · simp

/-- The spatial integral of the manuscript's density for supplied gradient data. -/
def staticAction {X : Type*} [MeasureSpace X] {n : ℕ}
    (L : FieldMat n) (eta mass : ℝ) (phi j : X → FieldVec n)
    (grad : Fin spatial → X → FieldVec n) : ℝ :=
  ∫ x, staticEnergyDensity L eta mass (phi x) (j x) (fun a => grad a x)

theorem static_action_expansion {X : Type*} [MeasureSpace X] {n : ℕ}
    (L : FieldMat n) (hL : L.transpose = L) (eta mass t : ℝ)
    (phi j h : X → FieldVec n) (grad dgrad : Fin spatial → X → FieldVec n)
    (hbase : Integrable (fun x =>
      staticEnergyDensity L eta mass (phi x) (j x) (fun a => grad a x)))
    (hfirst : Integrable (fun x =>
      staticFirstVariationDensity L eta mass (phi x) (j x) (h x)
        (fun a => grad a x) (fun a => dgrad a x)))
    (hsecond : Integrable (fun x =>
      staticSecondVariationDensity L eta mass (h x) (fun a => dgrad a x))) :
    staticAction L eta mass (fun x => phi x + t • h x) j
      (fun a x => grad a x + t • dgrad a x) =
    staticAction L eta mass phi j grad +
      t * (∫ x, staticFirstVariationDensity L eta mass
        (phi x) (j x) (h x) (fun a => grad a x) (fun a => dgrad a x)) +
      t ^ 2 / 2 * (∫ x, staticSecondVariationDensity L eta mass
        (h x) (fun a => dgrad a x)) := by
  unfold staticAction
  have hpoint (x : X) := static_energy_density_expansion L hL eta mass t
    (phi x) (j x) (h x) (fun a => grad a x) (fun a => dgrad a x)
  simp_rw [hpoint]
  rw [integral_add, integral_add]
  · simp only [integral_const_mul]
  · exact hbase
  · exact hfirst.const_mul t
  · exact hbase.add (hfirst.const_mul t)
  · exact hsecond.const_mul (t ^ 2 / 2)

theorem static_action_first_derivative {X : Type*} [MeasureSpace X] {n : ℕ}
    (L : FieldMat n) (hL : L.transpose = L) (eta mass : ℝ)
    (phi j h : X → FieldVec n) (grad dgrad : Fin spatial → X → FieldVec n)
    (hbase : Integrable (fun x =>
      staticEnergyDensity L eta mass (phi x) (j x) (fun a => grad a x)))
    (hfirst : Integrable (fun x =>
      staticFirstVariationDensity L eta mass (phi x) (j x) (h x)
        (fun a => grad a x) (fun a => dgrad a x)))
    (hsecond : Integrable (fun x =>
      staticSecondVariationDensity L eta mass (h x) (fun a => dgrad a x))) :
    HasDerivAt
      (fun t : ℝ => staticAction L eta mass
        (fun x => phi x + t • h x) j
        (fun a x => grad a x + t • dgrad a x))
      (∫ x, staticFirstVariationDensity L eta mass
        (phi x) (j x) (h x) (fun a => grad a x) (fun a => dgrad a x)) 0 := by
  have hfun : (fun t : ℝ => staticAction L eta mass
      (fun x => phi x + t • h x) j
      (fun a x => grad a x + t • dgrad a x)) =
      (fun t : ℝ => staticAction L eta mass phi j grad +
        t * (∫ x, staticFirstVariationDensity L eta mass
          (phi x) (j x) (h x) (fun a => grad a x) (fun a => dgrad a x)) +
        t ^ 2 / 2 * (∫ x, staticSecondVariationDensity L eta mass
          (h x) (fun a => dgrad a x))) := by
    funext t
    exact static_action_expansion L hL eta mass t phi j h grad dgrad
      hbase hfirst hsecond
  rw [hfun]
  convert
    (hasDerivAt_const (0 : ℝ) (staticAction L eta mass phi j grad)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const
        (∫ x, staticFirstVariationDensity L eta mass
          (phi x) (j x) (h x) (fun a => grad a x) (fun a => dgrad a x)) |>.add
        (((hasDerivAt_id (0 : ℝ)).pow 2).div_const 2 |>.mul_const
          (∫ x, staticSecondVariationDensity L eta mass
            (h x) (fun a => dgrad a x)))) using 1
  · ext t
    dsimp
    ring
  · simp

/-- The operator displayed in the manuscript's static field equation. -/
def staticFieldResidual {n : ℕ} (L : FieldMat n) (eta mass : ℝ)
    (phi lap j : FieldVec n) : FieldVec n :=
  -(staticKineticMatrix L eta *ᵥ lap) +
    mass ^ 2 • (L *ᵥ phi) - j

theorem static_residual_pairing {n : ℕ} (L : FieldMat n) (eta mass : ℝ)
    (phi lap j h : FieldVec n) :
    h ⬝ᵥ staticFieldResidual L eta mass phi lap j =
      -(h ⬝ᵥ (staticKineticMatrix L eta *ᵥ lap)) +
        mass ^ 2 * (h ⬝ᵥ (L *ᵥ phi)) - j ⬝ᵥ h := by
  simp [staticFieldResidual, dotProduct_add, dotProduct_sub,
    dotProduct_smul, dotProduct_comm h j, smul_eq_mul]

/-- Gradient term of the first variation, before integration by parts. -/
def staticGradientPairing {n : ℕ} (L : FieldMat n) (eta : ℝ)
    (grad dgrad : Fin spatial → FieldVec n) : ℝ :=
  ∑ a : Fin spatial, dgrad a ⬝ᵥ (staticKineticMatrix L eta *ᵥ grad a)

theorem static_gradient_pairing_components {n : ℕ}
    (L : FieldMat n) (eta : ℝ)
    (grad dgrad : Fin spatial → FieldVec n) :
    staticGradientPairing L eta grad dgrad =
      ∑ a : Fin spatial, ∑ i : Fin n, ∑ j : Fin n,
        staticKineticMatrix L eta i j * dgrad a i * grad a j := by
  unfold staticGradientPairing
  apply Finset.sum_congr rfl
  intro a _
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The term paired with the spatial Laplacian in the field equation. -/
def staticLaplacianPairing {n : ℕ} (L : FieldMat n) (eta : ℝ)
    (h lap : FieldVec n) : ℝ :=
  h ⬝ᵥ (staticKineticMatrix L eta *ᵥ lap)

theorem static_laplacian_pairing_components {n : ℕ}
    (L : FieldMat n) (eta : ℝ) (h : FieldVec n)
    (second : Fin spatial → FieldVec n) :
    staticLaplacianPairing L eta h (fun j => ∑ a : Fin spatial, second a j) =
      ∑ a : Fin spatial, ∑ i : Fin n, ∑ j : Fin n,
        staticKineticMatrix L eta i j * h i * second a j := by
  simp only [staticLaplacianPairing, dotProduct, Matrix.mulVec,
    Finset.mul_sum]
  calc
    (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin spatial,
        h i * (staticKineticMatrix L eta i j * second a j)) =
        ∑ i : Fin n, ∑ a : Fin spatial, ∑ j : Fin n,
          h i * (staticKineticMatrix L eta i j * second a j) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
    _ = ∑ a : Fin spatial, ∑ i : Fin n, ∑ j : Fin n,
          h i * (staticKineticMatrix L eta i j * second a j) := Finset.sum_comm
    _ = ∑ a : Fin spatial, ∑ i : Fin n, ∑ j : Fin n,
          staticKineticMatrix L eta i j * h i * second a j := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring

theorem static_first_variation_residual_decomposition {n : ℕ}
    (L : FieldMat n) (eta mass : ℝ) (phi j h lap : FieldVec n)
    (grad dgrad : Fin spatial → FieldVec n) :
    staticFirstVariationDensity L eta mass phi j h grad dgrad =
      staticGradientPairing L eta grad dgrad +
        h ⬝ᵥ staticFieldResidual L eta mass phi lap j +
        staticLaplacianPairing L eta h lap := by
  rw [static_residual_pairing]
  simp only [staticFirstVariationDensity, staticGradientPairing,
    staticLaplacianPairing]
  ring

/-- Under the exact integration-by-parts identity for this variation, the
integrated first variation is the weak pairing with the printed operator. -/
theorem static_first_variation_eq_weak_residual
    {X : Type*} [MeasureSpace X] {n : ℕ}
    (L : FieldMat n) (eta mass : ℝ)
    (phi j h lap : X → FieldVec n)
    (grad dgrad : Fin spatial → X → FieldVec n)
    (hg : Integrable (fun x => staticGradientPairing L eta
      (fun a => grad a x) (fun a => dgrad a x)))
    (hr : Integrable (fun x => h x ⬝ᵥ
      staticFieldResidual L eta mass (phi x) (lap x) (j x)))
    (hk : Integrable (fun x => staticLaplacianPairing L eta
      (h x) (lap x)))
    (hIBP : (∫ x, staticGradientPairing L eta
      (fun a => grad a x) (fun a => dgrad a x)) =
      -(∫ x, staticLaplacianPairing L eta (h x) (lap x))) :
    (∫ x, staticFirstVariationDensity L eta mass
      (phi x) (j x) (h x) (fun a => grad a x) (fun a => dgrad a x)) =
    ∫ x, h x ⬝ᵥ staticFieldResidual L eta mass (phi x) (lap x) (j x) := by
  have hpoint (x : X) := static_first_variation_residual_decomposition
    L eta mass (phi x) (j x) (h x) (lap x)
      (fun a => grad a x) (fun a => dgrad a x)
  simp_rw [hpoint]
  rw [integral_add, integral_add]
  · rw [hIBP]
    ring
  · exact hg
  · exact hr
  · exact hg.add hr
  · exact hk

theorem static_action_deriv_eq_weak_residual
    {X : Type*} [MeasureSpace X] {n : ℕ}
    (L : FieldMat n) (hL : L.transpose = L) (eta mass : ℝ)
    (phi j h lap : X → FieldVec n)
    (grad dgrad : Fin spatial → X → FieldVec n)
    (hbase : Integrable (fun x =>
      staticEnergyDensity L eta mass (phi x) (j x) (fun a => grad a x)))
    (hfirst : Integrable (fun x =>
      staticFirstVariationDensity L eta mass (phi x) (j x) (h x)
        (fun a => grad a x) (fun a => dgrad a x)))
    (hsecond : Integrable (fun x =>
      staticSecondVariationDensity L eta mass (h x) (fun a => dgrad a x)))
    (hg : Integrable (fun x => staticGradientPairing L eta
      (fun a => grad a x) (fun a => dgrad a x)))
    (hr : Integrable (fun x => h x ⬝ᵥ
      staticFieldResidual L eta mass (phi x) (lap x) (j x)))
    (hk : Integrable (fun x => staticLaplacianPairing L eta
      (h x) (lap x)))
    (hIBP : (∫ x, staticGradientPairing L eta
      (fun a => grad a x) (fun a => dgrad a x)) =
      -(∫ x, staticLaplacianPairing L eta (h x) (lap x))) :
    deriv (fun t : ℝ => staticAction L eta mass
      (fun x => phi x + t • h x) j
      (fun a x => grad a x + t • dgrad a x)) 0 =
      ∫ x, h x ⬝ᵥ staticFieldResidual L eta mass
        (phi x) (lap x) (j x) := by
  rw [(static_action_first_derivative L hL eta mass phi j h grad dgrad
    hbase hfirst hsecond).deriv]
  exact static_first_variation_eq_weak_residual L eta mass phi j h lap grad dgrad
    hg hr hk hIBP

end
end Continuance.SourcePairFiltering
