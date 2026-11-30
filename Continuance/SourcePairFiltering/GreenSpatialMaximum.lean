import Continuance.SourcePairFiltering.RootGreenBridge
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic

/-!
# PUB04: spatial maximum principle for screened homogeneous sectors

A smooth real field on finite-dimensional Euclidean space that decays to zero
at infinity cannot solve `(-Δ + κ²) f = 0` with positive screening rate unless
it vanishes. The proof uses the actual Euclidean Laplacian, not a radial
surrogate. The harmonic zero-rate sector requires a separate argument.
-/

namespace Continuance.SourcePairFiltering

open Filter
open scoped Topology

private theorem local_max_second_deriv_nonpos {f : ℝ → ℝ} {x : ℝ}
    (hmax : IsLocalMax f x) (hcont : ContinuousAt f x) :
    deriv (deriv f) x ≤ 0 := by
  by_contra hn
  have hpos : 0 < deriv (deriv f) x := lt_of_not_ge hn
  have hzero : deriv f x = 0 := hmax.deriv_eq_zero
  have hmin : IsLocalMin f x :=
    isLocalMin_of_deriv_deriv_pos hpos hzero hcont
  have hconstant : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [hmax, hmin] with y hmaxy hminy
    exact le_antisymm hmaxy hminy
  have hderiv : deriv f =ᶠ[𝓝 x] (fun _ => 0) := by
    simpa using hconstant.deriv
  have hsecond : deriv (deriv f) x = 0 := by
    simpa using hderiv.deriv_eq
  exact (ne_of_gt hpos) hsecond

private theorem local_max_directional_second_nonpos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x : E}
    (hmax : IsLocalMax f x) (v : E) :
    iteratedFDeriv ℝ 2 f x ![v, v] ≤ 0 := by
  let g : ℝ → ℝ := fun t => f (x + t • v)
  have hlinecont : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
  have hgmax : IsLocalMax g 0 := by
    have hmax' : IsLocalMax f (x + (0 : ℝ) • v) := by simpa using hmax
    simpa [g, Function.comp_def] using
      (hmax'.comp_continuous (g := fun t : ℝ => x + t • v) hlinecont)
  have hgcont : ContinuousAt g 0 := by
    exact hf.continuous.continuousAt.comp hlinecont
  have hline (t : ℝ) : deriv g t = fderiv ℝ f (x + t • v) v :=
    (hf.differentiable (by norm_num)).differentiableAt.deriv_comp_add_smul
  have hsecond : deriv (deriv g) 0 =
      iteratedFDeriv ℝ 2 f x ![v, v] := by
    have hfun : deriv g = (fun t => fderiv ℝ f (x + t • v) v) := funext hline
    rw [hfun]
    have hfx : ContDiffAt ℝ (1 + 1) f (x + (0 : ℝ) • v) := by
      convert (hf.contDiffAt (x := x)) using 1 <;> norm_num
    convert hfx.deriv_fderiv_add_smul using 1
    · simp [iteratedFDeriv_one_apply]
    · simp only [zero_smul, add_zero]
      change (iteratedFDeriv ℝ 2 f x) ![v, v] =
        (iteratedFDeriv ℝ 2 f x) (fun _ : Fin 2 => v)
      congr 1
      funext i
      fin_cases i <;> rfl
  rw [← hsecond]
  exact local_max_second_deriv_nonpos hgmax hgcont

theorem local_max_laplacian_nonpos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {x : E} (hmax : IsLocalMax f x) :
    Laplacian.laplacian f x ≤ 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact Finset.sum_nonpos fun i _ =>
    local_max_directional_second_nonpos hf hmax ((stdOrthonormalBasis ℝ E) i)

private theorem screened_no_positive
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hdecay : Tendsto f (cocompact E) (𝓝 0))
    (kappa : ℝ) (hkappa : 0 < kappa)
    (heq : ∀ x, -(Laplacian.laplacian f x) + kappa ^ 2 * f x = 0) :
    ∀ x, f x ≤ 0 := by
  intro x
  by_contra hnot
  have hx : 0 < f x := lt_of_not_ge hnot
  have hevent : ∀ᶠ y in cocompact E, f y ≤ f x := by
    have hlim : ∀ᶠ y in cocompact E, f y < f x :=
      hdecay.eventually (eventually_lt_nhds hx)
    exact hlim.mono (fun _ h => le_of_lt h)
  obtain ⟨z, hz⟩ := hf.continuous.exists_forall_ge' x hevent
  have hmax : IsLocalMax f z := by
    exact (isMaxOn_univ_iff.mpr hz).isLocalMax (isOpen_univ.mem_nhds trivial)
  have hlap := local_max_laplacian_nonpos hf hmax
  have hzpos : 0 < f z := lt_of_lt_of_le hx (hz x)
  have hk2 : 0 < kappa ^ 2 := sq_pos_of_pos hkappa
  have hfield := heq z
  nlinarith

theorem screened_spatial_unique
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hdecay : Tendsto f (cocompact E) (𝓝 0))
    (kappa : ℝ) (hkappa : 0 < kappa)
    (heq : ∀ x, -(Laplacian.laplacian f x) + kappa ^ 2 * f x = 0) :
    ∀ x, f x = 0 := by
  have hupper := screened_no_positive hf hdecay kappa hkappa heq
  have hneg : ∀ x,
      -(Laplacian.laplacian (-f) x) + kappa ^ 2 * (-f x) = 0 := by
    intro x
    have h := heq x
    simp only [InnerProductSpace.laplacian_neg, Pi.neg_apply] at h ⊢
    linarith
  have hlower := screened_no_positive hf.neg (by simpa using hdecay.neg)
    kappa hkappa hneg
  intro x
  have h₁ := hupper x
  have h₂ := hlower x
  linarith

/-- On each of the four positive graph eigenvalues, the *physical* kinetic
and mass coefficients yield a unique globally smooth decaying homogeneous
scalar field. The zero eigenvalue is excluded explicitly. -/
theorem root_screened_mode_spatial_unique
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (l : Fin 5) (hl : l ≠ 0)
    (hf : ContDiff ℝ 2 f)
    (hdecay : Tendsto f (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0))
    (heq : ∀ x,
      -(1 + eta * rootLaplacianEigenvalue l) *
          Laplacian.laplacian f x +
        mu ^ 2 * rootLaplacianEigenvalue l * f x = 0) :
    ∀ x, f x = 0 := by
  apply screened_spatial_unique hf hdecay
    (rootScreeningRate mu eta l)
    (root_screening_rate_pos mu eta hmu heta l hl)
  intro x
  have hden := root_kinetic_positive eta heta l
  have hden' : 1 + rootLaplacianEigenvalue l * eta ≠ 0 := by
    nlinarith [hden]
  have hmass := root_screening_rate_square mu eta heta l
  have hx := heq x
  rw [hmass]
  calc
    -Laplacian.laplacian f x +
        mu ^ 2 * rootLaplacianEigenvalue l /
          (1 + eta * rootLaplacianEigenvalue l) * f x =
        (-(1 + eta * rootLaplacianEigenvalue l) *
          Laplacian.laplacian f x +
          mu ^ 2 * rootLaplacianEigenvalue l * f x) /
          (1 + eta * rootLaplacianEigenvalue l) := by
            field_simp [ne_of_gt hden, hden']
    _ = 0 := by rw [hx]; simp

end Continuance.SourcePairFiltering
