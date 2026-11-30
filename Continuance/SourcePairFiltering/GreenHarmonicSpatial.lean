import Continuance.SourcePairFiltering.GreenSpatialMaximum
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-!
# PUB04: spatial uniqueness of the massless graph sector

The three-dimensional harmonic equation has a unique globally twice
continuously differentiable solution decaying to zero at infinity. A positive
quadratic barrier has strictly positive Laplacian; its maximum on a closed
ball lies on the boundary. Decay makes that boundary arbitrarily small.
The proof applies to the actual zero eigenvalue of the 240-root graph.
-/

namespace Continuance.SourcePairFiltering

open Filter
open scoped Topology
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem norm_sq_hessian (x v : E3) :
    iteratedFDeriv ℝ 2 (fun y : E3 => ‖y‖ ^ 2) x ![v,v] = 2 * ‖v‖ ^ 2 := by
  rw [iteratedFDeriv_two_apply]
  have hF : fderiv ℝ (fun y : E3 => ‖y‖ ^ 2) =
      fun y : E3 => (2 : ℝ) • innerSL ℝ y := by
    funext y
    simp [two_smul, fderiv_norm_sq_apply]
  rw [hF]
  have hG : (fun y : E3 => (2 : ℝ) • innerSL ℝ y) =
      ((2 : ℝ) • (innerSL ℝ (E := E3))).toContinuousLinearMap := by
    ext y z
    simp
  rw [hG, ContinuousLinearMap.fderiv]
  simp [innerSL_apply_apply]

theorem laplacian_norm_sq_three (x : E3) :
    Laplacian.laplacian (fun y : E3 => ‖y‖ ^ 2) x = 6 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp_rw [norm_sq_hessian]
  simp
  norm_num


theorem boundary_max_of_laplacian_pos
    {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (R : ℝ) (hR : 0 < R)
    (hlap : ∀ x ∈ Metric.ball (0 : E3) R, 0 < Laplacian.laplacian f x) :
    ∃ z ∈ Metric.sphere (0 : E3) R,
      ∀ y ∈ Metric.closedBall (0 : E3) R, f y ≤ f z := by
  have hne : (Metric.closedBall (0 : E3) R).Nonempty := by
    refine ⟨0, ?_⟩
    simpa using hR.le
  obtain ⟨z, hz, hzmax⟩ :=
    (isCompact_closedBall (0 : E3) R).exists_isMaxOn hne hf.continuous.continuousOn
  refine ⟨z, ?_, fun y hy => hzmax hy⟩
  by_contra hnot
  have hle : dist z (0 : E3) ≤ R := Metric.mem_closedBall.mp hz
  have hne' : dist z (0 : E3) ≠ R := by
    intro heq
    exact hnot (Metric.mem_sphere.mpr heq)
  have hlt : dist z (0 : E3) < R := lt_of_le_of_ne hle hne'
  have hzball : z ∈ Metric.ball (0 : E3) R := Metric.mem_ball.mpr hlt
  have hcl : Metric.closedBall (0 : E3) R ∈ 𝓝 z :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hzball)
      Metric.ball_subset_closedBall
  have hloc : IsLocalMax f z := hzmax.isLocalMax hcl
  have hnonpos := local_max_laplacian_nonpos hf hloc
  exact not_lt_of_ge hnonpos (hlap z hzball)

theorem harmonic_ball_bound
    {u : E3 → ℝ} (huSmooth : ContDiff ℝ 2 u)
    (hu : ∀ x, Laplacian.laplacian u x = 0)
    (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (x₀ : E3) (hx₀ : ‖x₀‖ ≤ R) :
    ∃ z ∈ Metric.sphere (0 : E3) R, u x₀ ≤ u z + ε * R ^ 2 := by
  let q : E3 → ℝ := fun x => ‖x‖ ^ 2
  let g : E3 → ℝ := u + ε • q
  have hq : ContDiff ℝ 2 q := by
    exact contDiff_norm_sq ℝ
  have hg : ContDiff ℝ 2 g := huSmooth.add (hq.const_smul ε)
  have hglap (x : E3) : Laplacian.laplacian g x = 6 * ε := by
    change Laplacian.laplacian (u + ε • q) x = 6 * ε
    have hεq : ContDiffAt ℝ 2 (ε • q) x := (hq.const_smul ε).contDiffAt
    rw [(huSmooth.contDiffAt (x := x)).laplacian_add hεq,
      InnerProductSpace.laplacian_smul ε (hq.contDiffAt (x := x))]
    rw [hu x, laplacian_norm_sq_three]
    simp [smul_eq_mul]
    ring
  obtain ⟨z, hz, hzmax⟩ := boundary_max_of_laplacian_pos hg R hR
    (fun x _ => by rw [hglap]; positivity)
  refine ⟨z, hz, ?_⟩
  have hxball : x₀ ∈ Metric.closedBall (0 : E3) R := by
    simpa using hx₀
  have hmax := hzmax x₀ hxball
  have hzNorm : ‖z‖ = R := by
    simpa using (Metric.mem_sphere.mp hz)
  dsimp [g, q] at hmax
  rw [hzNorm] at hmax
  have hnonneg : 0 ≤ ε * ‖x₀‖ ^ 2 := mul_nonneg hε.le (sq_nonneg _)
  linarith

theorem harmonic_no_positive
    {u : E3 → ℝ} (huSmooth : ContDiff ℝ 2 u)
    (hdecay : Tendsto u (cocompact E3) (𝓝 0))
    (hu : ∀ x, Laplacian.laplacian u x = 0) :
    ∀ x, u x ≤ 0 := by
  intro x₀
  by_contra hnot
  have hxpos : 0 < u x₀ := lt_of_not_ge hnot
  let δ : ℝ := u x₀ / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hevent : ∀ᶠ z in cocompact E3, u z < δ :=
    hdecay.eventually (eventually_lt_nhds hδ)
  obtain ⟨r, hr⟩ :=
    Metric.closedBall_compl_subset_of_mem_cocompact hevent (0 : E3)
  let R : ℝ := max r ‖x₀‖ + 1
  have hR : 0 < R := by dsimp [R]; have := le_max_right r ‖x₀‖; positivity
  have hrR : r < R := by dsimp [R]; have := le_max_left r ‖x₀‖; linarith
  have hxR : ‖x₀‖ ≤ R := by dsimp [R]; have := le_max_right r ‖x₀‖; linarith
  let ε : ℝ := δ / R ^ 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨z, hz, hzbound⟩ :=
    harmonic_ball_bound huSmooth hu R ε hR hε x₀ hxR
  have hzNorm : ‖z‖ = R := by simpa using (Metric.mem_sphere.mp hz)
  have hzOutside : z ∈ (Metric.closedBall (0 : E3) r)ᶜ := by
    change ¬ dist z (0 : E3) ≤ r
    rw [dist_zero_right, hzNorm]
    exact not_le.mpr hrR
  have hzSmall : u z < δ := hr hzOutside
  have hεR : ε * R ^ 2 = δ := by
    dsimp [ε]
    field_simp [ne_of_gt hR]
  rw [hεR] at hzbound
  dsimp [δ] at hzbound hzSmall
  linarith

theorem harmonic_spatial_unique
    {u : E3 → ℝ} (huSmooth : ContDiff ℝ 2 u)
    (hdecay : Tendsto u (cocompact E3) (𝓝 0))
    (hu : ∀ x, Laplacian.laplacian u x = 0) :
    ∀ x, u x = 0 := by
  have hupper := harmonic_no_positive huSmooth hdecay hu
  have hneg : ∀ x, Laplacian.laplacian (-u) x = 0 := by
    intro x
    simp [InnerProductSpace.laplacian_neg, hu]
  have hlower := harmonic_no_positive huSmooth.neg (by simpa using hdecay.neg) hneg
  intro x
  have h₁ := hupper x
  have h₂ := hlower x
  linarith

/-- The unscreened projector's exact scalar field equation also has no
nonzero globally smooth decaying homogeneous solution. -/
theorem root_zero_mode_spatial_unique
    {u : E3 → ℝ} (mu eta : ℝ)
    (huSmooth : ContDiff ℝ 2 u)
    (hdecay : Tendsto u (cocompact E3) (𝓝 0))
    (heq : ∀ x,
      -(1 + eta * rootLaplacianEigenvalue 0) *
          Laplacian.laplacian u x +
        mu ^ 2 * rootLaplacianEigenvalue 0 * u x = 0) :
    ∀ x, u x = 0 := by
  apply harmonic_spatial_unique huSmooth hdecay
  intro x
  have hx := heq x
  simp [rootLaplacianEigenvalue] at hx
  linarith

end Continuance.SourcePairFiltering
