import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# PUB04: compact cutoff for Schwartz test functions

The bump has inner radius `R` and outer radius `2R`. Its product with a
Schwartz test is compactly supported and agrees with that test inside `R`.
Every weighted iterated-derivative Schwartz seminorm of the cutoff error
has a checked O(R⁻¹) bound for R ≥ 1. Convergence in the Schwartz topology
is proved below using this bound.
-/

namespace Continuance.SourcePairFiltering

open Set Metric SchwartzMap Filter
open scoped ContDiff SchwartzMap Topology

noncomputable section

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A smooth bump equal to one on the radius-`R` ball and supported by radius `2R`. -/
def cutoffBump (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : E3) :=
  { rIn := R
    rOut := 2 * R
    rIn_pos := hR
    rIn_lt_rOut := by linarith }

/-- All radii are scalings of the fixed unit-radius bump. -/
theorem cutoffBump_scale (R : ℝ) (hR : 0 < R) (x : E3) :
    cutoffBump R hR x = cutoffBump 1 (by norm_num) (R⁻¹ • x) := by
  simp only [ContDiffBump.apply, cutoffBump, sub_zero, inv_one, one_smul]
  congr 1
  field_simp

theorem cutoff_smooth (R : ℝ) (hR : 0 < R) :
    ContDiff ℝ ∞ (cutoffBump R hR : E3 → ℝ) :=
  (cutoffBump R hR).contDiff

theorem cutoff_compact (R : ℝ) (hR : 0 < R) :
    HasCompactSupport (cutoffBump R hR : E3 → ℝ) :=
  (cutoffBump R hR).hasCompactSupport

theorem cutoff_inner (R : ℝ) (hR : 0 < R) (x : E3) (hx : ‖x‖ ≤ R) :
    cutoffBump R hR x = 1 := by
  apply (cutoffBump R hR).one_of_mem_closedBall
  simpa [cutoffBump, mem_closedBall, dist_eq_norm] using hx

theorem cutoff_outer (R : ℝ) (hR : 0 < R) (x : E3) (hx : 2 * R ≤ ‖x‖) :
    cutoffBump R hR x = 0 := by
  apply (cutoffBump R hR).zero_of_le_dist
  simpa [cutoffBump, dist_eq_norm] using hx

/-- The `n`th derivative of the scaled bump is bounded by a constant times `R⁻¹ ^ n`. -/
theorem cutoff_derivative_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (hR : 0 < R) (x : E3),
      ‖iteratedFDeriv ℝ n (cutoffBump R hR : E3 → ℝ) x‖ ≤ C * (R⁻¹) ^ n := by
  let f : E3 → ℝ := cutoffBump 1 (by norm_num)
  have hfc : HasCompactSupport (iteratedFDeriv ℝ n f) := by
    exact (cutoff_compact 1 (by norm_num)).iteratedFDeriv n
  have hcont : Continuous (fun x => ‖iteratedFDeriv ℝ n f x‖) := by
    exact ((cutoff_smooth 1 (by norm_num)).continuous_iteratedFDeriv
      (mod_cast le_top)).norm
  have hbd : BddAbove (Set.range fun x => ‖iteratedFDeriv ℝ n f x‖) := by
    apply hcont.bddAbove_range_of_hasCompactSupport
    exact hfc.comp_left norm_zero
  obtain ⟨C, hC⟩ := hbd
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro R hR x
  have hfun : (cutoffBump R hR : E3 → ℝ) = fun z => f (R⁻¹ • z) := by
    funext z
    exact cutoffBump_scale R hR z
  rw [hfun, iteratedFDeriv_comp_const_smul (R⁻¹)
    ((cutoff_smooth 1 (by norm_num)).of_le (mod_cast le_top))]
  simp only [norm_smul, Real.norm_eq_abs]
  have hnorm : ‖iteratedFDeriv ℝ n f (R⁻¹ • x)‖ ≤ max C 0 :=
    (hC (Set.mem_range_self _)).trans (le_max_left _ _)
  change |R⁻¹ ^ n| * ‖iteratedFDeriv ℝ n f (R⁻¹ • x)‖ ≤ max C 0 * R⁻¹ ^ n
  rw [abs_of_pos (pow_pos (inv_pos.mpr hR) n)]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hnorm
    (pow_nonneg (inv_nonneg.mpr hR.le) n)

private def cutoffComplex (R : ℝ) (hR : 0 < R) : E3 → ℂ :=
  Complex.ofRealCLM ∘ (cutoffBump R hR : E3 → ℝ)

private theorem cutoffComplex_smooth (R : ℝ) (hR : 0 < R) :
    ContDiff ℝ ∞ (cutoffComplex R hR) := by
  exact Complex.ofRealCLM.contDiff.comp (cutoff_smooth R hR)

private theorem cutoffComplex_compact (R : ℝ) (hR : 0 < R) :
    HasCompactSupport (cutoffComplex R hR) := by
  exact (cutoff_compact R hR).comp_left rfl

private theorem cutoffComplex_temperate (R : ℝ) (hR : 0 < R) :
    (cutoffComplex R hR).HasTemperateGrowth :=
  (cutoffComplex_compact R hR).hasTemperateGrowth (cutoffComplex_smooth R hR)

/-- Multiply a Schwartz test by the compact bump. -/
def cutoffSchwartz (R : ℝ) (hR : 0 < R) (φ : 𝓢(E3, ℂ)) : 𝓢(E3, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (cutoffComplex R hR) φ

theorem cutoffSchwartz_apply (R : ℝ) (hR : 0 < R) (φ : 𝓢(E3, ℂ)) (x : E3) :
    cutoffSchwartz R hR φ x =
      Complex.ofReal (cutoffBump R hR x) * φ x := by
  rw [cutoffSchwartz, SchwartzMap.smulLeftCLM_apply_apply (cutoffComplex_temperate R hR)]
  rfl

theorem cutoffSchwartz_compact (R : ℝ) (hR : 0 < R) (φ : 𝓢(E3, ℂ)) :
    HasCompactSupport (cutoffSchwartz R hR φ : E3 → ℂ) := by
  rw [cutoffSchwartz, SchwartzMap.smulLeftCLM_apply (cutoffComplex_temperate R hR)]
  exact (cutoffComplex_compact R hR).smul_right

theorem cutoffSchwartz_inner (R : ℝ) (hR : 0 < R) (φ : 𝓢(E3, ℂ))
    (x : E3) (hx : ‖x‖ ≤ R) : cutoffSchwartz R hR φ x = φ x := by
  rw [cutoffSchwartz, SchwartzMap.smulLeftCLM_apply_apply (cutoffComplex_temperate R hR)]
  simp [cutoffComplex, cutoff_inner R hR x hx]

theorem cutoffSchwartz_outer (R : ℝ) (hR : 0 < R) (φ : 𝓢(E3, ℂ))
    (x : E3) (hx : 2 * R ≤ ‖x‖) : cutoffSchwartz R hR φ x = 0 := by
  rw [cutoffSchwartz, SchwartzMap.smulLeftCLM_apply_apply (cutoffComplex_temperate R hR)]
  simp [cutoffComplex, cutoff_outer R hR x hx]

/-- The cutoff error at a point is no larger than the original test value. -/
theorem cutoff_error_pointwise (R : ℝ) (hR : 0 < R) (φ : 𝓢(E3, ℂ)) (x : E3) :
    ‖cutoffSchwartz R hR φ x - φ x‖ ≤ ‖φ x‖ := by
  have hχ0 : 0 ≤ cutoffBump R hR x := (cutoffBump R hR).nonneg
  have hχ1 : cutoffBump R hR x ≤ 1 := (cutoffBump R hR).le_one
  rw [cutoffSchwartz_apply]
  have heq : Complex.ofReal (cutoffBump R hR x) * φ x - φ x =
      (Complex.ofReal (cutoffBump R hR x) - 1) * φ x := by ring
  rw [heq, norm_mul]
  have habs : ‖Complex.ofReal (cutoffBump R hR x) - 1‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  nlinarith [mul_le_mul_of_nonneg_right habs (norm_nonneg (φ x))]

/-- For every weight, the value seminorm of the cutoff error is O(R⁻¹). -/
theorem cutoff_seminorm_zero_bound (R : ℝ) (hR : 0 < R) (φ : 𝓢(E3, ℂ))
    (k : ℕ) :
    SchwartzMap.seminorm ℂ k 0 (cutoffSchwartz R hR φ - φ) ≤
      R⁻¹ * SchwartzMap.seminorm ℂ (k+1) 0 φ := by
  apply SchwartzMap.seminorm_le_bound ℂ k 0 _ (by positivity)
  intro x
  simp only [norm_iteratedFDeriv_zero]
  by_cases hx : ‖x‖ ≤ R
  · rw [sub_apply, cutoffSchwartz_inner R hR φ x hx, sub_self, norm_zero, mul_zero]
    positivity
  · have hx' : R ≤ ‖x‖ := le_of_lt (lt_of_not_ge hx)
    have hpow : R * ‖x‖ ^ k ≤ ‖x‖ ^ (k+1) := by
      calc
        R * ‖x‖ ^ k ≤ ‖x‖ * ‖x‖ ^ k := by gcongr
        _ = ‖x‖ ^ (k+1) := by ring
    have hmul : R * (‖x‖ ^ k * ‖(cutoffSchwartz R hR φ - φ) x‖) ≤
        ‖x‖ ^ (k+1) * ‖φ x‖ := by
      calc
        _ ≤ R * (‖x‖ ^ k * ‖φ x‖) := by
          gcongr
          exact cutoff_error_pointwise R hR φ x
        _ ≤ ‖x‖ ^ (k+1) * ‖φ x‖ := by nlinarith [hpow, norm_nonneg (φ x)]
    have hφ := SchwartzMap.norm_pow_mul_le_seminorm ℂ φ (k+1) x
    have h := hmul.trans hφ
    calc
      _ ≤ SchwartzMap.seminorm ℂ (k+1) 0 φ / R :=
        (le_div_iff₀ hR).2 (by simpa [mul_comm] using h)
      _ = R⁻¹ * SchwartzMap.seminorm ℂ (k+1) 0 φ := by ring

/-- Every derivative of the error vanishes strictly inside the cutoff ball. -/
theorem cutoff_error_derivative_inner_zero (R : ℝ) (hR : 0 < R)
    (φ : 𝓢(E3, ℂ)) (x : E3) (hx : ‖x‖ < R) (n : ℕ) :
    iteratedFDeriv ℝ n (cutoffSchwartz R hR φ - φ : E3 → ℂ) x = 0 := by
  have hxb : x ∈ Metric.ball (0 : E3) R := by
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hχ : (cutoffBump R hR : E3 → ℝ) =ᶠ[𝓝 x] 1 :=
    (cutoffBump R hR).eventuallyEq_one_of_mem_ball hxb
  have heq : ((cutoffSchwartz R hR φ - φ : 𝓢(E3,ℂ)) : E3 → ℂ) =ᶠ[𝓝 x]
      (fun _ => 0) := by
    filter_upwards [hχ] with y hy
    simp [sub_apply, cutoffSchwartz_apply, hy]
  have hval : (cutoffSchwartz R hR φ - φ : E3 → ℂ) x = 0 := heq.eq_of_nhds
  have heq' : ((cutoffSchwartz R hR φ - φ : 𝓢(E3,ℂ)) : E3 → ℂ) =ᶠ[𝓝[Set.univ] x]
      (fun _ => 0) := by simpa using heq
  have hder := heq'.iteratedFDerivWithin_eq (𝕜 := ℝ) hval n
  simpa [iteratedFDerivWithin_univ] using hder

/-- The iterated derivative of the cutoff product obeys the finite Leibniz bound. -/
theorem cutoff_product_derivative_bound (R : ℝ) (hR : 0 < R)
    (φ : 𝓢(E3, ℂ)) (x : E3) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (cutoffSchwartz R hR φ : E3 → ℂ) x‖ ≤
      ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (cutoffBump R hR : E3 → ℝ) x‖ *
        ‖iteratedFDeriv ℝ (n-i) (φ : E3 → ℂ) x‖ := by
  have hfun : (cutoffSchwartz R hR φ : E3 → ℂ) =
      fun y => (cutoffBump R hR y : ℝ) • φ y := by
    funext y
    rw [cutoffSchwartz_apply]
    exact (Complex.coe_smul _ _).symm
  rw [hfun]
  exact norm_iteratedFDeriv_smul_le (cutoff_smooth R hR) (φ.smooth (⊤ : ℕ∞)) x (by simp)

/-- The cutoff-error derivative is bounded by the product-rule sum and the original derivative. -/
theorem cutoff_error_derivative_le (R : ℝ) (hR : 0 < R)
    (φ : 𝓢(E3, ℂ)) (x : E3) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (cutoffSchwartz R hR φ - φ : E3 → ℂ) x‖ ≤
      (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (cutoffBump R hR : E3 → ℝ) x‖ *
        ‖iteratedFDeriv ℝ (n-i) (φ : E3 → ℂ) x‖) +
        ‖iteratedFDeriv ℝ n (φ : E3 → ℂ) x‖ := by
  have hsub := iteratedFDeriv_sub_apply
    ((cutoffSchwartz R hR φ).smooth (n : ℕ∞)).contDiffAt
    (φ.smooth (n : ℕ∞)).contDiffAt (x := x)
  rw [hsub]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (cutoffSchwartz R hR φ : E3 → ℂ) x‖ +
        ‖iteratedFDeriv ℝ n (φ : E3 → ℂ) x‖ := norm_sub_le _ _
    _ ≤ _ := by
      gcongr
      exact cutoff_product_derivative_bound R hR φ x n

private def cutoffC (i : ℕ) : ℝ :=
  Classical.choose (cutoff_derivative_bound i)

private theorem cutoffC_nonneg (i : ℕ) : 0 ≤ cutoffC i :=
  (Classical.choose_spec (cutoff_derivative_bound i)).1

private theorem cutoffC_bound (i : ℕ) (R : ℝ) (hR : 0 < R) (x : E3) :
    ‖iteratedFDeriv ℝ i (cutoffBump R hR : E3 → ℝ) x‖ ≤
      cutoffC i * (R⁻¹)^i :=
  (Classical.choose_spec (cutoff_derivative_bound i)).2 R hR x

private theorem cutoffC_uniform (i : ℕ) (R : ℝ) (hR : 1 ≤ R) (x : E3) :
    ‖iteratedFDeriv ℝ i (cutoffBump R (by linarith) : E3 → ℝ) x‖ ≤
      cutoffC i := by
  have hInv : R⁻¹ ≤ 1 := (inv_le_one₀ (by linarith : 0 < R)).mpr hR
  have hp : (R⁻¹)^i ≤ 1 := by
    calc
      (R⁻¹)^i ≤ (1 : ℝ)^i := by gcongr
      _ = 1 := by simp
  calc
    _ ≤ cutoffC i * (R⁻¹)^i := cutoffC_bound i R (by linarith) x
    _ ≤ cutoffC i * 1 := by
      exact mul_le_mul_of_nonneg_left hp (cutoffC_nonneg i)
    _ = cutoffC i := by ring

private def cutoffM (k n : ℕ) (φ : 𝓢(E3, ℂ)) : ℝ :=
  (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * cutoffC i *
      SchwartzMap.seminorm ℂ (k+1) (n-i) φ) +
    SchwartzMap.seminorm ℂ (k+1) n φ

private theorem cutoffM_nonneg (k n : ℕ) (φ : 𝓢(E3, ℂ)) :
    0 ≤ cutoffM k n φ := by
  unfold cutoffM
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (mul_nonneg (by positivity) (cutoffC_nonneg i))
      (apply_nonneg (SchwartzMap.seminorm ℂ (k+1) (n-i)) φ)
  · exact apply_nonneg (SchwartzMap.seminorm ℂ (k+1) n) φ

private theorem cutoff_term_weighted (k n i : ℕ) (φ : 𝓢(E3, ℂ))
    (R : ℝ) (hR : 1 ≤ R) (x : E3) :
    ‖x‖^(k+1) * ((n.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i (cutoffBump R (by linarith) : E3 → ℝ) x‖ *
      ‖iteratedFDeriv ℝ (n-i) (φ : E3 → ℂ) x‖) ≤
      (n.choose i : ℝ) * cutoffC i *
        SchwartzMap.seminorm ℂ (k+1) (n-i) φ := by
  have hχ := cutoffC_uniform i R hR x
  have hφ := SchwartzMap.le_seminorm ℂ (k+1) (n-i) φ x
  calc
    _ = (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (cutoffBump R (by linarith) : E3 → ℝ) x‖ *
        (‖x‖^(k+1) * ‖iteratedFDeriv ℝ (n-i) (φ : E3 → ℂ) x‖) := by ring
    _ ≤ (n.choose i : ℝ) * cutoffC i *
        SchwartzMap.seminorm ℂ (k+1) (n-i) φ := by
      gcongr
      exact mul_nonneg (by positivity) (cutoffC_nonneg i)

private theorem cutoff_error_weighted_outer (k n : ℕ) (φ : 𝓢(E3, ℂ))
    (R : ℝ) (hR : 1 ≤ R) (x : E3) (hx : R ≤ ‖x‖) :
    R * (‖x‖^k *
      ‖iteratedFDeriv ℝ n
        (cutoffSchwartz R (by linarith) φ - φ : E3 → ℂ) x‖) ≤
      cutoffM k n φ := by
  have hpow : R * ‖x‖^k ≤ ‖x‖^(k+1) := by
    calc
      R * ‖x‖^k ≤ ‖x‖ * ‖x‖^k := by gcongr
      _ = ‖x‖^(k+1) := by ring
  have hder := cutoff_error_derivative_le R (by linarith) φ x n
  have hsum :
      ‖x‖^(k+1) *
        ((∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (cutoffBump R (by linarith) : E3 → ℝ) x‖ *
          ‖iteratedFDeriv ℝ (n-i) (φ : E3 → ℂ) x‖) +
          ‖iteratedFDeriv ℝ n (φ : E3 → ℂ) x‖) ≤ cutoffM k n φ := by
    rw [cutoffM, mul_add, Finset.mul_sum]
    apply add_le_add
    · apply Finset.sum_le_sum
      intro i hi
      exact cutoff_term_weighted k n i φ R hR x
    · exact SchwartzMap.le_seminorm ℂ (k+1) n φ x
  calc
    _ ≤ ‖x‖^(k+1) *
      ‖iteratedFDeriv ℝ n (cutoffSchwartz R (by linarith) φ - φ : E3 → ℂ) x‖ := by
        simpa [mul_assoc] using
          mul_le_mul_of_nonneg_right hpow
            (norm_nonneg (iteratedFDeriv ℝ n
              (cutoffSchwartz R (by linarith) φ - φ : E3 → ℂ) x))
    _ ≤ ‖x‖^(k+1) *
      ((∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (cutoffBump R (by linarith) : E3 → ℝ) x‖ *
        ‖iteratedFDeriv ℝ (n-i) (φ : E3 → ℂ) x‖) +
        ‖iteratedFDeriv ℝ n (φ : E3 → ℂ) x‖) := by
          exact mul_le_mul_of_nonneg_left hder (by positivity)
    _ ≤ cutoffM k n φ := hsum

theorem cutoff_seminorm_all_bound (k n : ℕ) (φ : 𝓢(E3, ℂ))
    (R : ℝ) (hR : 1 ≤ R) :
    SchwartzMap.seminorm ℂ k n (cutoffSchwartz R (by linarith) φ - φ) ≤
      R⁻¹ * cutoffM k n φ := by
  apply SchwartzMap.seminorm_le_bound ℂ k n _
    (mul_nonneg (inv_nonneg.mpr (by linarith)) (cutoffM_nonneg k n φ))
  intro x
  have hfun : ((cutoffSchwartz R (by linarith) φ - φ : 𝓢(E3, ℂ)) : E3 → ℂ) =
      (cutoffSchwartz R (by linarith) φ - φ : E3 → ℂ) := by
    funext y
    rfl
  rw [hfun]
  by_cases hx : ‖x‖ < R
  · rw [cutoff_error_derivative_inner_zero R (by linarith) φ x hx n,
      norm_zero, mul_zero]
    exact mul_nonneg (inv_nonneg.mpr (by linarith)) (cutoffM_nonneg k n φ)
  · have h := cutoff_error_weighted_outer k n φ R hR x (le_of_not_gt hx)
    have hRpos : 0 < R := by linarith
    calc
      _ ≤ cutoffM k n φ / R :=
        (le_div_iff₀ hRpos).2 (by simpa [mul_comm] using h)
      _ = R⁻¹ * cutoffM k n φ := by ring

/-- A canonical sequence of compactly supported Schwartz approximants. -/
def cutoffSchwartzSequence (φ : 𝓢(E3, ℂ)) (N : ℕ) : 𝓢(E3, ℂ) :=
  cutoffSchwartz ((N : ℝ) + 1) (by positivity) φ

/-- Every weighted iterated-derivative seminorm of the cutoff error tends to zero. -/
theorem cutoff_seminorm_all_tendsto (φ : 𝓢(E3, ℂ)) (k n : ℕ) :
    Tendsto (fun N : ℕ => SchwartzMap.seminorm ℂ k n (cutoffSchwartzSequence φ N - φ))
      atTop (𝓝 0) := by
  have hR : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun N : ℕ => (((N : ℝ) + 1)⁻¹) * cutoffM k n φ)
      atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hR).mul_const (cutoffM k n φ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
  · intro N
    exact apply_nonneg (SchwartzMap.seminorm ℂ k n) (cutoffSchwartzSequence φ N - φ)
  · intro N
    exact cutoff_seminorm_all_bound k n φ ((N : ℝ) + 1)
      (by
        have h : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        linarith)

/-- Compactly supported smooth cutoffs converge to every Schwartz test in its topology. -/
theorem cutoff_schwartz_tendsto (φ : 𝓢(E3, ℂ)) :
    Tendsto (cutoffSchwartzSequence φ) atTop (𝓝 φ) := by
  rw [(schwartz_withSeminorms ℂ E3 ℂ).tendsto_nhds]
  intro ⟨k,n⟩ ε hε
  have h := (cutoff_seminorm_all_tendsto φ k n).eventually (Iio_mem_nhds hε)
  simpa [schwartzSeminormFamily_apply] using h

/-- A continuous functional is determined by its values on compactly supported Schwartz tests. -/
theorem continuous_zero_of_compact_schwartz_tests
    {F : Type*} [TopologicalSpace F] [T2Space F] [Zero F]
    (v : 𝓢(E3, ℂ) → F) (hv : Continuous v)
    (hzero : ∀ ψ : 𝓢(E3, ℂ), HasCompactSupport (ψ : E3 → ℂ) → v ψ = 0)
    (φ : 𝓢(E3, ℂ)) : v φ = 0 := by
  have hlim : Tendsto (fun N : ℕ => v (cutoffSchwartzSequence φ N)) atTop (𝓝 (v φ)) :=
    hv.continuousAt.tendsto.comp (cutoff_schwartz_tendsto φ)
  have hzero' : Tendsto (fun N : ℕ => v (cutoffSchwartzSequence φ N)) atTop (𝓝 0) := by
    have heq : (fun N : ℕ => v (cutoffSchwartzSequence φ N)) = (fun _ => 0) := by
      funext N
      exact hzero _ (cutoffSchwartz_compact ((N : ℝ) + 1) (by positivity) φ)
    rw [heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim hzero'

end

end Continuance.SourcePairFiltering
