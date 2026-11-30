import Continuance.ReciprocalRadiation.EndpointNecessity

/-!
# PUB07: fixed reciprocal radiation parameters obstruct a full history

The source's equal bridge/old scalar curvature selects the bridge scale.
The reciprocal coefficient identity with equal adjacent cosmological constants
then fixes the radiation product at the Einstein-static double zero. This
contradicts the necessary strict threshold for an expanding full history.
-/

namespace Continuance.ReciprocalRadiation

/-- Scalar curvature of the homogeneous bridge metric in the source. -/
noncomputable def bridgeScalarCurvature (k b : ℝ) : ℝ :=
  6 * k / b

/-- Cosmological constant induced by the reciprocal radiation coefficient
map, in the common source normalization. -/
noncomputable def reciprocalFutureLambda (m b : ℝ) : ℝ :=
  m / b^2

/-- The reciprocal ansatz at a positive old scale factor. -/
noncomputable def reciprocalScale (b a : ℝ) : ℝ := b / a

/-- The exact quartic identity behind the source reciprocal-coefficient
map. Multiplying the old Friedmann equation by the chain-rule factor gives
the new Friedmann equation with coefficients `m₊ = b² Λ₋` and
`Λ₊ = m₋/b²`. -/
theorem reciprocal_friedmann_potential_identity
    (m k Λ b a : ℝ) (hb : b ≠ 0) (ha : a ≠ 0) :
    (b / a^2)^2 * radiationPotential m k Λ a =
      radiationPotential (b^2 * Λ) k (reciprocalFutureLambda m b)
        (reciprocalScale b a) := by
  unfold radiationPotential reciprocalFutureLambda reciprocalScale
  field_simp
  ring

/-- Differentiating the reciprocal scale relation at a nonzero old scale. -/
theorem reciprocal_scale_hasDerivAt
    {a : ℝ → ℝ} {t v b : ℝ} (ha : a t ≠ 0)
    (hderiv : HasDerivAt a v t) :
    HasDerivAt (fun s => reciprocalScale b (a s))
      (-b * v / (a t)^2) t := by
  convert (hderiv.inv ha).const_mul b using 1 <;>
    simp [reciprocalScale] <;> ring_nf

/-- The reciprocal coefficient map follows from the old conformal-time
Friedmann equation and the derivative of the stated reciprocal ansatz. It
does not assert a new time orientation or a global physical domain. -/
theorem reciprocal_friedmann_equation
    {a : ℝ → ℝ} {t v m k Λ b : ℝ}
    (hb : b ≠ 0) (ha : a t ≠ 0)
    (hderiv : HasDerivAt a v t)
    (hold : v^2 = radiationPotential m k Λ (a t)) :
    HasDerivAt (fun s => reciprocalScale b (a s))
      (-b * v / (a t)^2) t ∧
    (-b * v / (a t)^2)^2 =
      radiationPotential (b^2 * Λ) k (reciprocalFutureLambda m b)
        (reciprocalScale b (a t)) := by
  constructor
  · exact reciprocal_scale_hasDerivAt ha hderiv
  · rw [← reciprocal_friedmann_potential_identity m k Λ b (a t) hb ha,
      ← hold]
    ring

/-- The equal-scalar-curvature prescription fixes the bridge scale. -/
theorem equal_curvature_fixes_bridge_scale
    {k b Λ : ℝ} (hb : 0 < b) (hΛ : 0 < Λ)
    (hcurvature : bridgeScalarCurvature k b = 4 * Λ) :
    b = criticalRadiusSq k Λ := by
  have hbridge : 6 * k = 4 * Λ * b := by
    unfold bridgeScalarCurvature at hcurvature
    exact (div_eq_iff (ne_of_gt hb)).mp hcurvature
  unfold criticalRadiusSq
  apply (eq_div_iff (by positivity : (2 * Λ) ≠ 0)).2
  nlinarith [hbridge]

/-- Equal adjacent cosmological constants force the exact critical
parameter relation, using the source bridge and reciprocal map. -/
theorem reciprocal_equal_lambda_forces_fixed_product
    {m k b Λ : ℝ} (hb : 0 < b) (hΛ : 0 < Λ)
    (hcurvature : bridgeScalarCurvature k b = 4 * Λ)
    (hequal : reciprocalFutureLambda m b = Λ) :
    m * Λ = 9 / 4 * k^2 := by
  have hbscale := equal_curvature_fixes_bridge_scale hb hΛ hcurvature
  have hmb : m = Λ * b^2 := by
    unfold reciprocalFutureLambda at hequal
    exact (div_eq_iff (pow_ne_zero 2 (ne_of_gt hb))).mp hequal
  rw [hbscale] at hmb
  rw [hmb]
  unfold criticalRadiusSq
  field_simp
  ring

/-- The stipulated equal-curvature, equal-Λ reciprocal prescription rules
out even an old full expanding radiation history. The source corollary's
claim that both sides cannot be full follows immediately. -/
theorem reciprocal_equal_lambda_no_full_old_history
    {m k b Λ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hb : 0 < b) (hΛ : 0 < Λ)
    (hcurvature : bridgeScalarCurvature k b = 4 * Λ)
    (hequal : reciprocalFutureLambda m b = Λ) :
    ¬ Nonempty (ExpandingRadiationHistory m k Λ) := by
  rintro ⟨hhistory⟩
  have hstrict := expanding_history_requires_strict_threshold
    hm (le_of_lt hk) hΛ hhistory
  have hfixed := reciprocal_equal_lambda_forces_fixed_product
    hb hΛ hcurvature hequal
  linarith

/-- PUB07 Corollary 4.2 in the exact homogeneous radiation model: the
specified reciprocal coefficient map, equal bridge/old scalar curvature,
and common positive cosmological constant cannot admit full expanding
histories on both sides. In fact the old side alone is ruled out. -/
theorem pub07_corollary_4_2
    {m k b Λ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hb : 0 < b) (hΛ : 0 < Λ)
    (hcurvature : bridgeScalarCurvature k b = 4 * Λ)
    (hequal : reciprocalFutureLambda m b = Λ) :
    ¬ (Nonempty (ExpandingRadiationHistory m k Λ) ∧
      Nonempty (ExpandingRadiationHistory
        (b^2 * Λ) k (reciprocalFutureLambda m b))) := by
  intro hboth
  exact reciprocal_equal_lambda_no_full_old_history
    hm hk hb hΛ hcurvature hequal hboth.1

end Continuance.ReciprocalRadiation
