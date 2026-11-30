import Continuance.ReciprocalRadiation.EndpointAlgebra

/-!
# PUB07: global expanding history forces the strict endpoint threshold

The source's full history is continuous from a finite bang, crosses every
positive radius, expands strictly in proper time, and solves its stated
Friedmann equation. These features alone force the strict parameter threshold.
The future conformal-duration requirement is not needed for this direction.
-/

namespace Continuance.ReciprocalRadiation

/-- The properties of the source's required expanding radiation history
needed for its necessary parameter condition. The scale factor is continued
as a real-valued function for convenience; every physical assertion concerns
times at or after `bangTime`. -/
structure ExpandingRadiationHistory (m k Λ : ℝ) where
  bangTime : ℝ
  radius : ℝ → ℝ
  continuous_from_bang : ContinuousOn radius (Set.Ici bangTime)
  radius_at_bang : radius bangTime = 0
  positive_after_bang : ∀ t, bangTime < t → 0 < radius t
  increasing_after_bang : ∀ t, bangTime < t → 0 < deriv radius t
  friedmann_proper_time : ∀ t, bangTime < t →
    (radius t)^2 * (deriv radius t)^2 =
      radiationPotential m k Λ (radius t)
  unbounded_future : Filter.Tendsto radius Filter.atTop Filter.atTop

/-- Continuity from the bang and unbounded future force the scale factor to
visit every positive radius at a physical time. -/
theorem expanding_history_attains_positive_radius
    {m k Λ : ℝ} (h : ExpandingRadiationHistory m k Λ)
    {R : ℝ} (hR : 0 < R) :
    ∃ t : ℝ, h.bangTime < t ∧ h.radius t = R := by
  obtain ⟨t, hbt, htR⟩ :=
    Filter.exists_lt_of_tendsto_atTop h.unbounded_future h.bangTime R
  have hcont : ContinuousOn h.radius (Set.Icc h.bangTime t) :=
    h.continuous_from_bang.mono (by
      intro x hx
      exact hx.1)
  have hbetween : R ∈ Set.Icc (h.radius h.bangTime) (h.radius t) := by
    rw [h.radius_at_bang]
    exact ⟨le_of_lt hR, le_of_lt htR⟩
  obtain ⟨u, hu, huR⟩ :=
    (intermediate_value_Icc hbt hcont) hbetween
  refine ⟨u, ?_, huR⟩
  have hbu : h.bangTime ≤ u := hu.1
  rcases eq_or_lt_of_le hbu with heq | hlt
  · rw [← heq, h.radius_at_bang] at huR
    exact False.elim (ne_of_gt hR huR.symm)
  · exact hlt

/-- Every nonnegative source radius has positive conformal-time Friedmann
potential along a full expanding history. -/
theorem expanding_history_potential_positive
    {m k Λ : ℝ} (hm : 0 < m)
    (h : ExpandingRadiationHistory m k Λ) :
    ∀ R : ℝ, 0 ≤ R → 0 < radiationPotential m k Λ R := by
  intro R hR
  rcases eq_or_lt_of_le hR with hzero | hpos
  · subst R
    simp [radiationPotential]
    positivity
  · obtain ⟨t, hbt, htR⟩ :=
      expanding_history_attains_positive_radius h hpos
    have heq := h.friedmann_proper_time t hbt
    rw [htR] at heq
    rw [← heq]
    have hderiv := h.increasing_after_bang t hbt
    positivity

/-- Necessary direction of the source's global endpoint criterion, derived
from the actual proper-time Friedmann equation rather than assuming the
polynomial's positivity. -/
theorem expanding_history_requires_strict_threshold
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 ≤ k) (hΛ : 0 < Λ)
    (h : ExpandingRadiationHistory m k Λ) :
    m * Λ > 9 / 4 * k^2 :=
  (radiation_potential_pos_iff_threshold m k Λ hk hΛ).mp
    (expanding_history_potential_positive hm h)

end Continuance.ReciprocalRadiation
