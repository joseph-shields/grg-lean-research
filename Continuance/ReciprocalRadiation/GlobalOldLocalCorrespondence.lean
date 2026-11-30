import Continuance.ReciprocalRadiation.OldConformalEndpoint

/-!
# PUB07: identify the local signed solution with the explicit old history

The proof uses backward ODE uniqueness on a short old-side interval ending
at the finite conformal future. It identifies scalar homogeneous solutions;
it does not assert any metric or matter-field crossover.
-/

namespace Continuance.ReciprocalRadiation

private theorem shifted_signed_hasDerivAt
    {s : ℝ → ℝ} {m k Λ E η : ℝ}
    (hs : HasDerivAt s (signedInverseField m k Λ (s (η - E))) (η - E)) :
    HasDerivAt (fun ξ => s (ξ - E))
      (signedInverseField m k Λ (s (η - E))) η := by
  have hshift : HasDerivAt (fun ξ : ℝ => ξ - E) 1 η := by
    simpa using (hasDerivAt_id η).sub_const E
  convert hs.comp η hshift using 1
  · funext ξ
    rfl
  · ring

/-- A local signed scalar continuation can be selected to coincide with the
specified explicit supercritical old branch on a nonempty old-side interval. -/
theorem supercritical_global_old_matches_local_signed
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ (s : ℝ → ℝ) (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧
      δ < ε ∧ δ < supercriticalConformalEndpoint m k Λ t₀ ∧
      s 0 = 0 ∧
      (∀ x ∈ Set.Ioo (-ε) ε,
        HasDerivAt s (signedInverseField m k Λ (s x)) x) ∧
      (∀ x ∈ Set.Ioo (-ε) 0, 0 < s x) ∧
      (∀ x ∈ Set.Ioo 0 ε, s x < 0) ∧
      (∀ η ∈ Set.Icc
        (supercriticalConformalEndpoint m k Λ t₀ - δ)
        (supercriticalConformalEndpoint m k Λ t₀),
        oldEndpointInverseScale m k Λ t₀ η =
          s (η - supercriticalConformalEndpoint m k Λ t₀)) := by
  let E := supercriticalConformalEndpoint m k Λ t₀
  let f := oldEndpointInverseScale m k Λ t₀
  obtain ⟨s, ε, hε, hs0, hsLocal, hsOld, hsNext⟩ :=
    signed_inverse_local_crossing (m := m) (k := k) hΛ
  let g : ℝ → ℝ := fun η => s (η - E)
  have hE : 0 < E := supercritical_conformal_endpoint_pos
    hm hk hΛ hthreshold ht₀
  have hfE : f E = 0 := old_endpoint_inverse_scale_at_endpoint m k Λ t₀
  have hgE : g E = 0 := by simp [g, hs0]
  have hOldLeft : HasDerivWithinAt f
      (signedInverseField m k Λ (f E)) (Set.Iic E) E := by
    have hbase := old_endpoint_inverse_scale_left_derivative
      hm hk hΛ hthreshold ht₀
    simpa [f, E, hfE, signed_inverse_field_zero
      (m := m) (k := k) (le_of_lt hΛ)] using hbase
  have hfcont : ContinuousWithinAt f (Set.Iic E) E :=
    hOldLeft.continuousWithinAt
  have hzero_mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := by
    constructor <;> linarith
  have hscont : ContinuousAt s 0 := (hsLocal 0 hzero_mem).1.continuousAt
  have hgcont : ContinuousAt g E := by
    have hshift : Filter.Tendsto (fun η : ℝ => η - E) (nhds E) (nhds 0) := by
      have hc : ContinuousAt (fun η : ℝ => η - E) E := by fun_prop
      simpa using hc.tendsto
    have hcomp := hscont.tendsto.comp hshift
    simpa [ContinuousAt, g, hs0, Function.comp_def] using hcomp
  obtain ⟨K, U, hU, hLip⟩ :=
    ContDiffAt.exists_lipschitzOnWith
      (signed_inverse_field_contDiffAt_zero (m := m) (k := k) hΛ)
  have hstayf : {η : ℝ | f η ∈ U} ∈ nhdsWithin E (Set.Iic E) :=
    hfcont.eventually (by simpa [hfE] using hU)
  have hstayg : {η : ℝ | g η ∈ U} ∈ nhds E :=
    hgcont.eventually (by simpa [hgE] using hU)
  obtain ⟨δf, hδf, hballf⟩ := Metric.mem_nhdsWithin_iff.mp hstayf
  obtain ⟨δg, hδg, hballg⟩ := Metric.mem_nhds_iff.mp hstayg
  let δ := min (ε / 2) (min (E / 2) (min (δf / 2) (δg / 2)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδε : δ < ε := by
    have := min_le_left (ε / 2) (min (E / 2) (min (δf / 2) (δg / 2)))
    dsimp [δ]
    linarith
  have hδE : δ < E := by
    have := min_le_right (ε / 2) (min (E / 2) (min (δf / 2) (δg / 2)))
    have := min_le_left (E / 2) (min (δf / 2) (δg / 2))
    dsimp [δ]
    linarith
  have hδf' : δ < δf := by
    have h1 := min_le_right (ε / 2) (min (E / 2) (min (δf / 2) (δg / 2)))
    have h2 := min_le_right (E / 2) (min (δf / 2) (δg / 2))
    have h3 := min_le_left (δf / 2) (δg / 2)
    dsimp [δ]
    linarith
  have hδg' : δ < δg := by
    have h1 := min_le_right (ε / 2) (min (E / 2) (min (δf / 2) (δg / 2)))
    have h2 := min_le_right (E / 2) (min (δf / 2) (δg / 2))
    have h3 := min_le_right (δf / 2) (δg / 2)
    dsimp [δ]
    linarith
  let a := E - δ
  have ha : 0 < a := by dsimp [a]; linarith
  have hae : a < E := by dsimp [a]; linarith
  have hshift_mem (η : ℝ) (hη : η ∈ Set.Icc a E) :
      η - E ∈ Set.Ioo (-ε) ε := by
    rcases hη with ⟨hlo, hhi⟩
    constructor <;> dsimp [a] at hlo <;> linarith
  have hOldDeriv (η : ℝ) (hη : η ∈ Set.Ioo a E) :
      HasDerivAt f (signedInverseField m k Λ (f η)) η := by
    exact old_endpoint_inverse_scale_interior_deriv hm hk hΛ hthreshold
      ht₀ ⟨lt_trans ha hη.1, hη.2⟩
  have hNewDeriv (η : ℝ) (hη : η ∈ Set.Icc a E) :
      HasDerivAt g (signedInverseField m k Λ (g η)) η := by
    exact shifted_signed_hasDerivAt (hsLocal (η - E) (hshift_mem η hη)).1
  have hOldCont : ContinuousOn f (Set.Icc a E) := by
    intro η hη
    by_cases hηE : η = E
    · subst η
      exact hfcont.mono (fun x hx => hx.2)
    · have hη' : η ∈ Set.Ioo 0 E :=
        ⟨lt_of_lt_of_le ha hη.1, lt_of_le_of_ne hη.2 hηE⟩
      exact (old_endpoint_inverse_scale_interior_deriv hm hk hΛ hthreshold
        ht₀ hη').continuousAt.continuousWithinAt
  have hNewCont : ContinuousOn g (Set.Icc a E) := by
    intro η hη
    exact (hNewDeriv η hη).continuousAt.continuousWithinAt
  have hstayOld (η : ℝ) (hη : η ∈ Set.Ioc a E) : f η ∈ U := by
    apply hballf
    constructor
    · rw [Metric.mem_ball, Real.dist_eq]
      have habs : |η - E| < δf := abs_lt.mpr (by constructor <;> linarith [hη.1, hη.2])
      simpa using habs
    · exact hη.2
  have hstayNew (η : ℝ) (hη : η ∈ Set.Ioc a E) : g η ∈ U := by
    apply hballg
    rw [Metric.mem_ball, Real.dist_eq]
    have habs : |η - E| < δg := abs_lt.mpr (by constructor <;> linarith [hη.1, hη.2])
    simpa using habs
  have hOldWithin (η : ℝ) (hη : η ∈ Set.Ioc a E) :
      HasDerivWithinAt f (signedInverseField m k Λ (f η)) (Set.Iic η) η := by
    by_cases hηE : η = E
    · subst η
      exact hOldLeft
    · exact (hOldDeriv η ⟨hη.1, lt_of_le_of_ne hη.2 hηE⟩).hasDerivWithinAt
  have hNewWithin (η : ℝ) (hη : η ∈ Set.Ioc a E) :
      HasDerivWithinAt g (signedInverseField m k Λ (g η)) (Set.Iic η) η :=
    (hNewDeriv η ⟨le_of_lt hη.1, hη.2⟩).hasDerivWithinAt
  have heq := ODE_solution_unique_of_mem_Icc_left
    (v := fun _ x => signedInverseField m k Λ x)
    (s := fun _ => U) (K := K)
    (a := a) (b := E) (f := f) (g := g)
    (fun η _ => hLip) hOldCont hOldWithin hstayOld
    hNewCont hNewWithin hstayNew (hfE.trans hgE.symm)
  exact ⟨s, ε, δ, hε, hδ, hδε, hδE, hs0,
    (fun x hx => (hsLocal x hx).1), hsOld, hsNext, heq⟩

end Continuance.ReciprocalRadiation
