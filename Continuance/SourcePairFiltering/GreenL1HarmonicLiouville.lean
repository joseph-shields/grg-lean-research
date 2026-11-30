import Continuance.SourcePairFiltering.GreenL1FourierAction

/-!
# PUB04: weak harmonic L¹ Liouville step

A continuous complex field is determined by its integrals against complex
Schwartz tests. This is the local uniqueness bridge for the classical Fourier
transform of an integrable harmonic field.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory FourierTransform TemperedDistribution
open scoped ContDiff SchwartzMap RealInnerProductSpace

noncomputable section

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev TD := 𝓢'(E3, ℂ)
private abbrev RM := Matrix (Fin 240) (Fin 240) ℝ

/-- A continuous complex spatial field with zero pairing against every
Schwartz test vanishes at every point. -/
theorem continuous_complex_zero_of_schwartz_integrals_zero
    (F : E3 → ℂ) (hF : Continuous F)
    (hzero : ∀ φ : 𝓢(E3, ℂ), (∫ x : E3, φ x * F x) = 0) :
    F = 0 := by
  have hae : ∀ᵐ x ∂(volume : Measure E3), F x = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hF.locallyIntegrable
    intro g hg hs
    let q : E3 → ℂ := Complex.ofRealCLM ∘ g
    have hqdiff : ContDiff ℝ ∞ q := by
      dsimp [q]
      fun_prop
    have hqsupp : HasCompactSupport q := hs.comp_left rfl
    let φ : 𝓢(E3, ℂ) := hqsupp.toSchwartzMap hqdiff
    have hh := hzero φ
    simpa [φ, q, smul_eq_mul] using hh
  exact (hF.ae_eq_iff_eq volume continuous_zero).mp hae

/-- A continuous Fourier field cannot be supported only at the single zero
frequency if its squared-frequency product vanishes. -/
theorem continuous_complex_zero_of_squared_product_zero
    (F : E3 → ℂ) (hF : Continuous F)
    (hprod : ∀ ξ : E3, (‖ξ‖ ^ 2 : ℝ) * F ξ = 0) :
    F = 0 := by
  have hae : ∀ᵐ ξ ∂(volume : Measure E3), F ξ = 0 := by
    filter_upwards [(Set.countable_singleton (0 : E3)).ae_notMem
      (volume : Measure E3)] with ξ hξ
    have hξ0 : ξ ≠ 0 := by simpa using hξ
    have hnorm : (‖ξ‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ0)
    exact (mul_eq_zero.mp (hprod ξ)).resolve_left (by exact_mod_cast hnorm)
  exact (hF.ae_eq_iff_eq volume continuous_zero).mp hae

/-- A squared-frequency multiplier equation eliminates any tempered
distribution whose Fourier transform acts through a continuous field. -/
theorem continuous_fourier_zero_of_squared_multiplier
    (u : TD) (F : E3 → ℂ) (hF : Continuous F)
    (haction : ∀ φ : 𝓢(E3, ℂ), (𝓕 u) φ =
      ∫ ξ : E3, F ξ * φ ξ)
    (hmult : fourierMultiplierCLM ℂ
      (fun ξ : E3 => Complex.ofReal (‖ξ‖ ^ 2)) u = 0) :
    F = 0 := by
  have hFourier : smulLeftCLM ℂ
      (fun ξ : E3 => Complex.ofReal (‖ξ‖ ^ 2)) (𝓕 u) = 0 := by
    have hh := congrArg (fun t : TD => 𝓕 t) hmult
    simpa [fourierMultiplierCLM_apply, fourier_fourierInv_eq] using hh
  have hzero : ∀ φ : 𝓢(E3, ℂ),
      (∫ ξ : E3, φ ξ * ((‖ξ‖ ^ 2 : ℝ) * F ξ)) = 0 := by
    intro φ
    have hg : (fun ξ : E3 => Complex.ofReal (‖ξ‖ ^ 2)).HasTemperateGrowth := by
      fun_prop
    have hh := congrArg (fun t : TD => t φ) hFourier
    simp only [smulLeftCLM_apply_apply, zero_apply] at hh
    rw [haction] at hh
    simp only [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul] at hh
    convert hh using 1
    apply integral_congr_ae
    filter_upwards with ξ
    ring
  have hprodCont : Continuous (fun ξ : E3 => (‖ξ‖ ^ 2 : ℝ) * F ξ) := by
    fun_prop
  have hprod := continuous_complex_zero_of_schwartz_integrals_zero
    (fun ξ : E3 => (‖ξ‖ ^ 2 : ℝ) * F ξ) hprodCont hzero
  apply continuous_complex_zero_of_squared_product_zero F hF
  intro ξ
  exact congrFun hprod ξ

/-- No nonzero L¹ tempered distribution lies in the kernel of the
squared-frequency Fourier multiplier. -/
theorem l1_squared_frequency_multiplier_unique
    (f : Lp ℂ 1 (volume : Measure E3))
    (hmult : fourierMultiplierCLM ℂ
      (fun ξ : E3 => Complex.ofReal (‖ξ‖ ^ 2))
      (Lp.toTemperedDistribution f : TD) = 0) :
    (Lp.toTemperedDistribution f : TD) = 0 := by
  have hF : (Real.Lp.fourierTransform f : E3 → ℂ) = 0 :=
    continuous_fourier_zero_of_squared_multiplier
      (Lp.toTemperedDistribution f : TD)
      (Real.Lp.fourierTransform f : E3 → ℂ)
      (Real.Lp.fourierTransform f).continuous
      (l1_fourier_tempered_action f) hmult
  have hFourier : 𝓕 (Lp.toTemperedDistribution f : TD) = 0 := by
    ext φ
    rw [l1_fourier_tempered_action]
    change (∫ ξ : E3, Real.Lp.fourierTransform f ξ * φ ξ) = 0
    simp [congrFun hF]
  have hh := congrArg (fun t : TD => 𝓕⁻ t) hFourier
  simpa [fourierInv_fourier_eq] using hh

/-- For a globally L¹ same-source competitor, the actual massless projected
sector vanishes as a tempered distribution. -/
theorem root_l1_same_source_zero_projected_zero
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240, Integrable (fun x : E3 => (D x i j : ℂ)) volume)
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand ψ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * ψ 0)
    (i j : Fin 240) :
    projectedTempered (rootIntegrableMatrixTempered D hD) 0 i j = 0 := by
  have hmult := root_l1_same_source_zero_frequency_square_zero
    D hD mu eta hmu heta hsource i j
  rw [root_projected_entry_tempered_eq] at hmult ⊢
  exact l1_squared_frequency_multiplier_unique
    (Integrable.toL1
      (fun x : E3 => ((rootTableProjector 0 * D x) i j : ℂ))
      (root_projected_entry_integrable D hD 0 i j)) hmult

/-- The full tempered matrix difference vanishes in the stated global L¹
same-source class. This is a distributional uniqueness conclusion. -/
theorem root_l1_same_source_tempered_matrix_zero
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240, Integrable (fun x : E3 => (D x i j : ℂ)) volume)
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand ψ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * ψ 0) :
    rootIntegrableMatrixTempered D hD = 0 :=
  root_tempered_matrix_zero_of_zero_mode mu eta hmu heta
    (rootIntegrableMatrixTempered D hD)
    (root_l1_same_source_weak_matrix_zero D hD mu eta hmu heta hsource)
    (root_l1_same_source_zero_projected_zero D hD mu eta hmu heta hsource)

/-- The same-source globally L¹ difference vanishes almost everywhere in
each original real matrix entry. -/
theorem root_l1_same_source_entry_ae_zero
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240, Integrable (fun x : E3 => (D x i j : ℂ)) volume)
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand ψ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * ψ 0)
    (i j : Fin 240) :
    ∀ᵐ x ∂(volume : Measure E3), D x i j = 0 := by
  have hmatrix := root_l1_same_source_tempered_matrix_zero
    D hD mu eta hmu heta hsource
  have hentry := congrArg
    (fun M : Matrix (Fin 240) (Fin 240) TD => M i j) hmatrix
  change integrableRealTempered (fun x : E3 => D x i j) (hD i j) = 0 at hentry
  let f : Lp ℂ 1 (volume : Measure E3) :=
    Integrable.toL1 (fun x : E3 => (D x i j : ℂ)) (hD i j)
  have hf0 : f = 0 := by
    have hker := MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot
      (F := ℂ) (μ := (volume : Measure E3)) (p := 1)
    have hmem : f ∈ (MeasureTheory.Lp.toTemperedDistributionCLM ℂ
        (volume : Measure E3) 1).ker := by
      simpa [f, integrableRealTempered] using hentry
    rw [hker] at hmem
    simpa using hmem
  have hae : ∀ᵐ x ∂(volume : Measure E3), (D x i j : ℂ) = 0 := by
    have hf_ae : ∀ᵐ x ∂(volume : Measure E3), (f x : ℂ) = 0 := by
      simp [hf0]
    filter_upwards [Integrable.coeFn_toL1 (hD i j), hf_ae] with x hx hfx
    exact hx.symm.trans hfx
  filter_upwards [hae] with x hx
  exact_mod_cast hx

/-- Matrix-level almost-everywhere uniqueness of the globally L¹
same-source competitor difference. -/
theorem root_l1_same_source_matrix_ae_zero
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240, Integrable (fun x : E3 => (D x i j : ℂ)) volume)
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand ψ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * ψ 0) :
    ∀ᵐ x ∂(volume : Measure E3), D x = 0 := by
  have hall : ∀ᵐ x ∂(volume : Measure E3),
      ∀ i j : Fin 240, D x i j = 0 :=
    Filter.eventually_all.mpr (fun i =>
      Filter.eventually_all.mpr (fun j =>
        root_l1_same_source_entry_ae_zero D hD mu eta hmu heta hsource i j))
  filter_upwards [hall] with x hx
  ext i j
  exact hx i j

/-- In the declared globally L¹ difference class, a same-source competing
point kernel equals the concrete Green kernel almost everywhere. -/
theorem root_l1_admissible_point_source_unique_ae
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240, Integrable (fun x : E3 => (D x i j : ℂ)) volume)
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand ψ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * ψ 0) :
    ∀ᵐ x ∂(volume : Measure E3),
      rootGreenMatrix mu eta ‖x‖ + D x = rootGreenMatrix mu eta ‖x‖ := by
  filter_upwards [root_l1_same_source_matrix_ae_zero
    D hD mu eta hmu heta hsource] with x hx
  simp [hx]

/-- A continuous representative of a globally L¹ same-source difference is
fixed pointwise by its almost-everywhere uniqueness. This requires continuity
of the difference, not two spatial derivatives. -/
theorem root_l1_continuous_same_source_matrix_zero
    (D : E3 → RM) (hcont : Continuous D)
    (hD : ∀ i j : Fin 240, Integrable (fun x : E3 => (D x i j : ℂ)) volume)
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand ψ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * ψ 0) :
    ∀ x : E3, D x = 0 := by
  have hae := root_l1_same_source_matrix_ae_zero
    D hD mu eta hmu heta hsource
  have hpoint : D = 0 :=
    (hcont.ae_eq_iff_eq (volume : Measure E3) continuous_zero).mp hae
  intro x
  exact congrFun hpoint x

/-- The same-source point kernel equals the concrete kernel at every point
when its globally L¹ difference has a continuous representative. -/
theorem root_l1_continuous_admissible_point_source_unique
    (D : E3 → RM) (hcont : Continuous D)
    (hD : ∀ i j : Fin 240, Integrable (fun x : E3 => (D x i j : ℂ)) volume)
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand ψ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * ψ 0) :
    ∀ x : E3,
      rootGreenMatrix mu eta ‖x‖ + D x = rootGreenMatrix mu eta ‖x‖ := by
  intro x
  rw [root_l1_continuous_same_source_matrix_zero
    D hcont hD mu eta hmu heta hsource x]
  simp

/-- Continuity only away from the source still selects the unique pointwise
representative at every non-source point. No value at the source is fixed. -/
theorem root_l1_off_source_continuous_unique
    (D : E3 → RM)
    (hcont : ContinuousOn D ({(0 : E3)}ᶜ))
    (hD : ∀ i j : Fin 240, Integrable (fun x : E3 => (D x i j : ℂ)) volume)
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand ψ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * ψ 0) :
    ∀ x : E3, x ≠ 0 → D x = 0 := by
  have hae := root_l1_same_source_matrix_ae_zero
    D hD mu eta hmu heta hsource
  have hzero : Set.EqOn D 0 ({(0 : E3)}ᶜ) :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq
      (ae_restrict_of_ae hae) isOpen_compl_singleton hcont continuousOn_const
  intro x hx
  exact hzero (by simpa using hx)

/-- A matrix field supported at one spatial point vanishes almost everywhere.
It illustrates why distributional uniqueness identifies functions only up to
almost-everywhere equality. -/
theorem point_spike_matrix_ae_zero (x₀ : E3) (A : RM) :
    ∀ᵐ x ∂(volume : Measure E3), (if x = x₀ then A else 0) = 0 := by
  filter_upwards [(Set.countable_singleton x₀).ae_notMem
    (volume : Measure E3)] with x hx
  have hx₀ : x ≠ x₀ := by simpa using hx
  simp [hx₀]

/-- A nonzero one-point change remains pointwise visible at that point. -/
theorem point_spike_matrix_nonzero_at (x₀ : E3) (A : RM) (hA : A ≠ 0) :
    (if x₀ = x₀ then A else 0) ≠ 0 := by
  simpa using hA

/-- The same one-point change contributes zero to every spatial Schwartz
pairing, so it is invisible to the distributional point-source equation. -/
theorem point_spike_matrix_weak_zero (x₀ : E3) (A : RM)
    (φ : 𝓢(E3, ℂ)) (i j : Fin 240) :
    (∫ x : E3, φ x * ((if x = x₀ then A else 0) i j : ℂ)) = 0 := by
  have hae := point_spike_matrix_ae_zero x₀ A
  calc
    (∫ x : E3, φ x * ((if x = x₀ then A else 0) i j : ℂ)) =
        ∫ x : E3, (0 : ℂ) := by
          apply integral_congr_ae
          filter_upwards [hae] with x hx
          simp [hx]
    _ = 0 := by simp

end

end Continuance.SourcePairFiltering
