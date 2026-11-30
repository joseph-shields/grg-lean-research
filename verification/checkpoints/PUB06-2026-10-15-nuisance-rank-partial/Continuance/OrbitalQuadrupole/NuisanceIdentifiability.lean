import Continuance.OrbitalQuadrupole.MatchedReversal

/-!
# PUB06 Proposition 7.1: nuisance elimination, identifiability part

The source's whitening map is injective. Its orthogonal residual projector has
kernel exactly the whitened nuisance-column space. Those two properties suffice
for the rank/identifiability equivalence; no noise law is used in this step.
-/

namespace Continuance.OrbitalQuadrupole
open Module

variable {Y Θ : Type*}
  [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup Θ] [Module ℝ Θ]

/-- A tensor coefficient is identifiable despite unrestricted nuisance
coefficients if equality of complete ideal records forces its equality. -/
def NuisanceIdentifiable
    (D : (Fin 5 → ℝ) →ₗ[ℝ] Y) (B : Θ →ₗ[ℝ] Y) : Prop :=
  ∀ q r θ η, D q + B θ = D r + B η → q = r

/-- The source's residual projector removes precisely the nuisance range.
For the actual orthogonal projector off `im(LB)`, this is its kernel theorem. -/
def RemovesExactlyNuisance
    (P : Y →ₗ[ℝ] Y) (B : Θ →ₗ[ℝ] Y) : Prop :=
  ∀ y, P y = 0 ↔ ∃ θ, B θ = y

theorem nuisance_identifiable_iff_projected_injective
    (D : (Fin 5 → ℝ) →ₗ[ℝ] Y)
    (B : Θ →ₗ[ℝ] Y) (P : Y →ₗ[ℝ] Y)
    (hP : RemovesExactlyNuisance P B) :
    NuisanceIdentifiable D B ↔
      Function.Injective (P.comp D) := by
  constructor
  · intro hident q r h
    have hz : P (D (q-r)) = 0 := by
      simpa [map_sub] using sub_eq_zero.mpr h
    obtain ⟨θ, hθ⟩ := (hP (D (q-r))).mp hz
    apply hident q r 0 θ
    simp only [map_zero, add_zero, map_sub] at hθ ⊢
    simpa [add_comm] using (sub_eq_iff_eq_add.mp hθ.symm)
  · intro hA q r θ η heq
    have hkill (t : Θ) : P (B t) = 0 :=
      (hP (B t)).mpr ⟨t, rfl⟩
    have hp := congrArg P heq
    simp only [map_add, hkill, add_zero] at hp
    exact hA hp

/-- An invertible whitening map preserves the equality of full signal and
nuisance records. -/
theorem nuisance_identifiable_iff_whitened
    (D : (Fin 5 → ℝ) →ₗ[ℝ] Y)
    (B : Θ →ₗ[ℝ] Y) (L : Y ≃ₗ[ℝ] Y) :
    NuisanceIdentifiable D B ↔
      NuisanceIdentifiable (L.toLinearMap.comp D)
        (L.toLinearMap.comp B) := by
  constructor
  · intro h q r θ η heq
    apply h q r θ η
    apply L.injective
    simpa only [map_add, LinearMap.comp_apply, LinearEquiv.coe_coe] using heq
  · intro h q r θ η heq
    apply h q r θ η
    simpa only [map_add, LinearMap.comp_apply, LinearEquiv.coe_coe]
      using congrArg L heq

/-- Since the tensor coordinate domain is exactly five-dimensional, full
column rank and injectivity of the projected design are equivalent. -/
theorem projected_injective_iff_rank_five
    (A : (Fin 5 → ℝ) →ₗ[ℝ] Y) :
    Function.Injective A ↔ finrank ℝ (LinearMap.range A) = 5 := by
  have hdim : finrank ℝ (Fin 5 → ℝ) = 5 := by simp
  constructor
  · intro hinj
    rw [LinearMap.finrank_range_of_inj hinj, hdim]
  · intro hrank
    have hnull := A.finrank_range_add_finrank_ker
    rw [hrank, hdim] at hnull
    have hkdim : finrank ℝ (LinearMap.ker A) = 0 := by omega
    have hker : LinearMap.ker A = ⊥ :=
      Submodule.finrank_eq_zero.mp hkdim
    exact LinearMap.ker_eq_bot.mp hker

/-- The manuscript's rank-five identifiability criterion for an invertibly
whitened measurement and a projector removing exactly the whitened nuisance
columns. Orthogonality of the projector is needed later for covariance. -/
theorem nuisance_identifiable_iff_rank_five
    (D : (Fin 5 → ℝ) →ₗ[ℝ] Y)
    (B : Θ →ₗ[ℝ] Y) (L : Y ≃ₗ[ℝ] Y)
    (P : Y →ₗ[ℝ] Y)
    (hP : RemovesExactlyNuisance P (L.toLinearMap.comp B)) :
    NuisanceIdentifiable D B ↔
      finrank ℝ (LinearMap.range
        (P.comp (L.toLinearMap.comp D))) = 5 := by
  rw [nuisance_identifiable_iff_whitened D B L]
  exact (nuisance_identifiable_iff_projected_injective
    (L.toLinearMap.comp D) (L.toLinearMap.comp B) P hP).trans
    (projected_injective_iff_rank_five _)

/-- The data-only profiled linear estimator associated with a chosen left
inverse of the projected design. The source uses the least-squares choice
`A⁺`; identifying that choice and its covariance is further work. -/
def profiledEstimate
    (L P : Y →ₗ[ℝ] Y)
    (Aleft : Y →ₗ[ℝ] (Fin 5 → ℝ))
    (z : Y) : Fin 5 → ℝ :=
  Aleft (P (L z))

/-- Exact nuisance cancellation and data-only reconstruction for any left
inverse of the projected design. -/
theorem profiled_estimate_noisy_eq
    (D : (Fin 5 → ℝ) →ₗ[ℝ] Y)
    (B : Θ →ₗ[ℝ] Y) (L P : Y →ₗ[ℝ] Y)
    (Aleft : Y →ₗ[ℝ] (Fin 5 → ℝ))
    (hkill : ∀ θ, P (L (B θ)) = 0)
    (hleft : ∀ q, Aleft (P (L (D q))) = q)
    (q : Fin 5 → ℝ) (θ : Θ) (e : Y) :
    profiledEstimate L P Aleft (D q + B θ + e) =
      q + profiledEstimate L P Aleft e := by
  simp [profiledEstimate, map_add, hkill, hleft]

/-- Full rank supplies at least one data-only linear reconstruction after
projecting out the nuisance columns. It need not be the least-squares one. -/
theorem exists_profiled_left_inverse_of_rank_five
    (D : (Fin 5 → ℝ) →ₗ[ℝ] Y)
    (L P : Y →ₗ[ℝ] Y)
    (hrank : finrank ℝ (LinearMap.range
      (P.comp (L.comp D))) = 5) :
    ∃ Aleft : Y →ₗ[ℝ] (Fin 5 → ℝ),
      ∀ q, Aleft (P (L (D q))) = q := by
  let A := P.comp (L.comp D)
  have hinj : Function.Injective A :=
    (projected_injective_iff_rank_five A).mpr hrank
  obtain ⟨Aleft, hleft⟩ :=
    A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨Aleft, ?_⟩
  intro q
  have h := LinearMap.congr_fun hleft q
  simpa [A] using h

/-- If the nuisance columns reproduce every tensor column, the tensor is
unidentifiable even if the original design is perfectly conditioned. -/
theorem nuisance_overlap_destroys_identifiability
    (D : (Fin 5 → ℝ) →ₗ[ℝ] Y) :
    ¬ NuisanceIdentifiable D D := by
  intro hident
  let q : Fin 5 → ℝ := fun i => if i = 0 then 1 else 0
  have hq : q ≠ 0 := by
    intro hz
    have h := congrFun hz (0 : Fin 5)
    norm_num [q] at h
  have heq : D q + D (0 : Fin 5 → ℝ) =
      D (0 : Fin 5 → ℝ) + D q := by
    simp
  exact hq (hident q 0 0 q heq)

end Continuance.OrbitalQuadrupole
