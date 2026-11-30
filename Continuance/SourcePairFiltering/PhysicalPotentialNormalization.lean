import Continuance.SourcePairFiltering.PhysicalFormFactor
import Continuance.SourcePairFiltering.SharpContrast

/-!
# PUB04: ideal potential and class-contrast normalization

The manuscript defines pair potential with a common fixed coupling and uses
class preparations whose signed response isolates one graph sector. These
definitions bind that ideal potential convention to the checked physical
finite-source graph response. An experimental realization of the potential
and of the stated source profiles is a separate physical question.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory Metric

/-- Every entry of the concrete 240-root spectral kernel is the printed
five-class response divided by the number of labels. -/
theorem root_spectral_kernel_class_entry
    (spectral : Fin 5 → ℝ) (i j : Fin 240) :
    240 * (spectralKernel rootTableProjector spectral) i j =
      classResponse rootClassCoefficient spectral (rootRelation i j) := by
  change 240 * (∑ l : Fin 5,
      spectral l * (rootClassCoefficient l (rootRelation i j) / 240)) =
    ∑ l : Fin 5, rootClassCoefficient l (rootRelation i j) * spectral l
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- The coefficient vector of the pinned physical response. -/
noncomputable def rootPhysicalCoefficient
    (rhoA rhoB : ℝ → ℝ) (mu eta R a b : ℝ) (l : Fin 5) : ℝ :=
  rootPinningFactor a l *
    (twoSphericalDensityConvolution rhoA rhoB
      (rootScreeningRate mu eta l) R /
        (4 * Real.pi * (1 + eta * rootLaplacianEigenvalue l))) *
      rootPinningFactor b l

/-- The pinned physical source-pair matrix has the stated coefficient vector. -/
theorem root_pinned_physical_spectral_expansion
    (rhoA rhoB : ℝ → ℝ) (mu eta R a b : ℝ) :
    rootPinningProfile a * rootPhysicalResponseKernel rhoA rhoB mu eta R *
      rootPinningProfile b =
    spectralKernel rootTableProjector
      (rootPhysicalCoefficient rhoA rhoB mu eta R a b) := by
  rw [root_pinning_profile_expansion a, root_pinning_profile_expansion b]
  exact spectral_kernel_sandwich rootTableProjector
    root_table_projector_orthogonal
    (rootPinningFactor a)
    (fun l => twoSphericalDensityConvolution rhoA rhoB
      (rootScreeningRate mu eta l) R /
        (4 * Real.pi * (1 + eta * rootLaplacianEigenvalue l)))
    (rootPinningFactor b)

/-- The source's ideal finite-source pair-potential convention: the Green
matrix is converted back to the dimensionless kernel by `4πR`, and the
manuscript's `Y = 240 K` supplies the label factor. -/
noncomputable def rootPhysicalPairPotential
    (rhoA rhoB : ℝ → ℝ) (mu eta R a b coupling : ℝ)
    (i j : Fin 240) : ℝ :=
  coupling * (4 * Real.pi * 240) *
    (rootPinningProfile a * rootPhysicalResponseKernel rhoA rhoB mu eta R *
      rootPinningProfile b) i j

/-- The dimensionless finite-source graph kernel in the manuscript's
`V = C Y/R`, `Y = 240 K` convention. -/
noncomputable def rootPhysicalDimensionlessKernel
    (rhoA rhoB : ℝ → ℝ) (mu eta R a b : ℝ) :
    Matrix (Fin 240) (Fin 240) ℝ :=
  (4 * Real.pi * R) •
    (rootPinningProfile a * rootPhysicalResponseKernel rhoA rhoB mu eta R *
      rootPinningProfile b)

theorem root_physical_pair_potential_source_normalization
    (rhoA rhoB : ℝ → ℝ) (mu eta R a b coupling : ℝ)
    (hR : R ≠ 0) (i j : Fin 240) :
    rootPhysicalPairPotential rhoA rhoB mu eta R a b coupling i j =
      coupling / R *
        (240 * rootPhysicalDimensionlessKernel rhoA rhoB mu eta R a b i j) := by
  unfold rootPhysicalPairPotential rootPhysicalDimensionlessKernel
  simp only [Matrix.smul_apply, smul_eq_mul]
  field_simp [hR]

/-- The corresponding ideal potential is constant on every root relation. -/
noncomputable def rootPhysicalClassPotential
    (rhoA rhoB : ℝ → ℝ) (mu eta R a b coupling : ℝ)
    (s : Fin 5) : ℝ :=
  coupling * (4 * Real.pi) *
    classResponse rootClassCoefficient
      (rootPhysicalCoefficient rhoA rhoB mu eta R a b) s

theorem root_physical_pair_potential_class_value
    (rhoA rhoB : ℝ → ℝ) (mu eta R a b coupling : ℝ)
    (i j : Fin 240) :
    rootPhysicalPairPotential rhoA rhoB mu eta R a b coupling i j =
      rootPhysicalClassPotential rhoA rhoB mu eta R a b coupling
        (rootRelation i j) := by
  rw [rootPhysicalPairPotential, rootPhysicalClassPotential,
    root_pinned_physical_spectral_expansion]
  rw [← root_spectral_kernel_class_entry]
  ring

/-- The concrete lift to 240 source-label pairs has exactly the specified
class totals, using the checked population of every root relation. -/
theorem root_class_preparation_relation_total
    (probability : Fin 5 → ℝ) (s : Fin 5) :
    rootRelationTotal rootRelation
      (classPreparation rootRelation rootClassPopulation probability) s =
      probability s := by
  have hpop : (rootClassPopulation s : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (root_class_population_positive s))
  unfold rootRelationTotal
  have hrow (i : Fin 240) :
      (∑ j ∈ Finset.univ with rootRelation i j = s,
        classPreparation rootRelation rootClassPopulation probability i j) =
        probability s / 240 := by
    have hentry (j : Fin 240)
        (hj : j ∈ Finset.univ.filter (fun j => rootRelation i j = s)) :
        classPreparation rootRelation rootClassPopulation probability i j =
          probability s / (240 * (rootClassPopulation s : ℝ)) := by
      simp [classPreparation, (Finset.mem_filter.mp hj).2]
    simp_rw [Finset.sum_congr rfl hentry]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [root_all_row_populations]
    field_simp
  simp_rw [hrow]
  simp
  ring

/-- A class preparation's mean of the ideal potential. -/
noncomputable def rootPhysicalClassMean
    (rhoA rhoB : ℝ → ℝ) (mu eta R a b coupling : ℝ)
    (probability : Fin 5 → ℝ) : ℝ :=
  ∑ s, probability s *
    rootPhysicalClassPotential rhoA rhoB mu eta R a b coupling s

/-- The class mean is the actual mean of the pair-potential model under
the corresponding uniform-marginal joint preparation. -/
theorem root_physical_class_mean_eq_joint_mean
    (rhoA rhoB : ℝ → ℝ) (mu eta R a b coupling : ℝ)
    (probability : Fin 5 → ℝ) :
    rootPhysicalClassMean rhoA rhoB mu eta R a b coupling probability =
      ∑ i : Fin 240, ∑ j : Fin 240,
        classPreparation rootRelation rootClassPopulation probability i j *
          rootPhysicalPairPotential rhoA rhoB mu eta R a b coupling i j := by
  calc
    rootPhysicalClassMean rhoA rhoB mu eta R a b coupling probability =
        coupling * (4 * Real.pi) *
          (∑ s, probability s *
            classResponse rootClassCoefficient
              (rootPhysicalCoefficient rhoA rhoB mu eta R a b) s) := by
          unfold rootPhysicalClassMean rootPhysicalClassPotential
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          ring
    _ = coupling * (4 * Real.pi) *
          (∑ s,
            rootRelationTotal rootRelation
              (classPreparation rootRelation rootClassPopulation probability) s *
            classResponse rootClassCoefficient
              (rootPhysicalCoefficient rhoA rhoB mu eta R a b) s) := by
          simp_rw [root_class_preparation_relation_total]
    _ = coupling * (4 * Real.pi) *
          (∑ i : Fin 240, ∑ j : Fin 240,
            classPreparation rootRelation rootClassPopulation probability i j *
              classResponse rootClassCoefficient
                (rootPhysicalCoefficient rhoA rhoB mu eta R a b)
                (rootRelation i j)) := by
          exact congrArg (fun x : ℝ => coupling * (4 * Real.pi) * x)
            (root_joint_response_eq_relation_totals rootRelation
              (classPreparation rootRelation rootClassPopulation probability)
              (rootPhysicalCoefficient rhoA rhoB mu eta R a b)).symm
    _ = ∑ i : Fin 240, ∑ j : Fin 240,
          classPreparation rootRelation rootClassPopulation probability i j *
            rootPhysicalPairPotential rhoA rhoB mu eta R a b coupling i j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [root_physical_pair_potential_class_value]
          unfold rootPhysicalClassPotential
          ring

/-- A universal cancelling contrast isolates the same physical graph sector
in the two ideal mean potentials. -/
theorem root_physical_class_mean_contrast
    (rhoA rhoB : ℝ → ℝ) (mu eta R a b coupling contrast : ℝ)
    (l : Fin 5) (plus minus : Fin 5 → ℝ)
    (hresponse : ∀ spectral : Fin 5 → ℝ,
      (∑ s, (plus s - minus s) *
        classResponse rootClassCoefficient spectral s) =
        contrast * spectral l) :
    rootPhysicalClassMean rhoA rhoB mu eta R a b coupling plus -
      rootPhysicalClassMean rhoA rhoB mu eta R a b coupling minus =
      coupling * (4 * Real.pi) * contrast *
        rootPhysicalCoefficient rhoA rhoB mu eta R a b l := by
  simp only [rootPhysicalClassMean, rootPhysicalClassPotential]
  rw [← Finset.sum_sub_distrib]
  calc
    (∑ s, (plus s * (coupling * (4 * Real.pi) *
          classResponse rootClassCoefficient
            (rootPhysicalCoefficient rhoA rhoB mu eta R a b) s) -
        minus s * (coupling * (4 * Real.pi) *
          classResponse rootClassCoefficient
            (rootPhysicalCoefficient rhoA rhoB mu eta R a b) s))) =
        coupling * (4 * Real.pi) *
          (∑ s, (plus s - minus s) *
            classResponse rootClassCoefficient
              (rootPhysicalCoefficient rhoA rhoB mu eta R a b) s) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro s _
            ring
    _ = coupling * (4 * Real.pi) * contrast *
          rootPhysicalCoefficient rhoA rhoB mu eta R a b l := by
            rw [hresponse]
            ring

/-- The manuscript's ideal-potential normalization under an admissible
universal class contrast. This is the printed `R/(C D_l)` identity for the
defined physical graph response, with the common coupling explicitly nonzero. -/
theorem root_physical_ideal_potential_normalized
    (rhoA rhoB : ℝ → ℝ)
    (mu eta R supportA supportB a b coupling contrast : ℝ)
    (l : Fin 5) (plus minus : Fin 5 → ℝ)
    (hA : Measurable rhoA) (hB : Measurable rhoB)
    (hAn : (∫ x : EuclideanSpace ℝ (Fin 3), rhoA ‖x‖) = 1)
    (hBn : (∫ y : EuclideanSpace ℝ (Fin 3), rhoB ‖y‖) = 1)
    (hAs : ∀ r, supportA < r → rhoA r = 0)
    (hBs : ∀ r, supportB < r → rhoB r = 0)
    (hApos : ∀ r, 0 ≤ rhoA r) (hBpos : ∀ r, 0 ≤ rhoB r)
    (hmu : 0 ≤ mu) (heta : 0 ≤ eta)
    (hA0 : 0 ≤ supportA) (hB0 : 0 ≤ supportB)
    (ha : 0 < a) (hb : 0 < b) (hl : l ≠ 0)
    (hR : supportA + supportB < R)
    (hcoupling : coupling ≠ 0) (hcontrast : 0 < contrast)
    (hresponse : ∀ spectral : Fin 5 → ℝ,
      (∑ s, (plus s - minus s) *
        classResponse rootClassCoefficient spectral s) =
        contrast * spectral l) :
    0 < rootPhysicalAmplitude rhoA rhoB mu eta a b l ∧
      R / (coupling * contrast) *
        (rootPhysicalClassMean rhoA rhoB mu eta R a b coupling plus -
          rootPhysicalClassMean rhoA rhoB mu eta R a b coupling minus) =
        rootPhysicalAmplitude rhoA rhoB mu eta a b l *
          Real.exp (-rootScreeningRate mu eta l * R) := by
  have hsignal := root_physical_signal_positive_amplitude rhoA rhoB mu eta
    R supportA supportB a b l hA hB hAn hBn hAs hBs hApos hBpos
    hmu heta hA0 hB0 ha hb hl hR
  have hcoeff : rootSectorTraceFilter l
      (rootPinningProfile a * rootPhysicalResponseKernel rhoA rhoB mu eta R *
        rootPinningProfile b) =
      rootPhysicalCoefficient rhoA rhoB mu eta R a b l := by
    rw [root_pinned_physical_spectral_expansion]
    exact root_sector_trace_filter_extracts l _
  rw [hcoeff] at hsignal
  refine ⟨hsignal.1, ?_⟩
  rw [root_physical_class_mean_contrast rhoA rhoB mu eta R a b
    coupling contrast l plus minus hresponse]
  calc
    R / (coupling * contrast) *
        (coupling * (4 * Real.pi) * contrast *
          rootPhysicalCoefficient rhoA rhoB mu eta R a b l) =
      4 * Real.pi * R *
        rootPhysicalCoefficient rhoA rhoB mu eta R a b l := by
          field_simp [hcoupling, ne_of_gt hcontrast]
    _ = rootPhysicalAmplitude rhoA rhoB mu eta a b l *
          Real.exp (-rootScreeningRate mu eta l * R) := hsignal.2

/-- The manuscript's extremal preparations give a concrete positive contrast
and therefore satisfy its ideal normalized-potential identity. -/
theorem root_physical_extremal_potential_normalized
    (rhoA rhoB : ℝ → ℝ)
    (mu eta R supportA supportB a b coupling : ℝ)
    (l : Fin 5)
    (hA : Measurable rhoA) (hB : Measurable rhoB)
    (hAn : (∫ x : EuclideanSpace ℝ (Fin 3), rhoA ‖x‖) = 1)
    (hBn : (∫ y : EuclideanSpace ℝ (Fin 3), rhoB ‖y‖) = 1)
    (hAs : ∀ r, supportA < r → rhoA r = 0)
    (hBs : ∀ r, supportB < r → rhoB r = 0)
    (hApos : ∀ r, 0 ≤ rhoA r) (hBpos : ∀ r, 0 ≤ rhoB r)
    (hmu : 0 ≤ mu) (heta : 0 ≤ eta)
    (hA0 : 0 ≤ supportA) (hB0 : 0 ≤ supportB)
    (ha : 0 < a) (hb : 0 < b) (hl : l ≠ 0)
    (hR : supportA + supportB < R) (hcoupling : coupling ≠ 0) :
    0 < rootPhysicalAmplitude rhoA rhoB mu eta a b l ∧
      R / (coupling * rootMaxContrast l) *
        (rootPhysicalClassMean rhoA rhoB mu eta R a b coupling
            (rootExtremalPlus l) -
          rootPhysicalClassMean rhoA rhoB mu eta R a b coupling
            (rootExtremalMinus l)) =
        rootPhysicalAmplitude rhoA rhoB mu eta a b l *
          Real.exp (-rootScreeningRate mu eta l * R) := by
  exact root_physical_ideal_potential_normalized rhoA rhoB mu eta R
    supportA supportB a b coupling (rootMaxContrast l) l
    (rootExtremalPlus l) (rootExtremalMinus l)
    hA hB hAn hBn hAs hBs hApos hBpos hmu heta hA0 hB0 ha hb hl hR
    hcoupling (root_max_contrast_positive l hl)
    (root_extremal_response l hl)

/-- The exact two-distance logarithmic slope of the printed normalized ideal
potential difference, using the same fixed source profiles and class pair. -/
theorem root_physical_ideal_potential_two_distance_rate
    (rhoA rhoB : ℝ → ℝ)
    (mu eta R₁ R₂ supportA supportB a b coupling contrast : ℝ)
    (l : Fin 5) (plus minus : Fin 5 → ℝ)
    (hA : Measurable rhoA) (hB : Measurable rhoB)
    (hAn : (∫ x : EuclideanSpace ℝ (Fin 3), rhoA ‖x‖) = 1)
    (hBn : (∫ y : EuclideanSpace ℝ (Fin 3), rhoB ‖y‖) = 1)
    (hAs : ∀ r, supportA < r → rhoA r = 0)
    (hBs : ∀ r, supportB < r → rhoB r = 0)
    (hApos : ∀ r, 0 ≤ rhoA r) (hBpos : ∀ r, 0 ≤ rhoB r)
    (hmu : 0 ≤ mu) (heta : 0 ≤ eta)
    (hA0 : 0 ≤ supportA) (hB0 : 0 ≤ supportB)
    (ha : 0 < a) (hb : 0 < b) (hl : l ≠ 0)
    (hR₁ : supportA + supportB < R₁) (hR₂ : R₁ < R₂)
    (hcoupling : coupling ≠ 0) (hcontrast : 0 < contrast)
    (hresponse : ∀ spectral : Fin 5 → ℝ,
      (∑ s, (plus s - minus s) *
        classResponse rootClassCoefficient spectral s) =
        contrast * spectral l) :
    (Real.log (R₁ / (coupling * contrast) *
        (rootPhysicalClassMean rhoA rhoB mu eta R₁ a b coupling plus -
          rootPhysicalClassMean rhoA rhoB mu eta R₁ a b coupling minus)) -
      Real.log (R₂ / (coupling * contrast) *
        (rootPhysicalClassMean rhoA rhoB mu eta R₂ a b coupling plus -
          rootPhysicalClassMean rhoA rhoB mu eta R₂ a b coupling minus))) /
      (R₂ - R₁) = rootScreeningRate mu eta l := by
  have h₁ := root_physical_ideal_potential_normalized rhoA rhoB mu eta R₁
    supportA supportB a b coupling contrast l plus minus hA hB hAn hBn
    hAs hBs hApos hBpos hmu heta hA0 hB0 ha hb hl hR₁ hcoupling
    hcontrast hresponse
  have h₂ := root_physical_ideal_potential_normalized rhoA rhoB mu eta R₂
    supportA supportB a b coupling contrast l plus minus hA hB hAn hBn
    hAs hBs hApos hBpos hmu heta hA0 hB0 ha hb hl (lt_trans hR₁ hR₂)
    hcoupling hcontrast hresponse
  rw [h₁.2, h₂.2]
  exact finite_source_two_distance_rate h₁.1 hR₂

end Continuance.SourcePairFiltering
