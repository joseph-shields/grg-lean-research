import Continuance.SpinReadout.Allocation
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# PUB05 Proposition 7.3: finite independent binary-shot foundation

Each shot has values ±1 and mass `(1 ± y)/2`. For a finite family of shots,
the joint mass is the product of individual masses. The results below prove
its normalization and nonnegativity for physical means `|y| ≤ 1`, along with
the shot moments, sample-mean covariance, exact inverse covariance and expected
matrix Frobenius loss. The physical schedule bound `|y| ≤ 1` is proved
in AllocationShots using the actual unitary histories.
-/

namespace Continuance.SpinReadout

noncomputable def binaryMass (y : ℝ) (b : Bool) : ℝ :=
  if b then (1 + y) / 2 else (1 - y) / 2

def binaryValue (b : Bool) : ℝ :=
  if b then 1 else -1

theorem binary_mass_sum (y : ℝ) :
    (∑ b : Bool, binaryMass y b) = 1 := by
  simp [binaryMass]
  ring

theorem binary_mass_mean (y : ℝ) :
    (∑ b : Bool, binaryMass y b * binaryValue b) = y := by
  simp [binaryMass, binaryValue]
  ring

theorem binary_mass_second (y : ℝ) :
    (∑ b : Bool, binaryMass y b * binaryValue b ^ 2) = 1 := by
  simp [binaryMass, binaryValue]
  ring

theorem binary_mass_nonneg (y : ℝ) (hy : |y| ≤ 1) (b : Bool) :
    0 ≤ binaryMass y b := by
  rcases abs_le.mp hy with ⟨hlo, hhi⟩
  cases b <;> simp [binaryMass] <;> linarith

noncomputable def jointBinaryMass {ι : Type*} [Fintype ι]
    [DecidableEq ι]
    (y : ι → ℝ) (ω : ι → Bool) : ℝ :=
  ∏ i : ι, binaryMass (y i) (ω i)

theorem joint_binary_mass_nonneg {ι : Type*} [Fintype ι]
    [DecidableEq ι] (y : ι → ℝ) (hy : ∀ i, |y i| ≤ 1)
    (ω : ι → Bool) :
    0 ≤ jointBinaryMass y ω := by
  unfold jointBinaryMass
  exact Finset.prod_nonneg (by
    intro i hi
    exact binary_mass_nonneg (y i) (hy i) (ω i))

noncomputable def finiteShotExpectation {ι : Type*} [Fintype ι]
    [DecidableEq ι]
    (y : ι → ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ ω : ι → Bool, jointBinaryMass y ω * f ω

theorem joint_binary_mass_sum {ι : Type*} [Fintype ι]
    [DecidableEq ι]
    (y : ι → ℝ) :
    (∑ ω : ι → Bool, jointBinaryMass y ω) = 1 := by
  classical
  unfold jointBinaryMass
  calc
    (∑ ω : ι → Bool, ∏ i : ι, binaryMass (y i) (ω i)) =
        ∏ i : ι, ∑ b : Bool, binaryMass (y i) b := by
          simpa only using
            (Fintype.prod_sum (fun i (b : Bool) => binaryMass (y i) b)).symm
    _ = 1 := by simp only [binary_mass_sum, Finset.prod_const_one]


private theorem finite_expectation_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (g : ι → Bool → ℝ) :
    finiteShotExpectation y (fun ω => ∏ i : ι, g i (ω i)) =
      ∏ i : ι, ∑ b : Bool, binaryMass (y i) b * g i b := by
  classical
  unfold finiteShotExpectation jointBinaryMass
  calc
    (∑ ω : ι → Bool, (∏ i : ι, binaryMass (y i) (ω i)) *
        (∏ i : ι, g i (ω i))) =
        ∑ ω : ι → Bool, ∏ i : ι, binaryMass (y i) (ω i) * g i (ω i) := by
          simp_rw [← Finset.prod_mul_distrib]
    _ = _ := by
      simpa only using
        (Fintype.prod_sum (fun i (b : Bool) => binaryMass (y i) b * g i b)).symm

private theorem coordinate_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ω : ι → Bool) (s : ι) (f : Bool → ℝ) :
    (∏ i : ι, if i = s then f (ω i) else (1 : ℝ)) =
      f (ω s) := by
  classical
  simp

theorem finite_shot_coordinate_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (s : ι) :
    finiteShotExpectation y (fun ω => binaryValue (ω s)) = y s := by
  classical
  have hp := finite_expectation_product y
    (fun i b => if i = s then binaryValue b else 1)
  simp only [coordinate_product] at hp
  rw [hp]
  have hfactor (i : ι) :
      (∑ b : Bool, binaryMass (y i) b *
        (if i = s then binaryValue b else 1)) = if i = s then y i else 1 := by
    split_ifs with h
    · exact binary_mass_mean (y i)
    · simpa only [mul_one] using binary_mass_sum (y i)
  simp_rw [hfactor]
  simp

theorem finite_shot_coordinate_second {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (s : ι) :
    finiteShotExpectation y (fun ω => binaryValue (ω s) ^ 2) = 1 := by
  classical
  have hp := finite_expectation_product y
    (fun i b => if i = s then binaryValue b ^ 2 else 1)
  have hprod (ω : ι → Bool) :
      (∏ i : ι, if i = s then binaryValue (ω i) ^ 2 else (1 : ℝ)) =
        binaryValue (ω s) ^ 2 := by
    exact coordinate_product ω s (fun b => binaryValue b ^ 2)
  simp_rw [hprod] at hp
  rw [hp]
  have hfactor (i : ι) :
      (∑ b : Bool, binaryMass (y i) b *
        (if i = s then binaryValue b ^ 2 else 1)) = 1 := by
    split_ifs with h
    · exact binary_mass_second (y i)
    · simpa only [mul_one] using binary_mass_sum (y i)
  simp_rw [hfactor]
  simp

theorem finite_shot_pair_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (s t : ι) (hst : s ≠ t) :
    finiteShotExpectation y
      (fun ω => binaryValue (ω s) * binaryValue (ω t)) = y s * y t := by
  classical
  let g : ι → Bool → ℝ := fun i b =>
    (if i = s then binaryValue b else 1) *
      (if i = t then binaryValue b else 1)
  have hprod (ω : ι → Bool) :
      (∏ i : ι, g i (ω i)) =
        binaryValue (ω s) * binaryValue (ω t) := by
    dsimp [g]
    rw [Finset.prod_mul_distrib]
    rw [coordinate_product ω s binaryValue,
      coordinate_product ω t binaryValue]
  have hp := finite_expectation_product y g
  simp_rw [hprod] at hp
  rw [hp]
  have hfactor (i : ι) :
      (∑ b : Bool, binaryMass (y i) b * g i b) =
        (if i = s then y i else 1) * (if i = t then y i else 1) := by
    by_cases his : i = s
    · subst i
      simp only [g, ite_eq_right hst, mul_one]
      exact binary_mass_mean (y s)
    by_cases hit : i = t
    · subst i
      have hts : t ≠ s := Ne.symm hst
      simp only [g, ite_eq_right hts, one_mul]
      exact binary_mass_mean (y t)
    · simp only [g, ite_eq_right his, ite_eq_right hit, mul_one]
      exact binary_mass_sum (y i)
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib]
  simp


theorem finite_shot_expectation_sum {ι α : Type*} [Fintype ι]
    [DecidableEq ι] (y : ι → ℝ) (s : Finset α)
    (f : α → (ι → Bool) → ℝ) :
    finiteShotExpectation y (fun ω => ∑ a ∈ s, f a ω) =
      ∑ a ∈ s, finiteShotExpectation y (f a) := by
  classical
  simp only [finiteShotExpectation, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem finite_shot_expectation_div {ι : Type*} [Fintype ι]
    [DecidableEq ι] (y : ι → ℝ) (f : (ι → Bool) → ℝ) (c : ℝ) :
    finiteShotExpectation y (fun ω => f ω / c) =
      finiteShotExpectation y f / c := by
  simp only [finiteShotExpectation, Finset.sum_div, mul_div_assoc]

abbrev sourceShotIndex (n : Fin 15 → ℕ) :=
  (i : Fin 15) × Fin (n i)

noncomputable def sourceShotMeans (n : Fin 15 → ℕ)
    (ω : sourceShotIndex n → Bool) (i : Fin 15) : ℝ :=
  (∑ j : Fin (n i), binaryValue (ω ⟨i,j⟩)) / (n i : ℝ)

theorem source_shot_means_unbiased (n : Fin 15 → ℕ)
    (hn : ∀ i, 0 < n i) (y : Fin 15 → ℝ) (i : Fin 15) :
    finiteShotExpectation (fun s : sourceShotIndex n => y s.1)
      (fun ω => sourceShotMeans n ω i) = y i := by
  classical
  unfold sourceShotMeans
  rw [finite_shot_expectation_div]
  rw [finite_shot_expectation_sum]
  simp_rw [finite_shot_coordinate_mean]
  simp only [Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  have hni : (n i : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hn i))
  exact mul_div_cancel_left₀ (y i) hni


theorem finite_shot_expectation_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (f g : (ι → Bool) → ℝ) :
    finiteShotExpectation y (fun ω => f ω + g ω) =
      finiteShotExpectation y f + finiteShotExpectation y g := by
  simp [finiteShotExpectation, mul_add, Finset.sum_add_distrib]

theorem finite_shot_expectation_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (c : ℝ) :
    finiteShotExpectation y (fun _ => c) = c := by
  unfold finiteShotExpectation
  rw [← Finset.sum_mul]
  rw [joint_binary_mass_sum]
  ring

theorem finite_shot_expectation_mul_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (f : (ι → Bool) → ℝ) (c : ℝ) :
    finiteShotExpectation y (fun ω => f ω * c) =
      finiteShotExpectation y f * c := by
  simp [finiteShotExpectation, mul_assoc, Finset.sum_mul]

theorem finite_shot_centered_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (s t : ι) :
    finiteShotExpectation y (fun ω =>
      (binaryValue (ω s) - y s) * (binaryValue (ω t) - y t)) =
      if s = t then 1 - (y s) ^ 2 else 0 := by
  have hpoint (ω : ι → Bool) :
      (binaryValue (ω s) - y s) * (binaryValue (ω t) - y t) =
        binaryValue (ω s) * binaryValue (ω t) +
          binaryValue (ω s) * (-y t) +
          binaryValue (ω t) * (-y s) + y s * y t := by ring
  simp_rw [hpoint]
  rw [finite_shot_expectation_add, finite_shot_expectation_add,
    finite_shot_expectation_add]
  rw [finite_shot_expectation_mul_const,
    finite_shot_expectation_mul_const,
    finite_shot_expectation_const,
    finite_shot_coordinate_mean, finite_shot_coordinate_mean]
  by_cases h : s = t
  · subst t
    have hs := finite_shot_coordinate_second y s
    have hsq : finiteShotExpectation y
        (fun ω => binaryValue (ω s) * binaryValue (ω s)) = 1 := by
      simpa only [pow_two] using hs
    rw [hsq]
    simp
    ring
  · rw [finite_shot_pair_mean y s t h]
    simp [h]
    ring


theorem source_shot_mean_centered (n : Fin 15 → ℕ)
    (hn : ∀ i, 0 < n i) (y : Fin 15 → ℝ)
    (ω : sourceShotIndex n → Bool) (i : Fin 15) :
    sourceShotMeans n ω i - y i =
      (∑ j : Fin (n i), (binaryValue (ω ⟨i,j⟩) - y i)) / (n i : ℝ) := by
  unfold sourceShotMeans
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hni : (n i : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hn i))
  field_simp [hni]

theorem finite_shot_expectation_mul_sums {ι α β : Type*}
    [Fintype ι] [DecidableEq ι] (y : ι → ℝ)
    (s : Finset α) (t : Finset β)
    (f : α → (ι → Bool) → ℝ) (g : β → (ι → Bool) → ℝ) :
    finiteShotExpectation y
      (fun ω => (∑ a ∈ s, f a ω) * (∑ b ∈ t, g b ω)) =
      ∑ a ∈ s, ∑ b ∈ t,
        finiteShotExpectation y (fun ω => f a ω * g b ω) := by
  classical
  calc
    finiteShotExpectation y
        (fun ω => (∑ a ∈ s, f a ω) * (∑ b ∈ t, g b ω)) =
      finiteShotExpectation y
        (fun ω => ∑ a ∈ s, ∑ b ∈ t, f a ω * g b ω) := by
          congr 1
          funext ω
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
    _ = _ := by
      rw [finite_shot_expectation_sum]
      congr 1
      ext a
      rw [finite_shot_expectation_sum]

theorem source_shot_mean_covariance (n : Fin 15 → ℕ)
    (hn : ∀ i, 0 < n i) (y : Fin 15 → ℝ) (i k : Fin 15) :
    finiteShotExpectation (fun s : sourceShotIndex n => y s.1)
      (fun ω => (sourceShotMeans n ω i - y i) *
        (sourceShotMeans n ω k - y k)) =
      if i = k then (1 - (y i) ^ 2) / (n i : ℝ) else 0 := by
  classical
  let ym : sourceShotIndex n → ℝ := fun s => y s.1
  have hsum :
      finiteShotExpectation ym
        (fun ω => (sourceShotMeans n ω i - y i) *
          (sourceShotMeans n ω k - y k)) =
      (∑ j : Fin (n i), ∑ l : Fin (n k),
        finiteShotExpectation ym (fun ω =>
          (binaryValue (ω ⟨i,j⟩) - y i) *
            (binaryValue (ω ⟨k,l⟩) - y k))) /
          ((n i : ℝ) * (n k : ℝ)) := by
    simp_rw [source_shot_mean_centered n hn y]
    calc
      _ = finiteShotExpectation ym (fun ω =>
          ((∑ j : Fin (n i), (binaryValue (ω ⟨i,j⟩) - y i)) *
           (∑ l : Fin (n k), (binaryValue (ω ⟨k,l⟩) - y k))) /
            ((n i : ℝ) * (n k : ℝ))) := by
          congr 1
          funext ω
          ring
      _ = _ := by
        rw [finite_shot_expectation_div]
        congr 1
        simpa only using
          (finite_shot_expectation_mul_sums ym
            (Finset.univ : Finset (Fin (n i)))
            (Finset.univ : Finset (Fin (n k)))
            (fun j ω => binaryValue (ω ⟨i,j⟩) - y i)
            (fun l ω => binaryValue (ω ⟨k,l⟩) - y k))
  change finiteShotExpectation ym _ = _
  rw [hsum]
  have hp (j : Fin (n i)) (l : Fin (n k)) :
      finiteShotExpectation ym (fun ω =>
        (binaryValue (ω ⟨i,j⟩) - y i) *
        (binaryValue (ω ⟨k,l⟩) - y k)) =
      if (⟨i,j⟩ : sourceShotIndex n) = ⟨k,l⟩ then 1 - (y i) ^ 2 else 0 := by
    simpa only [ym] using finite_shot_centered_pair ym
      (⟨i,j⟩ : sourceShotIndex n) (⟨k,l⟩ : sourceShotIndex n)
  simp_rw [hp]
  by_cases hik : i = k
  · subst k
    simp [Sigma.mk.injEq]
    have hni : (n i : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hn i))
    field_simp [hni]
  · simp [hik, Sigma.mk.injEq]


theorem source_shot_linear_covariance (n : Fin 15 → ℕ)
    (hn : ∀ i, 0 < n i) (y : Fin 15 → ℝ)
    (A : Matrix (Fin 15) (Fin 15) ℝ) (j k : Fin 15) :
    finiteShotExpectation (fun s : sourceShotIndex n => y s.1)
      (fun ω => (∑ i : Fin 15, A j i * (sourceShotMeans n ω i - y i)) *
        (∑ l : Fin 15, A k l * (sourceShotMeans n ω l - y l))) =
      (A * Matrix.diagonal (sourceMeanVariance y (fun i => (n i : ℝ))) *
        A.transpose) j k := by
  classical
  let ym : sourceShotIndex n → ℝ := fun s => y s.1
  have hfactor (i l : Fin 15) :
      finiteShotExpectation ym (fun ω =>
        (A j i * (sourceShotMeans n ω i - y i)) *
        (A k l * (sourceShotMeans n ω l - y l))) =
      finiteShotExpectation ym (fun ω =>
        (sourceShotMeans n ω i - y i) * (sourceShotMeans n ω l - y l)) *
          (A j i * A k l) := by
    rw [← finite_shot_expectation_mul_const]
    congr 1
    funext ω
    ring
  have he := finite_shot_expectation_mul_sums ym
    (Finset.univ : Finset (Fin 15)) (Finset.univ : Finset (Fin 15))
    (fun i ω => A j i * (sourceShotMeans n ω i - y i))
    (fun l ω => A k l * (sourceShotMeans n ω l - y l))
  change finiteShotExpectation ym _ = _
  rw [he]
  simp_rw [hfactor]
  dsimp [ym]
  simp_rw [source_shot_mean_covariance n hn y]
  simp [Matrix.mul_apply, Matrix.diagonal_apply, sourceMeanVariance]
  apply Finset.sum_congr rfl
  intro i hi
  ring

noncomputable def sourceShotRaw (n : Fin 15 → ℕ)
    (ω : sourceShotIndex n → Bool) : EuclideanSpace ℝ (Fin 15) :=
  WithLp.toLp 2 (sourceInverseR.mulVec (sourceShotMeans n ω))

theorem source_shot_raw_centered (n : Fin 15 → ℕ)
    (y : Fin 15 → ℝ) (ω : sourceShotIndex n → Bool) (j : Fin 15) :
    (sourceShotRaw n ω).ofLp j - sourceInverseR.mulVec y j =
      ∑ i : Fin 15, sourceInverseR j i * (sourceShotMeans n ω i - y i) := by
  simp [sourceShotRaw, Matrix.mulVec, dotProduct, mul_sub,
    Finset.sum_sub_distrib]

theorem source_shot_frobenius_square (n : Fin 15 → ℕ)
    (y : Fin 15 → ℝ) (ω : sourceShotIndex n → Bool) :
    sourceFrobeniusDistance (sourceShotRaw n ω)
      (WithLp.toLp 2 (sourceInverseR.mulVec y)) ^ 2 =
      (∑ j : Fin 15,
        (∑ i : Fin 15, sourceInverseR j i * (sourceShotMeans n ω i - y i)) ^ 2) / 4 := by
  rw [source_frobenius_distance_eq_half_euclidean, div_pow,
    EuclideanSpace.real_norm_sq_eq]
  norm_num only
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  exact source_shot_raw_centered n y ω j

theorem source_shot_expected_frobenius_square (n : Fin 15 → ℕ)
    (hn : ∀ i, 0 < n i) (y : Fin 15 → ℝ) :
    finiteShotExpectation (fun s : sourceShotIndex n => y s.1)
      (fun ω => sourceFrobeniusDistance (sourceShotRaw n ω)
        (WithLp.toLp 2 (sourceInverseR.mulVec y)) ^ 2) =
      sourceMeanSquareFrobeniusRisk y (fun i => (n i : ℝ)) := by
  classical
  simp_rw [source_shot_frobenius_square]
  rw [finite_shot_expectation_div, finite_shot_expectation_sum]
  unfold sourceMeanSquareFrobeniusRisk
  congr 1
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro j hj
  simpa only [pow_two, sourceMeanCovariance, sourceCovariance, Matrix.diag_apply] using
    source_shot_linear_covariance n hn y sourceInverseR j j

theorem source_shot_raw_covariance (n : Fin 15 → ℕ)
    (hn : ∀ i, 0 < n i) (y : Fin 15 → ℝ) (j k : Fin 15) :
    finiteShotExpectation (fun s : sourceShotIndex n => y s.1)
      (fun ω => ((sourceShotRaw n ω).ofLp j - sourceInverseR.mulVec y j) *
        ((sourceShotRaw n ω).ofLp k - sourceInverseR.mulVec y k)) =
      sourceMeanCovariance y (fun i => (n i : ℝ)) j k := by
  simp_rw [source_shot_raw_centered]
  exact source_shot_linear_covariance n hn y sourceInverseR j k

theorem source_shot_physical_expected_frobenius_square (n : Fin 15 → ℕ)
    (hn : ∀ i, 0 < n i) (v : EuclideanSpace ℝ (Fin 15)) :
    finiteShotExpectation
      (fun s : sourceShotIndex n => sourceMeasurementR.mulVec v.ofLp s.1)
      (fun ω => sourceFrobeniusDistance (sourceShotRaw n ω) v ^ 2) =
      sourcePhysicalModelRisk v (fun i => (n i : ℝ)) := by
  have h := source_shot_expected_frobenius_square n hn
    (sourceMeasurementR.mulVec v.ofLp)
  simpa only [Matrix.mulVec_mulVec, source_inverse_real_left,
    Matrix.one_mulVec, WithLp.toLp_ofLp, sourcePhysicalModelRisk] using h

open scoped Matrix.Norms.Frobenius

theorem source_shot_expected_matrix_frobenius_square (n : Fin 15 → ℕ)
    (hn : ∀ i, 0 < n i) (v : EuclideanSpace ℝ (Fin 15)) :
    finiteShotExpectation
      (fun s : sourceShotIndex n => sourceMeasurementR.mulVec v.ofLp s.1)
      (fun ω => ‖sourceCoordinateState (sourceShotRaw n ω).ofLp -
        sourceCoordinateState v.ofLp‖ ^ 2) =
      sourcePhysicalModelRisk v (fun i => (n i : ℝ)) := by
  simp_rw [← source_frobenius_distance_eq_matrix_norm]
  exact source_shot_physical_expected_frobenius_square n hn v


theorem source_shot_raw_unbiased (n : Fin 15 → ℕ)
    (hn : ∀ i, 0 < n i) (y : Fin 15 → ℝ) (j : Fin 15) :
    finiteShotExpectation (fun s : sourceShotIndex n => y s.1)
      (fun ω => (sourceShotRaw n ω).ofLp j) = sourceInverseR.mulVec y j := by
  classical
  unfold sourceShotRaw
  simp only [Matrix.mulVec, dotProduct]
  rw [finite_shot_expectation_sum]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _ = finiteShotExpectation (fun s : sourceShotIndex n => y s.1)
        (fun ω => sourceShotMeans n ω i * sourceInverseR j i) := by
          congr 1
          funext ω
          ring
    _ = _ := by
      rw [finite_shot_expectation_mul_const, source_shot_means_unbiased n hn y]
      ring


noncomputable def sourcePhysicalShotRisk (n : Fin 15 → ℕ)
    (v : EuclideanSpace ℝ (Fin 15)) : ℝ :=
  finiteShotExpectation
    (fun s : sourceShotIndex n => sourceMeasurementR.mulVec v.ofLp s.1)
    (fun ω => ‖sourceCoordinateState (sourceShotRaw n ω).ofLp -
      sourceCoordinateState v.ofLp‖ ^ 2)

theorem source_physical_shot_risk_eq_model (n : Fin 15 → ℕ)
    (hn : ∀ i, 0 < n i) (v : EuclideanSpace ℝ (Fin 15)) :
    sourcePhysicalShotRisk n v = sourcePhysicalModelRisk v (fun i => (n i : ℝ)) :=
  source_shot_expected_matrix_frobenius_square n hn v

theorem source_physical_shot_risk_sup (n : Fin 15 → ℕ)
    (hn : ∀ i, 0 < n i) :
    sSup {r : ℝ | ∃ v ∈ physicalCoordinateSet, r = sourcePhysicalShotRisk n v} =
      sourceAllocationRisk (fun i => (n i : ℝ)) := by
  simp_rw [source_physical_shot_risk_eq_model n hn]
  exact source_physical_risk_sup_eq _ (fun i => by exact_mod_cast hn i)

end Continuance.SpinReadout
