import Continuance.OrbitalQuadrupole.IcosahedralLeastSquares

/-!
# PUB06 Corollary 5.2: sharp Rayleigh values are physical eigenvalues

The retained information operator is symmetric in the STF Frobenius pairing.
An equality witness for a universal lower Rayleigh bound therefore solves
the corresponding operator eigenvalue equation.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

private noncomputable def icoRetainedDefectPair
    (S : Finset (Fin 6)) (lambda : ℝ)
    (Q R : stfSubspace) : ℝ :=
  (Q.val * (icoRetainedInformationOperator S R).val).trace -
    lambda * (Q.val * R.val).trace

private theorem ico_retained_defect_pair_symm
    (S : Finset (Fin 6)) (lambda : ℝ) (Q R : stfSubspace) :
    icoRetainedDefectPair S lambda Q R =
      icoRetainedDefectPair S lambda R Q := by
  unfold icoRetainedDefectPair
  rw [ico_retained_information_pair S R Q,
    ico_retained_information_pair S Q R,
    Matrix.trace_mul_comm Q.val R.val]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact dotProduct_comm _ _

private theorem ico_retained_defect_pair_add_left
    (S : Finset (Fin 6)) (lambda : ℝ)
    (Q R T : stfSubspace) :
    icoRetainedDefectPair S lambda (Q+R) T =
      icoRetainedDefectPair S lambda Q T +
        icoRetainedDefectPair S lambda R T := by
  simp [icoRetainedDefectPair, Matrix.add_mul, Matrix.trace_add]
  ring

private theorem ico_retained_defect_pair_smul_left
    (S : Finset (Fin 6)) (lambda c : ℝ)
    (Q R : stfSubspace) :
    icoRetainedDefectPair S lambda (c • Q) R =
      c * icoRetainedDefectPair S lambda Q R := by
  simp [icoRetainedDefectPair, Matrix.trace_smul]
  ring

private theorem ico_retained_defect_pair_add_right
    (S : Finset (Fin 6)) (lambda : ℝ)
    (Q R T : stfSubspace) :
    icoRetainedDefectPair S lambda Q (R+T) =
      icoRetainedDefectPair S lambda Q R +
        icoRetainedDefectPair S lambda Q T := by
  simp [icoRetainedDefectPair, map_add, Matrix.mul_add,
    Matrix.trace_add]
  ring

private theorem ico_retained_defect_pair_smul_right
    (S : Finset (Fin 6)) (lambda c : ℝ)
    (Q R : stfSubspace) :
    icoRetainedDefectPair S lambda Q (c • R) =
      c * icoRetainedDefectPair S lambda Q R := by
  simp [icoRetainedDefectPair, map_smul,
    Matrix.trace_smul]
  ring

/-- A positive-semidefinite retained information defect kills every
positive-Frobenius equality witness. Thus a sharp Rayleigh value is an
actual eigenvalue of the physical information operator. -/
theorem ico_retained_sharp_rayleigh_is_eigenvalue
    (S : Finset (Fin 6)) (lambda : ℝ)
    (hlower : ∀ R : stfSubspace,
      lambda * (R.val * R.val).trace ≤ icoRetainedEnergy S R)
    (Q : stfSubspace)
    (hsharp : icoRetainedEnergy S Q =
      lambda * (Q.val * Q.val).trace) :
    icoRetainedInformationOperator S Q = lambda • Q := by
  let B := icoRetainedDefectPair S lambda
  let A := icoRetainedInformationOperator S Q - lambda • Q
  have hBnonneg (R : stfSubspace) : 0 ≤ B R R := by
    dsimp only [B, icoRetainedDefectPair]
    rw [ico_retained_information_self]
    exact sub_nonneg.mpr (hlower R)
  have hBQQ : B Q Q = 0 := by
    dsimp only [B, icoRetainedDefectPair]
    rw [ico_retained_information_self]
    exact sub_eq_zero.mpr hsharp
  have hBQA : B Q A = (A.val * A.val).trace := by
    rw [show B Q A = B A Q from
      ico_retained_defect_pair_symm S lambda Q A]
    change (A.val * (icoRetainedInformationOperator S Q).val).trace -
      lambda * (A.val * Q.val).trace = (A.val * A.val).trace
    dsimp [A]
    simp [Matrix.mul_sub, Matrix.trace_sub,
      Matrix.trace_smul]
  have hpoly (t : ℝ) :
      0 ≤ 2*t*(A.val*A.val).trace + t^2*B A A := by
    have h := hBnonneg (Q + t • A)
    dsimp only [B] at h
    simp only [ico_retained_defect_pair_add_left,
      ico_retained_defect_pair_add_right,
      ico_retained_defect_pair_smul_left,
      ico_retained_defect_pair_smul_right] at h
    have hBAQ : B A Q = (A.val*A.val).trace := by
      change icoRetainedDefectPair S lambda A Q = _
      rw [ico_retained_defect_pair_symm S lambda A Q]
      exact hBQA
    change 0 ≤ B Q Q + t*B A Q + t*(B Q A + t*B A A) at h
    rw [hBQQ, hBQA, hBAQ] at h
    nlinarith [h]
  have hAA : (A.val * A.val).trace = 0 := by
    let c := (A.val * A.val).trace
    let d := B A A
    have hd : 0 ≤ d := hBnonneg A
    have hdp : 0 < d+1 := by linarith
    have hd0 : d+1 ≠ 0 := ne_of_gt hdp
    have ht := hpoly (-c/(d+1))
    have hmul := mul_nonneg ht (sq_nonneg (d+1))
    have hidentity :
        (2*(-c/(d+1))*c + (-c/(d+1))^2*d)*(d+1)^2 =
          -c^2*(d+2) := by
      field_simp
      ring
    rw [hidentity] at hmul
    have hc2 : c^2 ≤ 0 := by nlinarith [hmul, sq_nonneg c]
    have hc : c = 0 := sq_eq_zero_iff.mp (le_antisymm hc2 (sq_nonneg c))
    exact hc
  have hA : A = 0 := stf_frobenius_self_eq_zero A hAA
  exact sub_eq_zero.mp hA

/-- Every genuine retained information eigenvalue lies above a universal
physical Rayleigh lower bound. -/
theorem ico_retained_eigenvalue_lower_bound
    (S : Finset (Fin 6)) (lambda : ℝ)
    (hlower : ∀ R : stfSubspace,
      lambda * (R.val * R.val).trace ≤ icoRetainedEnergy S R)
    (mu : ℝ) (Q : stfSubspace) (hQ : Q ≠ 0)
    (heig : icoRetainedInformationOperator S Q = mu • Q) :
    lambda ≤ mu := by
  have hnorm_nonneg : 0 ≤ (Q.val * Q.val).trace := by
    rw [← Q.property.1, ← Matrix.vec_dotProduct_vec]
    simpa [Q.property.1] using
      dotProduct_star_self_nonneg (Matrix.vec Q.val)
  have hnorm : 0 < (Q.val * Q.val).trace :=
    lt_of_le_of_ne hnorm_nonneg (by
      intro hz
      exact hQ (stf_frobenius_self_eq_zero Q hz.symm))
  have henergy : icoRetainedEnergy S Q =
      mu * (Q.val * Q.val).trace := by
    rw [← ico_retained_information_self, heig]
    simp [Matrix.trace_smul]
  have h := hlower Q
  rw [henergy] at h
  exact le_of_mul_le_mul_right h hnorm

/-- For every recoverable subset, an equality tensor for the sharp
cardinality bound is an eigenvector, and no physical eigenvalue is smaller. -/
theorem ico_recoverable_sharp_eigenvalue
    (S : Finset (Fin 6)) (hcard : 3 ≤ S.card)
    (Q : stfSubspace) (_hQ : Q ≠ 0)
    (hsharp : icoRetainedEnergy S Q =
      icoWorstRetainedMinimum S.card * (Q.val * Q.val).trace) :
    icoRetainedInformationOperator S Q =
      icoWorstRetainedMinimum S.card • Q ∧
    ∀ mu : ℝ, ∀ R : stfSubspace, R ≠ 0 →
      icoRetainedInformationOperator S R = mu • R →
        icoWorstRetainedMinimum S.card ≤ mu := by
  constructor
  · exact ico_retained_sharp_rayleigh_is_eigenvalue S _
      (ico_recoverable_retained_lower_bound S hcard) Q hsharp
  · intro mu R hR heig
    exact ico_retained_eigenvalue_lower_bound S _
      (ico_recoverable_retained_lower_bound S hcard) mu R hR heig

/-- No nonzero physical eigenmode of any recoverable retained subset lies
below its source-table worst-cardinality coefficient. -/
theorem ico_all_recoverable_eigenvalues_lower
    (S : Finset (Fin 6)) (hcard : 3 ≤ S.card)
    (mu : ℝ) (Q : stfSubspace) (hQ : Q ≠ 0)
    (heig : icoRetainedInformationOperator S Q = mu • Q) :
    icoWorstRetainedMinimum S.card ≤ mu :=
  ico_retained_eigenvalue_lower_bound S _
    (ico_recoverable_retained_lower_bound S hcard) mu Q hQ heig

private theorem ico_pos_frobenius_nonzero
    (Q : stfSubspace) (h : 0 < (Q.val * Q.val).trace) : Q ≠ 0 := by
  intro hz
  subst Q
  norm_num at h

/-- One retained triple attains the paper's worst three-plane information
eigenvalue in the actual physical operator. -/
theorem ico_worst_three_information_eigenvalue :
    ∃ S : Finset (Fin 6), S.card = 3 ∧
      ∃ Q : stfSubspace, Q ≠ 0 ∧
        icoRetainedInformationOperator S Q =
          icoWorstRetainedMinimum 3 • Q := by
  obtain ⟨S, hcard, Q, hpos, hsharp⟩ :=
    ico_all_three_retained_min_sensitivity.2
  refine ⟨S, hcard, Q, ico_pos_frobenius_nonzero Q hpos, ?_⟩
  have hcardge : 3 ≤ S.card := by omega
  have heq := (ico_recoverable_sharp_eigenvalue S hcardge Q
    (ico_pos_frobenius_nonzero Q hpos) ?_).1
  · simpa [hcard] using heq
  · simpa [icoWorstRetainedMinimum, hcard] using hsharp

/-- A four-retained subset attains 2/5 as a physical information
eigenvalue. -/
theorem ico_worst_four_information_eigenvalue :
    ∃ S : Finset (Fin 6), S.card = 4 ∧
      ∃ Q : stfSubspace, Q ≠ 0 ∧
        icoRetainedInformationOperator S Q =
          icoWorstRetainedMinimum 4 • Q := by
  let S : Finset (Fin 6) := Finset.univ \ ({0,1} : Finset (Fin 6))
  obtain ⟨Q, hpos, hsharp⟩ :=
    (ico_all_four_retained_min_sensitivity 0 1 (by decide)).2
  have hcard : S.card = 4 := by decide
  refine ⟨S, hcard, Q, ico_pos_frobenius_nonzero Q hpos, ?_⟩
  have hcardge : 3 ≤ S.card := by omega
  have heq := (ico_recoverable_sharp_eigenvalue S hcardge Q
    (ico_pos_frobenius_nonzero Q hpos) ?_).1
  · simpa [hcard] using heq
  · simpa [S, icoWorstRetainedMinimum, hcard] using hsharp

/-- A five-retained subset attains 7/10 as a physical information
eigenvalue. -/
theorem ico_worst_five_information_eigenvalue :
    ∃ S : Finset (Fin 6), S.card = 5 ∧
      ∃ Q : stfSubspace, Q ≠ 0 ∧
        icoRetainedInformationOperator S Q =
          icoWorstRetainedMinimum 5 • Q := by
  let S : Finset (Fin 6) := Finset.univ.erase 0
  obtain ⟨Q, hpos, hsharp⟩ := ico_five_retained_min_sensitivity 0 |>.2
  have hcard : S.card = 5 := by decide
  refine ⟨S, hcard, Q, ico_pos_frobenius_nonzero Q hpos, ?_⟩
  have hcardge : 3 ≤ S.card := by omega
  have heq := (ico_recoverable_sharp_eigenvalue S hcardge Q
    (ico_pos_frobenius_nonzero Q hpos) ?_).1
  · simpa [hcard] using heq
  · simpa [S, icoWorstRetainedMinimum, hcard] using hsharp

/-- With all six axes retained, the tight-frame value 6/5 is a physical
information eigenvalue. -/
theorem ico_six_information_eigenvalue :
    ∃ S : Finset (Fin 6), S.card = 6 ∧
      ∃ Q : stfSubspace, Q ≠ 0 ∧
        icoRetainedInformationOperator S Q =
          icoWorstRetainedMinimum 6 • Q := by
  let S : Finset (Fin 6) := Finset.univ
  let Q := icoFrobeniusBasis 0
  have hcard : S.card = 6 := by decide
  have hpos : 0 < (Q.val * Q.val).trace := by
    rw [ico_frobenius_basis_unit]
    norm_num
  refine ⟨S, hcard, Q, ico_pos_frobenius_nonzero Q hpos, ?_⟩
  have hcardge : 3 ≤ S.card := by omega
  have hsharp : icoRetainedEnergy S Q =
      icoWorstRetainedMinimum S.card * (Q.val * Q.val).trace := by
    simpa [S, icoWorstRetainedMinimum, icoRetainedEnergy, hcard] using
      ico_plane_reading_tight_frame Q
  have heq := (ico_recoverable_sharp_eigenvalue S hcardge Q
    (ico_pos_frobenius_nonzero Q hpos) hsharp).1
  simpa [hcard] using heq

/-- The table coefficient is the worst-subset least physical information
eigenvalue for every retained cardinality from one through six: it bounds
every eigenvalue of every such subset, and some subset attains it. -/
theorem ico_worst_information_eigenvalue_table
    (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 6) :
    (∀ S : Finset (Fin 6), S.card = k →
      ∀ mu : ℝ, ∀ Q : stfSubspace, Q ≠ 0 →
        icoRetainedInformationOperator S Q = mu • Q →
          icoWorstRetainedMinimum k ≤ mu) ∧
    (∃ S : Finset (Fin 6), S.card = k ∧
      ∃ Q : stfSubspace, Q ≠ 0 ∧
        icoRetainedInformationOperator S Q =
          icoWorstRetainedMinimum k • Q) := by
  constructor
  · intro S hcard mu Q hQ heig
    by_cases hsmall : k ≤ 2
    · have hlower : ∀ R : stfSubspace,
          (0:ℝ) * (R.val * R.val).trace ≤ icoRetainedEnergy S R := by
        intro R
        simpa using ico_retained_energy_nonneg S R
      have h := ico_retained_eigenvalue_lower_bound S 0 hlower mu Q hQ heig
      have htable : icoWorstRetainedMinimum k = 0 := by
        interval_cases k <;> simp [icoWorstRetainedMinimum]
      simpa [htable] using h
    · have hge : 3 ≤ S.card := by omega
      simpa [hcard] using
        ico_all_recoverable_eigenvalues_lower S hge mu Q hQ heig
  · have hk1 := hk.1
    have hk6 := hk.2
    interval_cases k
    · let S : Finset (Fin 6) := {0}
      have hc : S.card = 1 := by decide
      obtain ⟨Q, hQ, heig⟩ := ico_small_retained_zero_eigenvalue S (by decide)
      exact ⟨S, hc, Q, hQ, by simpa [icoWorstRetainedMinimum] using heig⟩
    · let S : Finset (Fin 6) := {0,1}
      have hc : S.card = 2 := by decide
      obtain ⟨Q, hQ, heig⟩ := ico_small_retained_zero_eigenvalue S (by decide)
      exact ⟨S, hc, Q, hQ, by simpa [icoWorstRetainedMinimum] using heig⟩
    · exact ico_worst_three_information_eigenvalue
    · exact ico_worst_four_information_eigenvalue
    · exact ico_worst_five_information_eigenvalue
    · exact ico_six_information_eigenvalue

/-- The coefficient used by the Lean table is exactly the manuscript's
printed $3/5-1/\sqrt5$ expression. -/
theorem ico_three_minimum_eq_source :
    icoWorstRetainedMinimum 3 =
      (3/5:ℝ) - 1/Real.sqrt 5 := by
  have hs : (Real.sqrt (5:ℝ))^2 = 5 :=
    Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt (5:ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  simp [icoWorstRetainedMinimum, icoThreePlaneMinimum]
  field_simp
  nlinarith [hs]

/-- Exact six entries printed in the source's erasure table. -/
theorem ico_worst_retained_minimum_source_table :
    icoWorstRetainedMinimum 1 = 0 ∧
    icoWorstRetainedMinimum 2 = 0 ∧
    icoWorstRetainedMinimum 3 = (3/5:ℝ) - 1/Real.sqrt 5 ∧
    icoWorstRetainedMinimum 4 = (2/5:ℝ) ∧
    icoWorstRetainedMinimum 5 = (7/10:ℝ) ∧
    icoWorstRetainedMinimum 6 = (6/5:ℝ) := by
  refine ⟨?_, ?_, ico_three_minimum_eq_source, ?_, ?_, ?_⟩
  all_goals norm_num [icoWorstRetainedMinimum]

/-- Source Corollary 5.2 assembled from actual orbit-axis tangent readouts:
the recovery boundary, all six worst-subset least-eigenvalue rows, the
data-only least-squares property and its printed error inequality. -/
theorem ico_corollary_5_2 :
    (∀ f : Fin 3 → Fin 6, Function.Injective f →
      Function.Injective (planeObservation (fun k => icoAxis (f k)))) ∧
    (∀ f : Fin 2 → Fin 6,
      ¬ Function.Injective (planeObservation (fun k => icoAxis (f k)))) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      (∀ S : Finset (Fin 6), S.card = k →
        ∀ mu : ℝ, ∀ Q : stfSubspace, Q ≠ 0 →
          icoRetainedInformationOperator S Q = mu • Q →
            icoWorstRetainedMinimum k ≤ mu) ∧
      (∃ S : Finset (Fin 6), S.card = k ∧
        ∃ Q : stfSubspace, Q ≠ 0 ∧
          icoRetainedInformationOperator S Q =
            icoWorstRetainedMinimum k • Q)) ∧
    (∀ (S : Finset (Fin 6)) (hcard : 3 ≤ S.card)
      (Q R : stfSubspace) (e : Fin 6 → Vector3)
      (he : ∀ i ∈ S, icoAxis i ⬝ᵥ e i = 0),
      icoRetainedResidualSq S
        (icoRetainedLeastSquaresEstimator S hcard
          (fun i => planeReadout Q.val (icoAxis i) + e i)
          (ico_noisy_retained_data_tangent S Q e he))
        (fun i => planeReadout Q.val (icoAxis i) + e i) ≤
      icoRetainedResidualSq S R
        (fun i => planeReadout Q.val (icoAxis i) + e i)) ∧
    (∀ (S : Finset (Fin 6)) (hcard : 3 ≤ S.card)
      (Q : stfSubspace) (e : Fin 6 → Vector3)
      (he : ∀ i ∈ S, icoAxis i ⬝ᵥ e i = 0),
      let y := fun i => planeReadout Q.val (icoAxis i) + e i
      let Qhat := icoRetainedLeastSquaresEstimator S hcard y
        (ico_noisy_retained_data_tangent S Q e he)
      Real.sqrt (((Qhat-Q).val * (Qhat-Q).val).trace) ≤
        Real.sqrt (icoRetainedNoiseSq S e) /
          Real.sqrt (icoWorstRetainedMinimum S.card)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    exact ico_three_distinct_planes_recover f hf
  · exact ico_two_planes_do_not_recover
  · intro k hk1 hk6
    exact ico_worst_information_eigenvalue_table k ⟨hk1, hk6⟩
  · intro S hcard Q R e he
    exact ico_retained_estimator_least_squares S hcard Q R e he
  · intro S hcard Q e he
    exact ico_retained_estimator_error_bound S hcard Q e he

end Continuance.OrbitalQuadrupole
