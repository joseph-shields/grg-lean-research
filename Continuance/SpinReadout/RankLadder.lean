import Continuance.SpinReadout.FourRotations

/-!
# PUB05 Theorem 4.2: exact observation ranks

The finite-dimensional observation maps below retain the two marginal
Bloch vectors and the oriented correlation record for each preparation.
The source's complete time history carries exactly these records.
-/

namespace Continuance.SpinReadout

abbrev BlochData := Bloch3 × Bloch3 × Correlation3

theorem oriented_correlation_add (T U : Correlation3) :
    orientedCorrelation (T + U) =
      orientedCorrelation T + orientedCorrelation U := by
  funext i
  fin_cases i <;>
    simp [orientedCorrelation, Matrix.add_apply, Pi.add_apply] <;>
    ring

/-- Linear record of both marginals and one oriented correlation
vector per selected preparation. -/
noncomputable def observationMap (n : ℕ)
    (R : Fin n → Correlation3) :
    BlochData →ₗ[ℝ] (Bloch3 × Bloch3 × (Fin n → Bloch3)) where
  toFun p := (p.1, p.2.1,
    fun j => orientedCorrelation (R j * p.2.2))
  map_add' := by
    intro p q
    ext j i <;>
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Matrix.mul_add, oriented_correlation_add]
  map_smul' := by
    intro c p
    ext j i <;>
      simp [Prod.smul_mk, Pi.smul_apply,
        oriented_correlation_smul]

theorem observationMap_ker_iff (n : ℕ)
    (R : Fin n → Correlation3) (p : BlochData) :
    p ∈ LinearMap.ker (observationMap n R) ↔
      p.1 = 0 ∧ p.2.1 = 0 ∧
        ∀ j, orientedCorrelation (R j * p.2.2) = 0 := by
  simp [LinearMap.mem_ker, observationMap, Prod.mk_eq_zero, funext_iff]

/-- When the first setting is the identity, equality of the finite
linear record is exactly equality of every complete prepared history. -/
theorem observation_eq_iff_prepared_histories (n : ℕ)
    (R : Fin (n + 1) → Correlation3) (hidentity : R 0 = 1)
    (p q : BlochData) :
    observationMap (n + 1) R p = observationMap (n + 1) R q ↔
      ∀ j phase, preparedHistory (R j) p.1 p.2.1 p.2.2 phase =
        preparedHistory (R j) q.1 q.2.1 q.2.2 phase := by
  constructor
  · intro heq j
    change (p.1, p.2.1,
      fun k => orientedCorrelation (R k * p.2.2)) =
      (q.1, q.2.1,
      fun k => orientedCorrelation (R k * q.2.2)) at heq
    have ha : p.1 = q.1 := congrArg
      (fun x : Bloch3 × Bloch3 × (Fin (n + 1) → Bloch3) => x.1) heq
    have hb : p.2.1 = q.2.1 :=
      congrArg (fun x : Bloch3 × Bloch3 × (Fin (n + 1) → Bloch3) => x.2.1) heq
    have hc : orientedCorrelation (R j * p.2.2) =
        orientedCorrelation (R j * q.2.2) := by
      have h := congrArg
        (fun x : Bloch3 × Bloch3 × (Fin (n + 1) → Bloch3) => x.2.2 j) heq
      exact h
    exact (prepared_history_equal_iff (R j)
      p.1 p.2.1 q.1 q.2.1 p.2.2 q.2.2).mpr
        ⟨by rw [ha], hb, hc⟩
  · intro h
    have hfirst := (prepared_history_equal_iff (R 0)
      p.1 p.2.1 q.1 q.2.1 p.2.2 q.2.2).mp (h 0)
    rw [hidentity] at hfirst
    have ha : p.1 = q.1 := by simpa using hfirst.1
    have hb : p.2.1 = q.2.1 := hfirst.2.1
    apply Prod.ext
    · exact ha
    · apply Prod.ext
      · exact hb
      · funext j
        exact ((prepared_history_equal_iff (R j)
          p.1 p.2.1 q.1 q.2.1 p.2.2 q.2.2).mp (h j)).2.2

theorem bloch_data_finrank : Module.finrank ℝ BlochData = 15 := by
  change Module.finrank ℝ ((Fin 3 → ℝ) × (Fin 3 → ℝ) ×
    (Fin 3 → Fin 3 → ℝ)) = 15
  rw [Module.finrank_prod, Module.finrank_prod,
    Module.finrank_fin_fun, Module.finrank_pi_fintype]
  norm_num [Fin.sum_univ_three]

/-- Rank-nullity turns an exact linear kernel parameterization into
the corresponding observation rank. -/
theorem observation_rank_of_kernel_parameters (n m : ℕ)
    (R : Fin n → Correlation3)
    (F : (Fin m → ℝ) →ₗ[ℝ] Correlation3)
    (hker : ∀ c, (0, 0, F c) ∈ LinearMap.ker (observationMap n R))
    (hcomplete : ∀ p ∈ LinearMap.ker (observationMap n R),
      ∃ c, p = (0, 0, F c))
    (hinj : Function.Injective F) :
    Module.finrank ℝ (LinearMap.range (observationMap n R)) + m = 15 := by
  let G : (Fin m → ℝ) →ₗ[ℝ]
      LinearMap.ker (observationMap n R) :=
    { toFun := fun c => ⟨(0, 0, F c), hker c⟩
      map_add' := by
        intro c d
        apply Subtype.ext
        simp [map_add]
      map_smul' := by
        intro a c
        apply Subtype.ext
        simp [map_smul] }
  have hGinj : Function.Injective G := by
    intro c d h
    apply hinj
    have h' := congrArg (fun p : LinearMap.ker (observationMap n R) => p.1.2.2) h
    exact h'
  have hGsurj : Function.Surjective G := by
    intro p
    obtain ⟨c, hc⟩ := hcomplete p.1 p.2
    refine ⟨c, ?_⟩
    apply Subtype.ext
    exact hc.symm
  have hkerdim : Module.finrank ℝ
      (LinearMap.ker (observationMap n R)) = m := by
    calc
      _ = Module.finrank ℝ (Fin m → ℝ) :=
        (LinearEquiv.ofBijective G ⟨hGinj, hGsurj⟩).finrank_eq.symm
      _ = m := Module.finrank_fin_fun ℝ
  have hrank := LinearMap.finrank_range_add_finrank_ker
    (observationMap n R)
  rw [bloch_data_finrank, hkerdim] at hrank
  omega

/-- The identity setting and its successive positive quarter-turns. -/
noncomputable def identityPreparation : Fin 1 → Correlation3 := ![1]
noncomputable def identityXPreparations : Fin 2 → Correlation3 :=
  ![1, rotationAbout (Real.pi / 2) axisX]
noncomputable def identityXYPreparations : Fin 3 → Correlation3 :=
  ![1, rotationAbout (Real.pi / 2) axisX,
    rotationAbout (Real.pi / 2) axisY]
noncomputable def identityXYZPreparations : Fin 4 → Correlation3 :=
  ![1, rotationAbout (Real.pi / 2) axisX,
    rotationAbout (Real.pi / 2) axisY,
    rotationAbout (Real.pi / 2) axisZ]

/-- Six coordinates for the symmetric correlation kernel. -/
def symmetricSixLinear : (Fin 6 → ℝ) →ₗ[ℝ] Correlation3 where
  toFun := symmetricFromSix
  map_add' := by
    intro p q
    ext i j
    simp only [Matrix.add_apply]
    fin_cases i <;> fin_cases j <;>
      simp [symmetricFromSix]
  map_smul' := by
    intro c p
    ext i j
    simp only [Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [symmetricFromSix]

/-- Three coordinates remaining after the x quarter-turn. -/
def xNormalLinear : (Fin 3 → ℝ) →ₗ[ℝ] Correlation3 where
  toFun p := symmetricCorrelation (p 0) 0 (p 1) 0 (p 2) (-(p 1))
  map_add' := by
    intro p q
    ext i j
    simp only [Matrix.add_apply]
    fin_cases i <;> fin_cases j <;>
      simp [symmetricCorrelation]; ring
  map_smul' := by
    intro c p
    ext i j
    simp only [Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [symmetricCorrelation]

/-- The one coordinate remaining after the x and y quarter-turns. -/
def xyNormalLinear : (Fin 1 → ℝ) →ₗ[ℝ] Correlation3 where
  toFun p := symmetricCorrelation (p 0) 0 (p 0) 0 0 (-(p 0))
  map_add' := by
    intro p q
    ext i j
    simp only [Matrix.add_apply]
    fin_cases i <;> fin_cases j <;>
      simp [symmetricCorrelation]; ring
  map_smul' := by
    intro c p
    ext i j
    simp only [Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [symmetricCorrelation]

/-- Identity preparation reads nine of the fifteen real Bloch
coordinates; its kernel is the six-dimensional symmetric sector. -/
theorem identity_observation_finrank :
    Module.finrank ℝ
      (LinearMap.range (observationMap 1 identityPreparation)) = 9 := by
  have hsum := observation_rank_of_kernel_parameters 1 6
    identityPreparation symmetricSixLinear (by
      intro c
      apply (observationMap_ker_iff 1 identityPreparation _).mpr
      refine ⟨rfl, rfl, ?_⟩
      intro j
      fin_cases j
      simpa [identityPreparation, symmetricSixLinear] using
        (oriented_correlation_zero_iff_symmetric
          (symmetricFromSix c)).mpr (symmetric_from_six_is_symmetric c))
    (by
      intro p hp
      obtain ⟨ha, hb, hc⟩ :=
        (observationMap_ker_iff 1 identityPreparation p).mp hp
      have hsym : p.2.2.transpose = p.2.2 := by
        apply (oriented_correlation_zero_iff_symmetric _).mp
        simpa [identityPreparation] using hc 0
      refine ⟨symmetricCoordinates p.2.2, ?_⟩
      rcases p with ⟨a, b, T⟩
      simp only at ha hb hsym ⊢
      subst a
      subst b
      simp [symmetricSixLinear, symmetric_from_six_coordinates T hsym])
    (by
      intro c d h
      change symmetricFromSix c = symmetricFromSix d at h
      have hc := congrArg symmetricCoordinates h
      simpa [symmetric_coordinates_from_six] using hc)
  omega

/-- Adding the x quarter-turn raises the exact rank from nine to
twelve. -/
theorem identity_x_observation_finrank :
    Module.finrank ℝ
      (LinearMap.range (observationMap 2 identityXPreparations)) = 12 := by
  have hsum := observation_rank_of_kernel_parameters 2 3
    identityXPreparations xNormalLinear (by
      intro c
      apply (observationMap_ker_iff 2 identityXPreparations _).mpr
      refine ⟨rfl, rfl, ?_⟩
      intro j
      fin_cases j
      · apply (oriented_correlation_zero_iff_symmetric _).mpr
        simpa [identityXPreparations, xNormalLinear] using
          (symmetric_correlation_transpose (c 0) 0 (c 1) 0 (c 2) (-(c 1)))
      · simpa [identityXPreparations, xNormalLinear] using
          (x_quarter_turn_hidden_normal_form
            (symmetricCorrelation (c 0) 0 (c 1) 0 (c 2) (-(c 1)))
            (symmetric_correlation_transpose (c 0) 0 (c 1) 0 (c 2) (-(c 1)))).mpr
              ⟨c 0, c 1, c 2, rfl⟩)
    (by
      intro p hp
      obtain ⟨ha, hb, hc⟩ :=
        (observationMap_ker_iff 2 identityXPreparations p).mp hp
      have hsym : p.2.2.transpose = p.2.2 := by
        apply (oriented_correlation_zero_iff_symmetric _).mp
        simpa [identityXPreparations] using hc 0
      have hx : orientedCorrelation
          (rotationAbout (Real.pi / 2) axisX * p.2.2) = 0 := by
        simpa [identityXPreparations] using hc 1
      obtain ⟨t, u, v, hform⟩ :=
        (x_quarter_turn_hidden_normal_form p.2.2 hsym).mp hx
      refine ⟨![t, u, v], ?_⟩
      rcases p with ⟨a, b, T⟩
      simp only at ha hb hform ⊢
      subst a
      subst b
      simpa [xNormalLinear] using hform)
    (by
      exact x_quarter_turn_normal_form_injective)
  omega

/-- Adding the y quarter-turn leaves one hidden real parameter and
gives exact rank fourteen. -/
theorem identity_xy_observation_finrank :
    Module.finrank ℝ
      (LinearMap.range (observationMap 3 identityXYPreparations)) = 14 := by
  have hsum := observation_rank_of_kernel_parameters 3 1
    identityXYPreparations xyNormalLinear (by
      intro c
      apply (observationMap_ker_iff 3 identityXYPreparations _).mpr
      refine ⟨rfl, rfl, ?_⟩
      have hsym := symmetric_correlation_transpose
        (c 0) 0 (c 0) 0 0 (-(c 0))
      have hboth :=
        (xy_quarter_turns_hidden_normal_form
          (symmetricCorrelation (c 0) 0 (c 0) 0 0 (-(c 0)))
          hsym).mpr ⟨c 0, rfl⟩
      intro j
      fin_cases j
      · simpa [identityXYPreparations, xyNormalLinear] using
          (oriented_correlation_zero_iff_symmetric _).mpr hsym
      · simpa [identityXYPreparations, xyNormalLinear] using hboth.1
      · simpa [identityXYPreparations, xyNormalLinear] using hboth.2)
    (by
      intro p hp
      obtain ⟨ha, hb, hc⟩ :=
        (observationMap_ker_iff 3 identityXYPreparations p).mp hp
      have hsym : p.2.2.transpose = p.2.2 := by
        apply (oriented_correlation_zero_iff_symmetric _).mp
        simpa [identityXYPreparations] using hc 0
      have hx : orientedCorrelation
          (rotationAbout (Real.pi / 2) axisX * p.2.2) = 0 := by
        simpa [identityXYPreparations] using hc 1
      have hy : orientedCorrelation
          (rotationAbout (Real.pi / 2) axisY * p.2.2) = 0 := by
        simpa [identityXYPreparations] using hc 2
      obtain ⟨t, hform⟩ :=
        (xy_quarter_turns_hidden_normal_form p.2.2 hsym).mp ⟨hx, hy⟩
      refine ⟨![t], ?_⟩
      rcases p with ⟨a, b, T⟩
      simp only at ha hb hform ⊢
      subst a
      subst b
      simpa [xyNormalLinear] using hform)
    (by
      intro c d h
      have h0 : c 0 = d 0 :=
        xy_quarter_turn_normal_form_injective h
      funext i
      fin_cases i
      exact h0)
  omega

/-- The fourth setting removes the last hidden direction, so the
fifteen-coordinate observation map is injective and has full rank. -/
theorem identity_xyz_observation_finrank :
    Module.finrank ℝ
      (LinearMap.range (observationMap 4 identityXYZPreparations)) = 15 := by
  have hinj : Function.Injective (observationMap 4 identityXYZPreparations) := by
    intro p q h
    have hk : p - q ∈
        LinearMap.ker (observationMap 4 identityXYZPreparations) := by
      rw [LinearMap.mem_ker, map_sub, h, sub_self]
    obtain ⟨ha, hb, hc⟩ :=
      (observationMap_ker_iff 4 identityXYZPreparations (p - q)).mp hk
    have hsym : (p - q).2.2.transpose = (p - q).2.2 := by
      apply (oriented_correlation_zero_iff_symmetric _).mp
      simpa [identityXYZPreparations] using hc 0
    have hx : orientedCorrelation
        (rotationAbout (Real.pi / 2) axisX * (p - q).2.2) = 0 := by
      simpa [identityXYZPreparations] using hc 1
    have hy : orientedCorrelation
        (rotationAbout (Real.pi / 2) axisY * (p - q).2.2) = 0 := by
      simpa [identityXYZPreparations] using hc 2
    have hz : orientedCorrelation
        (rotationAbout (Real.pi / 2) axisZ * (p - q).2.2) = 0 := by
      simpa [identityXYZPreparations] using hc 3
    have hT := xyz_quarter_turns_hidden_zero (p - q).2.2
      hsym hx hy hz
    apply sub_eq_zero.mp
    apply Prod.ext
    · exact ha
    · exact Prod.ext hb hT
  calc
    Module.finrank ℝ
        (LinearMap.range (observationMap 4 identityXYZPreparations)) =
      Module.finrank ℝ BlochData :=
        LinearMap.finrank_range_of_inj hinj
    _ = 15 := bloch_data_finrank

end Continuance.SpinReadout
