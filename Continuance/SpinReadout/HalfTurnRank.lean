import Continuance.SpinReadout.RankLadder
/-! # PUB05 coordinate half-turn endpoint

The paper's identity preparation plus three actual π-rotations about the
coordinate axes has a three-dimensional diagonal-correlation kernel. This
module computes its exact observation rank and connects that record with
the complete prepared histories.
-/

namespace Continuance.SpinReadout
noncomputable def xHalf : Correlation3 := ![![1,0,0],![0,-1,0],![0,0,-1]]
noncomputable def yHalf : Correlation3 := ![![-1,0,0],![0,1,0],![0,0,-1]]
noncomputable def zHalf : Correlation3 := ![![-1,0,0],![0,-1,0],![0,0,1]]
private theorem xHalf_eq : rotationAbout Real.pi axisX = xHalf := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rotationAbout, rotationAxis, axisX, xHalf]
private theorem yHalf_eq : rotationAbout Real.pi axisY = yHalf := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rotationAbout, rotationAxis, axisY, yHalf]
private theorem zHalf_eq : rotationAbout Real.pi axisZ = zHalf := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rotationAbout, rotationAxis, axisZ, zHalf]
private theorem offdiag_from_records (T : Correlation3)
    (hI : orientedCorrelation T = 0)
    (hX : orientedCorrelation (xHalf * T) = 0)
    (hY : orientedCorrelation (yHalf * T) = 0) :
    T 0 1 = 0 ∧ T 1 0 = 0 ∧ T 0 2 = 0 ∧ T 2 0 = 0 ∧
    T 1 2 = 0 ∧ T 2 1 = 0 := by
  have hi0 := congrArg (fun v : Bloch3 => v 0) hI
  have hi1 := congrArg (fun v : Bloch3 => v 1) hI
  have hi2 := congrArg (fun v : Bloch3 => v 2) hI
  have hx1 := congrArg (fun v : Bloch3 => v 1) hX
  have hx2 := congrArg (fun v : Bloch3 => v 2) hX
  have hy0 := congrArg (fun v : Bloch3 => v 0) hY
  norm_num [orientedCorrelation] at hi0 hi1 hi2 hx1 hx2 hy0
  simp only [Matrix.mul_apply, Fin.sum_univ_three] at hx1 hx2 hy0
  norm_num [xHalf, yHalf] at hx1 hx2 hy0
  repeat (first | constructor | linarith)
/-- The literal four settings printed at paper line 148. -/
noncomputable def halfTurnPreparations : Fin 4 → Correlation3 :=
  ![1, rotationAbout Real.pi axisX,
    rotationAbout Real.pi axisY, rotationAbout Real.pi axisZ]

def diagonalThreeLinear : (Fin 3 → ℝ) →ₗ[ℝ] Correlation3 where
  toFun c := Matrix.diagonal c
  map_add' := by
    intro c d
    ext i j
    by_cases h : i = j <;> simp [h]
  map_smul' := by
    intro a c
    ext i j
    simp [Matrix.diagonal_apply]

private theorem oriented_diagonal_product_zero (a b : Fin 3 → ℝ) :
    orientedCorrelation (Matrix.diagonal a * Matrix.diagonal b) = 0 := by
  rw [Matrix.diagonal_mul_diagonal]
  funext i
  fin_cases i <;> simp [orientedCorrelation]

private theorem xHalf_diagonal : xHalf = Matrix.diagonal ![1,-1,-1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl
private theorem yHalf_diagonal : yHalf = Matrix.diagonal ![-1,1,-1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl
private theorem zHalf_diagonal : zHalf = Matrix.diagonal ![-1,-1,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem half_turn_preparation_diagonal (j : Fin 4) :
    ∃ d : Fin 3 → ℝ, halfTurnPreparations j = Matrix.diagonal d := by
  fin_cases j
  · refine ⟨![1,1,1], ?_⟩
    change (1 : Correlation3) = Matrix.diagonal ![1,1,1]
    ext i k
    fin_cases i <;> fin_cases k <;> rfl
  · refine ⟨![1,-1,-1], ?_⟩
    change rotationAbout Real.pi axisX = Matrix.diagonal ![1,-1,-1]
    rw [xHalf_eq, xHalf_diagonal]
  · refine ⟨![-1,1,-1], ?_⟩
    change rotationAbout Real.pi axisY = Matrix.diagonal ![-1,1,-1]
    rw [yHalf_eq, yHalf_diagonal]
  · refine ⟨![-1,-1,1], ?_⟩
    change rotationAbout Real.pi axisZ = Matrix.diagonal ![-1,-1,1]
    rw [zHalf_eq, zHalf_diagonal]

private theorem diagonal_record_zero (c : Fin 3 → ℝ) (j : Fin 4) :
    orientedCorrelation (halfTurnPreparations j * diagonalThreeLinear c) = 0 := by
  obtain ⟨d, hd⟩ := half_turn_preparation_diagonal j
  rw [hd]
  exact oriented_diagonal_product_zero d c
/-- All and only diagonal correlation perturbations remain invisible;
therefore the exact observable rank is twelve. -/
theorem half_turn_observation_finrank :
    Module.finrank ℝ
      (LinearMap.range (observationMap 4 halfTurnPreparations)) = 12 := by
  have hsum := observation_rank_of_kernel_parameters 4 3
    halfTurnPreparations diagonalThreeLinear (by
      intro c
      apply (observationMap_ker_iff 4 halfTurnPreparations _).mpr
      refine ⟨rfl, rfl, ?_⟩
      exact diagonal_record_zero c)
    (by
      intro p hp
      obtain ⟨ha, hb, hc⟩ :=
        (observationMap_ker_iff 4 halfTurnPreparations p).mp hp
      have hI : orientedCorrelation p.2.2 = 0 := by
        simpa [halfTurnPreparations] using hc 0
      have hX : orientedCorrelation (xHalf * p.2.2) = 0 := by
        simpa [halfTurnPreparations, xHalf_eq] using hc 1
      have hY : orientedCorrelation (yHalf * p.2.2) = 0 := by
        simpa [halfTurnPreparations, yHalf_eq] using hc 2
      obtain ⟨h01,h10,h02,h20,h12,h21⟩ :=
        offdiag_from_records p.2.2 hI hX hY
      refine ⟨fun i => p.2.2 i i, ?_⟩
      rcases p with ⟨a,b,T⟩
      simp only at ha hb h01 h10 h02 h20 h12 h21 ⊢
      subst a
      subst b
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · change T = Matrix.diagonal (fun i => T i i)
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [h01,h10,h02,h20,h12,h21])
    (by
      intro c d h
      funext i
      have he := congrArg (fun M : Correlation3 => M i i) h
      simpa [diagonalThreeLinear, Matrix.diagonal_apply] using he)
  omega
/-- For these settings, equality of the finite linear record is equivalent
to equality of every full prepared exchange history. -/
theorem half_turn_observation_eq_iff_prepared_histories (p q : BlochData) :
    observationMap 4 halfTurnPreparations p =
      observationMap 4 halfTurnPreparations q ↔
    ∀ j phase, preparedHistory (halfTurnPreparations j)
      p.1 p.2.1 p.2.2 phase =
      preparedHistory (halfTurnPreparations j)
        q.1 q.2.1 q.2.2 phase := by
  exact observation_eq_iff_prepared_histories 3 halfTurnPreparations rfl p q
end Continuance.SpinReadout
