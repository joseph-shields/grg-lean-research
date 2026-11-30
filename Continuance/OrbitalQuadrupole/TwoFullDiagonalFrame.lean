import Continuance.OrbitalQuadrupole.TwoFullInformationFrame
import Continuance.OrbitalQuadrupole.TwoFullFrame
import Continuance.OrbitalQuadrupole.TwoFullFrobeniusEquiv

/-!
# PUB06 Proposition 4.2: physical diagonalizing frame

For every pair of unit normals, an orthogonal physical frame conjugates the
normal Gram matrix to diag(1+c,1-c,0), where c is the absolute normal dot
product. The nonparallel construction uses normalized sum, difference, and
cross-product axes after orienting the second normal. The parallel endpoint
uses an auxiliary unit direction. The resulting canonical information form
is proved equal to the actual two-vector readout for every STF tensor.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

private theorem two_full_plus_sq (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) :
    (n+m) ⬝ᵥ (n+m) = 2*(1+twoFullC n m) := by
  simp [dotProduct_add, twoFullC, hn, hm, dotProduct_comm]
  ring

private theorem two_full_minus_sq (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) :
    (n-m) ⬝ᵥ (n-m) = 2*(1-twoFullC n m) := by
  simp [dotProduct_sub, twoFullC, hn, hm, dotProduct_comm]
  ring

private theorem two_full_cross_sq (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) :
    (n ⨯₃ m) ⬝ᵥ (n ⨯₃ m) = 1-(twoFullC n m)^2 := by
  rw [cross_dot_cross]
  simp [hn,hm,twoFullC,dotProduct_comm]
  ring

private theorem two_full_plus_minus_orthogonal (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) :
    (n+m) ⬝ᵥ (n-m) = 0 := by
  simp [dotProduct_add, dotProduct_sub, hn, hm, dotProduct_comm]
  ring

noncomputable def twoFullPlusAxis (n m : Vector3) : Vector3 :=
  (1 / Real.sqrt (2*(1+twoFullC n m))) • (n+m)
noncomputable def twoFullMinusAxis (n m : Vector3) : Vector3 :=
  (1 / Real.sqrt (2*(1-twoFullC n m))) • (n-m)
noncomputable def twoFullCrossAxis (n m : Vector3) : Vector3 :=
  (1 / Real.sqrt (1-(twoFullC n m)^2)) • (n ⨯₃ m)

private theorem scaled_vector_unit (v : Vector3) (r : ℝ)
    (hr : 0 < r) (hv : v ⬝ᵥ v = r) :
    ((1/Real.sqrt r) • v) ⬝ᵥ ((1/Real.sqrt r) • v) = 1 := by
  rw [smul_dotProduct, dotProduct_smul, hv]
  dsimp only [smul_eq_mul]
  have hs : (Real.sqrt r)^2 = r := Real.sq_sqrt (le_of_lt hr)
  have hn : Real.sqrt r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hr)
  field_simp
  nlinarith [hs]

private theorem two_full_cross_scale_pos (n m : Vector3)
    (hc0 : 0 ≤ twoFullC n m) (hc1 : twoFullC n m < 1) :
    0 < 1 - (twoFullC n m)^2 := by
  have hp : 0 < (1 - twoFullC n m)*(1 + twoFullC n m) :=
    mul_pos (sub_pos.mpr hc1) (by linarith)
  nlinarith

theorem two_full_plus_axis_unit (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1)
    (hc0 : 0 ≤ twoFullC n m) :
    twoFullPlusAxis n m ⬝ᵥ twoFullPlusAxis n m = 1 := by
  exact scaled_vector_unit (n+m) (2*(1+twoFullC n m))
    (by nlinarith) (two_full_plus_sq n m hn hm)

theorem two_full_minus_axis_unit (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1)
    (hc1 : twoFullC n m < 1) :
    twoFullMinusAxis n m ⬝ᵥ twoFullMinusAxis n m = 1 := by
  exact scaled_vector_unit (n-m) (2*(1-twoFullC n m))
    (by nlinarith) (two_full_minus_sq n m hn hm)

theorem two_full_cross_axis_unit (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1)
    (hc0 : 0 ≤ twoFullC n m) (hc1 : twoFullC n m < 1) :
    twoFullCrossAxis n m ⬝ᵥ twoFullCrossAxis n m = 1 := by
  exact scaled_vector_unit (n ⨯₃ m) (1-(twoFullC n m)^2)
    (two_full_cross_scale_pos n m hc0 hc1)
    (two_full_cross_sq n m hn hm)

theorem two_full_plus_minus_axis_orthogonal (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) :
    twoFullPlusAxis n m ⬝ᵥ twoFullMinusAxis n m = 0 := by
  rw [twoFullPlusAxis, twoFullMinusAxis, smul_dotProduct,
    dotProduct_smul, two_full_plus_minus_orthogonal n m hn hm]
  simp

theorem two_full_plus_cross_axis_orthogonal (n m : Vector3) :
    twoFullPlusAxis n m ⬝ᵥ twoFullCrossAxis n m = 0 := by
  simp [twoFullPlusAxis, twoFullCrossAxis,
    smul_dotProduct, dotProduct_smul, dotProduct_add]

theorem two_full_minus_cross_axis_orthogonal (n m : Vector3) :
    twoFullMinusAxis n m ⬝ᵥ twoFullCrossAxis n m = 0 := by
  simp [twoFullMinusAxis, twoFullCrossAxis,
    smul_dotProduct, dotProduct_smul, dotProduct_sub]

noncomputable def twoFullDiagonalFrameRows (n m : Vector3) : Tensor3 :=
  ![twoFullPlusAxis n m, twoFullMinusAxis n m,
    twoFullCrossAxis n m]

noncomputable def twoFullDiagonalFrame (n m : Vector3) : Tensor3 :=
  (twoFullDiagonalFrameRows n m).transpose

theorem two_full_diagonal_frame_orthogonal (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1)
    (hc0 : 0 ≤ twoFullC n m) (hc1 : twoFullC n m < 1) :
    (twoFullDiagonalFrame n m).transpose *
      twoFullDiagonalFrame n m = 1 := by
  ext i j
  change (twoFullDiagonalFrameRows n m) i ⬝ᵥ
    (twoFullDiagonalFrameRows n m) j = (1 : Tensor3) i j
  fin_cases i <;> fin_cases j <;>
    simp [twoFullDiagonalFrameRows,
      two_full_plus_axis_unit n m hn hm hc0,
      two_full_minus_axis_unit n m hn hm hc1,
      two_full_cross_axis_unit n m hn hm hc0 hc1,
      two_full_plus_minus_axis_orthogonal n m hn hm,
      two_full_plus_cross_axis_orthogonal n m,
      two_full_minus_cross_axis_orthogonal n m,
      dotProduct_comm]
  all_goals rw [dotProduct_comm]
  all_goals simp [two_full_plus_minus_axis_orthogonal n m hn hm,
    two_full_plus_cross_axis_orthogonal n m,
    two_full_minus_cross_axis_orthogonal n m]

theorem two_full_plus_axis_eigenvector (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) :
    twoFullNormalGram n m *ᵥ twoFullPlusAxis n m =
      (1 + twoFullC n m) • twoFullPlusAxis n m := by
  rw [twoFullPlusAxis, Matrix.mulVec_smul,
    two_full_normal_gram_plus_eigenvector n m hn hm]
  simp [twoFullC, smul_smul, mul_comm]

theorem two_full_minus_axis_eigenvector (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) :
    twoFullNormalGram n m *ᵥ twoFullMinusAxis n m =
      (1 - twoFullC n m) • twoFullMinusAxis n m := by
  rw [twoFullMinusAxis, Matrix.mulVec_smul,
    two_full_normal_gram_minus_eigenvector n m hn hm]
  simp [twoFullC, smul_smul, mul_comm]

theorem two_full_cross_axis_kernel (n m : Vector3) :
    twoFullNormalGram n m *ᵥ twoFullCrossAxis n m = 0 := by
  rw [twoFullCrossAxis, Matrix.mulVec_smul,
    two_full_normal_gram_cross_kernel]
  simp

theorem two_full_diagonal_frame_col0 (n m : Vector3) :
    (twoFullDiagonalFrame n m).col 0 = twoFullPlusAxis n m := by
  ext i
  fin_cases i <;>
    rfl

theorem two_full_diagonal_frame_col1 (n m : Vector3) :
    (twoFullDiagonalFrame n m).col 1 = twoFullMinusAxis n m := by
  ext i
  fin_cases i <;>
    rfl

theorem two_full_diagonal_frame_col2 (n m : Vector3) :
    (twoFullDiagonalFrame n m).col 2 = twoFullCrossAxis n m := by
  ext i
  fin_cases i <;>
    rfl

theorem two_full_normal_gram_diagonalizes (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) :
    twoFullNormalGram n m * twoFullDiagonalFrame n m =
      twoFullDiagonalFrame n m *
        twoFullDiagonalNormalGram (1+twoFullC n m)
          (1-twoFullC n m) := by
  ext i j
  fin_cases j
  · calc
      (twoFullNormalGram n m * twoFullDiagonalFrame n m) i 0 =
          (twoFullNormalGram n m *ᵥ (twoFullDiagonalFrame n m).col 0) i := rfl
      _ = (twoFullNormalGram n m *ᵥ twoFullPlusAxis n m) i := by
        rw [two_full_diagonal_frame_col0]
      _ = ((1+twoFullC n m) • twoFullPlusAxis n m) i :=
        congrFun (two_full_plus_axis_eigenvector n m hn hm) i
      _ = (twoFullDiagonalFrame n m *
          twoFullDiagonalNormalGram (1+twoFullC n m)
            (1-twoFullC n m)) i 0 := by
        have hc := congrFun (two_full_diagonal_frame_col0 n m) i
        simp [twoFullDiagonalNormalGram, Matrix.mul_diagonal,
          Matrix.col, Pi.smul_apply, hc, mul_comm]
        left
        exact hc.symm
  · calc
      (twoFullNormalGram n m * twoFullDiagonalFrame n m) i 1 =
          (twoFullNormalGram n m *ᵥ (twoFullDiagonalFrame n m).col 1) i := rfl
      _ = (twoFullNormalGram n m *ᵥ twoFullMinusAxis n m) i := by
        rw [two_full_diagonal_frame_col1]
      _ = ((1-twoFullC n m) • twoFullMinusAxis n m) i :=
        congrFun (two_full_minus_axis_eigenvector n m hn hm) i
      _ = (twoFullDiagonalFrame n m *
          twoFullDiagonalNormalGram (1+twoFullC n m)
            (1-twoFullC n m)) i 1 := by
        have hc := congrFun (two_full_diagonal_frame_col1 n m) i
        simp [twoFullDiagonalNormalGram, Matrix.mul_diagonal,
          Matrix.col, Pi.smul_apply, hc, mul_comm]
        left
        exact hc.symm
  · calc
      (twoFullNormalGram n m * twoFullDiagonalFrame n m) i 2 =
          (twoFullNormalGram n m *ᵥ (twoFullDiagonalFrame n m).col 2) i := rfl
      _ = (twoFullNormalGram n m *ᵥ twoFullCrossAxis n m) i := by
        rw [two_full_diagonal_frame_col2]
      _ = (0:Vector3) i := congrFun (two_full_cross_axis_kernel n m) i
      _ = (twoFullDiagonalFrame n m *
          twoFullDiagonalNormalGram (1+twoFullC n m)
            (1-twoFullC n m)) i 2 := by
        simp [twoFullDiagonalNormalGram, Matrix.mul_diagonal]

theorem two_full_normal_gram_diagonal_frame (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1)
    (hc0 : 0 ≤ twoFullC n m) (hc1 : twoFullC n m < 1) :
    (twoFullDiagonalFrame n m).transpose * twoFullNormalGram n m *
      twoFullDiagonalFrame n m =
        twoFullDiagonalNormalGram (1+twoFullC n m)
          (1-twoFullC n m) := by
  rw [Matrix.mul_assoc, two_full_normal_gram_diagonalizes n m hn hm,
    ← Matrix.mul_assoc,
    two_full_diagonal_frame_orthogonal n m hn hm hc0 hc1,
    Matrix.one_mul]

private theorem vector3_dot_self_nonneg (v : Vector3) :
    0 ≤ v ⬝ᵥ v := by
  simp [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

theorem two_full_c_abs_le_one (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) :
    |twoFullC n m| ≤ 1 := by
  have hp := vector3_dot_self_nonneg (n+m)
  have hm' := vector3_dot_self_nonneg (n-m)
  rw [two_full_plus_sq n m hn hm] at hp
  rw [two_full_minus_sq n m hn hm] at hm'
  rw [abs_le]
  constructor <;> linarith

noncomputable def twoFullAlignedNormal (n m : Vector3) : Vector3 :=
  if 0 ≤ twoFullC n m then m else -m

theorem two_full_aligned_c (n m : Vector3) :
    twoFullC n (twoFullAlignedNormal n m) =
      |twoFullC n m| := by
  by_cases h : 0 ≤ twoFullC n m
  · simp [twoFullAlignedNormal, h, abs_of_nonneg h]
  · have hlt : twoFullC n m < 0 := lt_of_not_ge h
    rw [twoFullAlignedNormal, if_neg h]
    simp only [twoFullC, dotProduct_neg]
    exact (abs_of_neg (show n ⬝ᵥ m < 0 from hlt)).symm

theorem two_full_aligned_unit (n m : Vector3)
    (hm : m ⬝ᵥ m = 1) :
    twoFullAlignedNormal n m ⬝ᵥ twoFullAlignedNormal n m = 1 := by
  by_cases h : 0 ≤ twoFullC n m
  · simpa [twoFullAlignedNormal, h] using hm
  · simpa [twoFullAlignedNormal, h] using hm

theorem two_full_aligned_normal_gram (n m : Vector3) :
    twoFullNormalGram n (twoFullAlignedNormal n m) =
      twoFullNormalGram n m := by
  by_cases h : 0 ≤ twoFullC n m
  · simp [twoFullAlignedNormal, h]
  · ext i j
    simp [twoFullAlignedNormal, h, twoFullNormalGram,
      Matrix.vecMulVec, Pi.neg_apply]

theorem two_full_aligned_diagonal_frame_orthogonal (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1)
    (hc1 : |twoFullC n m| < 1) :
    (twoFullDiagonalFrame n (twoFullAlignedNormal n m)).transpose *
      twoFullDiagonalFrame n (twoFullAlignedNormal n m) = 1 := by
  apply two_full_diagonal_frame_orthogonal n (twoFullAlignedNormal n m)
    hn (two_full_aligned_unit n m hm)
  · rw [two_full_aligned_c]
    exact abs_nonneg _
  · rwa [two_full_aligned_c]

theorem two_full_aligned_normal_gram_diagonal (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1)
    (hc1 : |twoFullC n m| < 1) :
    let E := twoFullDiagonalFrame n (twoFullAlignedNormal n m)
    E.transpose * twoFullNormalGram n m * E =
      twoFullDiagonalNormalGram (1+|twoFullC n m|)
        (1-|twoFullC n m|) := by
  dsimp
  rw [← two_full_aligned_normal_gram n m]
  convert two_full_normal_gram_diagonal_frame
    n (twoFullAlignedNormal n m) hn (two_full_aligned_unit n m hm)
    (by rw [two_full_aligned_c]; exact abs_nonneg _)
    (by rwa [two_full_aligned_c]) using 1 <;>
    rw [two_full_aligned_c]

private theorem orthogonal_mul_transpose_self (E : Tensor3)
    (hE : E.transpose * E = 1) : E * E.transpose = 1 := by
  have hmem : E ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr hE
  exact (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hmem

theorem two_full_aligned_actual_information_form
    (n m : Vector3) (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1)
    (hc1 : |twoFullC n m| < 1) (v : Fin 5 → ℝ) :
    let E := twoFullDiagonalFrame n (twoFullAlignedNormal n m)
    let hE := two_full_aligned_diagonal_frame_orthogonal n m hn hm hc1
    v ⬝ᵥ (twoFullDiagonalInformationMatrix
        (1+|twoFullC n m|) (1-|twoFullC n m|) *ᵥ v) =
      twoFullReadingNormSquared n m
        (rotatePrintedTensor E hE
          ⟨stfMatrix (twoFullFrobeniusCoordinates v),
            stf_matrix_is_stf _⟩) := by
  dsimp
  let E := twoFullDiagonalFrame n (twoFullAlignedNormal n m)
  have hE : E.transpose * E = 1 :=
    two_full_aligned_diagonal_frame_orthogonal n m hn hm hc1
  let p := E.transpose *ᵥ n
  let q := E.transpose *ᵥ m
  have hB : twoFullNormalGram p q =
      twoFullDiagonalNormalGram (1+|twoFullC n m|)
        (1-|twoFullC n m|) := by
    rw [two_full_normal_gram_rotates]
    exact two_full_aligned_normal_gram_diagonal n m hn hm hc1
  have hEEt : E * E.transpose = 1 := orthogonal_mul_transpose_self E hE
  have hp : E *ᵥ p = n := by
    dsimp [p]
    rw [Matrix.mulVec_mulVec, hEEt, Matrix.one_mulVec]
  have hq : E *ᵥ q = m := by
    dsimp [q]
    rw [Matrix.mulVec_mulVec, hEEt, Matrix.one_mulVec]
  have hactual := two_full_reading_norm_orthogonal_invariant E hE p q
    ⟨stfMatrix (twoFullFrobeniusCoordinates v),
      stf_matrix_is_stf _⟩
  rw [hp,hq] at hactual
  exact (two_full_diagonal_information_actual_readout p q
    (1+|twoFullC n m|) (1-|twoFullC n m|) hB v).trans hactual.symm

private theorem printed_e1_unit : printedE1 ⬝ᵥ printedE1 = 1 := by
  simp [printedE1, dotProduct, Fin.sum_univ_three]

private theorem printed_e2_unit : printedE2 ⬝ᵥ printedE2 = 1 := by
  simp [printedE2, dotProduct, Fin.sum_univ_three]

theorem two_full_exists_auxiliary_unit_normal (n : Vector3) :
    ∃ k : Vector3, k ⬝ᵥ k = 1 ∧ ∀ a : ℝ, a • n ≠ k := by
  by_cases h : ∀ a : ℝ, a • n ≠ printedE1
  · exact ⟨printedE1, printed_e1_unit, h⟩
  · push_neg at h
    obtain ⟨a, ha⟩ := h
    refine ⟨printedE2, printed_e2_unit, ?_⟩
    intro b hb
    have ha0 := congrFun ha (0:Fin 3)
    have hb0 := congrFun hb (0:Fin 3)
    have hb1 := congrFun hb (1:Fin 3)
    simp [printedE1, printedE2, Pi.smul_apply] at ha0 hb0 hb1
    have hn0 : n 0 ≠ 0 := by
      intro hn
      simp [hn] at ha0
    have hbzero : b = 0 := hb0.resolve_right hn0
    simp [hbzero] at hb1

theorem two_full_aligned_parallel_eq (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1)
    (hc : |twoFullC n m| = 1) :
    twoFullAlignedNormal n m = n := by
  have hs := two_full_minus_sq n (twoFullAlignedNormal n m)
    hn (two_full_aligned_unit n m hm)
  rw [two_full_aligned_c, hc] at hs
  have hz : n - twoFullAlignedNormal n m = 0 :=
    dotProduct_self_eq_zero.mp (by linarith)
  exact (sub_eq_zero.mp hz).symm

theorem two_full_parallel_normal_gram (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1)
    (hc : |twoFullC n m| = 1) :
    twoFullNormalGram n m = twoFullNormalGram n n := by
  rw [← two_full_aligned_normal_gram n m,
    two_full_aligned_parallel_eq n m hn hm hc]

private theorem two_full_e1_normal_gram :
    twoFullNormalGram printedE1 printedE1 =
      twoFullDiagonalNormalGram 2 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoFullNormalGram, twoFullDiagonalNormalGram,
      Matrix.vecMulVec, Matrix.diagonal, printedE1] <;> norm_num

theorem two_full_parallel_diagonal_frame_exists (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1)
    (hc : |twoFullC n m| = 1) :
    ∃ E : Tensor3,
      E.transpose * E = 1 ∧
      E.transpose * twoFullNormalGram n m * E =
        twoFullDiagonalNormalGram 2 0 := by
  obtain ⟨k,hk,hnot⟩ := two_full_exists_auxiliary_unit_normal n
  let E := twoFullFrameMatrix n k
  have hE : E.transpose * E = 1 :=
    two_full_frame_transpose_mul_self n k hn hk hnot
  refine ⟨E,hE,?_⟩
  rw [two_full_parallel_normal_gram n m hn hm hc]
  have hfirst : E *ᵥ printedE1 = n := two_full_frame_first n k
  rw [← hfirst, two_full_normal_gram_rotates E printedE1 printedE1]
  simp [← Matrix.mul_assoc, hE, two_full_e1_normal_gram]
  rw [Matrix.mul_assoc, hE, Matrix.mul_one]

theorem two_full_diagonal_frame_exists (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) :
    ∃ E : Tensor3,
      E.transpose * E = 1 ∧
      E.transpose * twoFullNormalGram n m * E =
        twoFullDiagonalNormalGram (1+|twoFullC n m|)
          (1-|twoFullC n m|) := by
  rcases lt_or_eq_of_le (two_full_c_abs_le_one n m hn hm) with hlt | heq
  · let E := twoFullDiagonalFrame n (twoFullAlignedNormal n m)
    refine ⟨E,
      two_full_aligned_diagonal_frame_orthogonal n m hn hm hlt, ?_⟩
    exact two_full_aligned_normal_gram_diagonal n m hn hm hlt
  · obtain ⟨E,hE,hdiag⟩ :=
      two_full_parallel_diagonal_frame_exists n m hn hm heq
    refine ⟨E,hE,?_⟩
    convert hdiag using 1 <;> norm_num [heq]

theorem two_full_actual_information_in_frame
    (n m : Vector3) (E : Tensor3) (hE : E.transpose * E = 1)
    (hdiag : E.transpose * twoFullNormalGram n m * E =
      twoFullDiagonalNormalGram (1+|twoFullC n m|)
        (1-|twoFullC n m|)) (v : Fin 5 → ℝ) :
    v ⬝ᵥ (twoFullDiagonalInformationMatrix
        (1+|twoFullC n m|) (1-|twoFullC n m|) *ᵥ v) =
      twoFullReadingNormSquared n m
        (rotatePrintedTensor E hE
          ⟨stfMatrix (twoFullFrobeniusCoordinates v),
            stf_matrix_is_stf _⟩) := by
  let p := E.transpose *ᵥ n
  let q := E.transpose *ᵥ m
  have hB : twoFullNormalGram p q =
      twoFullDiagonalNormalGram (1+|twoFullC n m|)
        (1-|twoFullC n m|) := by
    rw [two_full_normal_gram_rotates]
    exact hdiag
  have hEEt : E * E.transpose = 1 := orthogonal_mul_transpose_self E hE
  have hp : E *ᵥ p = n := by
    dsimp [p]
    rw [Matrix.mulVec_mulVec, hEEt, Matrix.one_mulVec]
  have hq : E *ᵥ q = m := by
    dsimp [q]
    rw [Matrix.mulVec_mulVec, hEEt, Matrix.one_mulVec]
  have hactual := two_full_reading_norm_orthogonal_invariant E hE p q
    ⟨stfMatrix (twoFullFrobeniusCoordinates v),
      stf_matrix_is_stf _⟩
  rw [hp,hq] at hactual
  exact (two_full_diagonal_information_actual_readout p q
    (1+|twoFullC n m|) (1-|twoFullC n m|) hB v).trans hactual.symm

theorem two_full_actual_information_representation
    (n m : Vector3) (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) :
    ∃ E : Tensor3, ∃ hE : E.transpose * E = 1,
      ∀ v : Fin 5 → ℝ,
        v ⬝ᵥ (twoFullDiagonalInformationMatrix
          (1+|twoFullC n m|) (1-|twoFullC n m|) *ᵥ v) =
          twoFullReadingNormSquared n m
            (rotatePrintedTensor E hE
              ⟨stfMatrix (twoFullFrobeniusCoordinates v),
                stf_matrix_is_stf _⟩) := by
  obtain ⟨E,hE,hdiag⟩ := two_full_diagonal_frame_exists n m hn hm
  exact ⟨E,hE,two_full_actual_information_in_frame n m E hE hdiag⟩

theorem two_full_rotate_stf_surjective (E : Tensor3)
    (hE : E.transpose * E = 1) (Q : stfSubspace) :
    ∃ P : stfSubspace, rotatePrintedTensor E hE P = Q := by
  have hEEt : E * E.transpose = 1 := orthogonal_mul_transpose_self E hE
  refine ⟨rotatePrintedTensor E.transpose hEEt Q, ?_⟩
  apply Subtype.ext
  change E * (E.transpose * Q.val * E) * E.transpose = Q.val
  simp [Matrix.mul_assoc, hEEt, hE]
  rw [← Matrix.mul_assoc, hEEt, Matrix.one_mul]

theorem two_full_rotated_frobenius_stf_surjective (E : Tensor3)
    (hE : E.transpose * E = 1) (Q : stfSubspace) :
    ∃ v : Fin 5 → ℝ,
      rotatePrintedTensor E hE
        ⟨stfMatrix (twoFullFrobeniusCoordinates v),
          stf_matrix_is_stf _⟩ = Q := by
  obtain ⟨P,hP⟩ := two_full_rotate_stf_surjective E hE Q
  obtain ⟨v,hv⟩ := two_full_frobenius_stf_surjective P
  refine ⟨v,?_⟩
  have hPv : P = ⟨stfMatrix (twoFullFrobeniusCoordinates v),
      stf_matrix_is_stf _⟩ := Subtype.ext hv.symm
  simpa [hPv] using hP

end Continuance.OrbitalQuadrupole
