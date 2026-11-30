import Continuance.OrbitalQuadrupole.TwoFullRotatedInverse
import Mathlib.LinearAlgebra.CrossProduct

/-!
# PUB06 Theorem 4.1: the source Gram-Schmidt frame

For two nonparallel unit normals, the source uses `c = n ⬝ m`,
`s = sqrt (1 - c²)`, `e₁ = n`, `e₂ = (m - c n) / s`, and `e₃ = e₁ × e₂`.
The proofs establish `s > 0`, orthonormality, exact placement of both normals,
and recovery by the printed matrix after rotating back to physical coordinates.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

/-- Dot product of the two unit normals. -/
def twoFullC (n m : Vector3) : ℝ := n ⬝ᵥ m
/-- Positive Gram-Schmidt denominator away from parallel normals. -/
noncomputable def twoFullS (n m : Vector3) : ℝ := Real.sqrt (1 - (twoFullC n m) ^ 2)

theorem two_full_one_sub_c_sq_pos (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1)
    (hnotparallel : ∀ c : ℝ, c • n ≠ m) :
    0 < 1 - (twoFullC n m) ^ 2 := by
  have hnzero : n ≠ 0 := by
    intro h
    simp [h] at hn
  have hli : LinearIndependent ℝ ![n, m] :=
    (LinearIndependent.pair_iff' hnzero).mpr hnotparallel
  have hcross : n ⨯₃ m ≠ 0 :=
    crossProduct_ne_zero_iff_linearIndependent.mpr hli
  have hcrosssq : (n ⨯₃ m) ⬝ᵥ (n ⨯₃ m) =
      1 - (twoFullC n m) ^ 2 := by
    rw [cross_dot_cross]
    simp [hn, hm, twoFullC, dotProduct_comm]
    ring
  have hnonneg : 0 ≤ (n ⨯₃ m) ⬝ᵥ (n ⨯₃ m) := by
    simp [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg ((n ⨯₃ m) 0), sq_nonneg ((n ⨯₃ m) 1),
      sq_nonneg ((n ⨯₃ m) 2)]
  have hne : (n ⨯₃ m) ⬝ᵥ (n ⨯₃ m) ≠ 0 := by
    intro h
    exact hcross (dotProduct_self_eq_zero.mp h)
  rw [← hcrosssq]
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

theorem two_full_s_pos (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1)
    (hnotparallel : ∀ c : ℝ, c • n ≠ m) :
    0 < twoFullS n m := by
  exact Real.sqrt_pos.2 (two_full_one_sub_c_sq_pos n m hn hm hnotparallel)

/-- The source's second orthonormal frame vector. -/
noncomputable def twoFullE2 (n m : Vector3) : Vector3 :=
  (1 / twoFullS n m) • (m - twoFullC n m • n)

/-- The source's third frame vector, fixed by the cross-product orientation. -/
noncomputable def twoFullE3 (n m : Vector3) : Vector3 := n ⨯₃ twoFullE2 n m

theorem two_full_e2_decompose (n m : Vector3) (hs : twoFullS n m ≠ 0) :
    m = twoFullC n m • n + twoFullS n m • twoFullE2 n m := by
  ext i
  simp [twoFullE2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  field_simp
  ring

theorem two_full_n_dot_e2 (n m : Vector3) (hn : n ⬝ᵥ n = 1) :
    n ⬝ᵥ twoFullE2 n m = 0 := by
  simp [twoFullE2, twoFullC, dotProduct_smul, dotProduct_sub, hn]

theorem two_full_e2_unit (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1)
    (hnotparallel : ∀ c : ℝ, c • n ≠ m) :
    twoFullE2 n m ⬝ᵥ twoFullE2 n m = 1 := by
  let c := twoFullC n m
  let s := twoFullS n m
  let d := m - c • n
  have hspos := two_full_s_pos n m hn hm hnotparallel
  have hs : s ≠ 0 := ne_of_gt hspos
  have hs2 : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (le_of_lt
    (two_full_one_sub_c_sq_pos n m hn hm hnotparallel))
  have hd : d ⬝ᵥ d = 1 - c ^ 2 := by
    simp [d, c, twoFullC, dotProduct_sub,
      dotProduct_smul, hn, hm, dotProduct_comm]
    ring
  rw [show twoFullE2 n m = (1 / s) • d by rfl]
  rw [smul_dotProduct, dotProduct_smul, hd]
  dsimp only [smul_eq_mul]
  field_simp
  nlinarith [hs2]

theorem two_full_n_dot_e3 (n m : Vector3) :
    n ⬝ᵥ twoFullE3 n m = 0 := by
  simp [twoFullE3]

theorem two_full_e2_dot_e3 (n m : Vector3) :
    twoFullE2 n m ⬝ᵥ twoFullE3 n m = 0 := by
  simp [twoFullE3]

theorem two_full_e3_unit (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1)
    (hnotparallel : ∀ c : ℝ, c • n ≠ m) :
    twoFullE3 n m ⬝ᵥ twoFullE3 n m = 1 := by
  rw [twoFullE3, cross_dot_cross]
  rw [hn, two_full_e2_unit n m hn hm hnotparallel,
    two_full_n_dot_e2 n m hn]
  simp [dotProduct_comm, two_full_n_dot_e2 n m hn]

/-- Row display of the three source frame vectors. -/
noncomputable def twoFullFrameRows (n m : Vector3) : Tensor3 :=
  ![n, twoFullE2 n m, twoFullE3 n m]

/-- The source matrix `E` with those vectors as columns. -/
noncomputable def twoFullFrameMatrix (n m : Vector3) : Tensor3 :=
  (twoFullFrameRows n m).transpose

theorem two_full_frame_transpose_mul_self (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1)
    (hnotparallel : ∀ c : ℝ, c • n ≠ m) :
    (twoFullFrameMatrix n m).transpose * twoFullFrameMatrix n m = 1 := by
  ext i j
  change (twoFullFrameRows n m) i ⬝ᵥ
    (twoFullFrameRows n m) j = (1 : Tensor3) i j
  fin_cases i <;> fin_cases j <;>
    simp [twoFullFrameRows, two_full_e2_unit n m hn hm hnotparallel,
      two_full_e3_unit n m hn hm hnotparallel,
      two_full_n_dot_e2 n m hn, two_full_n_dot_e3,
      two_full_e2_dot_e3, dotProduct_comm, hn]

theorem two_full_frame_first (n m : Vector3) :
    twoFullFrameMatrix n m *ᵥ printedE1 = n := by
  ext i
  fin_cases i <;> simp [twoFullFrameMatrix, twoFullFrameRows, printedE1,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> rfl

theorem two_full_frame_second (n m : Vector3) :
    twoFullFrameMatrix n m *ᵥ printedE2 = twoFullE2 n m := by
  ext i
  fin_cases i <;> simp [twoFullFrameMatrix, twoFullFrameRows, printedE2,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> rfl

theorem two_full_frame_second_normal (n m : Vector3)
    (hs : twoFullS n m ≠ 0) :
    twoFullFrameMatrix n m *ᵥ
      (twoFullC n m • printedE1 + twoFullS n m • printedE2) = m := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    two_full_frame_first, two_full_frame_second]
  exact (two_full_e2_decompose n m hs).symm

/-- The paper's explicit `E M Eᵀ` inverse, including its exact `p` and `z`. -/
noncomputable def twoFullPrintedInverse (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1)
    (hnotparallel : ∀ c : ℝ, c • n ≠ m)
    (v1 v2 : Vector3) : stfSubspace :=
  let E := twoFullFrameMatrix n m
  let c := twoFullC n m
  let s := twoFullS n m
  let p := E.transpose *ᵥ v1
  let q := E.transpose *ᵥ v2
  rotatePrintedTensor E (two_full_frame_transpose_mul_self n m hn hm hnotparallel)
    (printedCoordinateTensor p (printedCoordinateZ c s p q))

/-- Substitution of the source's explicit matrix recovers both vectors. -/
theorem two_full_printed_inverse_readout (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1)
    (hnotparallel : ∀ c : ℝ, c • n ≠ m)
    (v1 v2 : Vector3)
    (hcompat : twoFullCompatibility n m (v1, v2) = 0) :
    twoFullReadout n m (twoFullPrintedInverse n m hn hm hnotparallel v1 v2) =
      (v1, v2) := by
  let E := twoFullFrameMatrix n m
  let c := twoFullC n m
  let s := twoFullS n m
  have hE : E.transpose * E = 1 :=
    two_full_frame_transpose_mul_self n m hn hm hnotparallel
  have hs : s ≠ 0 := ne_of_gt (two_full_s_pos n m hn hm hnotparallel)
  have hcompframe : twoFullCompatibility (E *ᵥ printedE1)
      (E *ᵥ (c • printedE1 + s • printedE2)) (v1, v2) = 0 := by
    rw [two_full_frame_first, two_full_frame_second_normal n m hs]
    exact hcompat
  have h := printed_inverse_in_orthogonal_frame E hE c s hs v1 v2 hcompframe
  rw [two_full_frame_first, two_full_frame_second_normal n m hs] at h
  simpa [twoFullPrintedInverse, E, c, s] using h

end Continuance.OrbitalQuadrupole
