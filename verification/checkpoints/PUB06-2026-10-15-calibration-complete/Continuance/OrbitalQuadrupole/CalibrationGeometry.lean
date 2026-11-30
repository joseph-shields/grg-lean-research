import Continuance.OrbitalQuadrupole.IcosahedralMoments
import Continuance.OrbitalQuadrupole.TwoFullPhysicalInformation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# PUB06 Theorem 7.2: source plane-readout perturbation algebra

These identities use the actual normalized Cartesian plane reading
`D_n Q = P_n Q n`. The norm estimates still require Euclidean/Frobenius
geometry and are established separately.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix
open WithLp

/-- The manuscript's exact direction-change decomposition for the actual
Cartesian plane-turn readout. -/
theorem plane_readout_direction_difference
    (Q : Tensor3) (m n : Vector3) :
    planeReadout Q m - planeReadout Q n =
      planeProjection m (Q *ᵥ (m - n)) +
        (planeProjection m (Q *ᵥ n) - planeProjection n (Q *ᵥ n)) := by
  ext i
  simp [planeReadout, planeProjection, Matrix.mulVec_sub,
    dotProduct_sub, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
  ring

/-- Changing a multiplicative normalized gain splits exactly into the
direction error and the gain-weighted true-direction reading. -/
theorem plane_readout_gain_difference
    (Q : Tensor3) (m n : Vector3) (γ : ℝ) :
    (1 + γ) • planeReadout Q m - planeReadout Q n =
      (planeReadout Q m - planeReadout Q n) +
        γ • planeReadout Q m := by
  simp [add_smul, one_smul]
  abel

/-- The difference of the source's `P_n = I - nnᵀ` projections is an
explicit rank-two vector expression. -/
theorem plane_projection_direction_difference
    (m n v : Vector3) :
    planeProjection m v - planeProjection n v =
      (n ⬝ᵥ v) • n - (m ⬝ᵥ v) • m := by
  simp [planeProjection]

/-- The actual Cartesian plane record equipped with its Euclidean norm. -/
noncomputable def cartesianPlaneReadout
    (Q : Tensor3) (n : Vector3) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 (planeReadout Q n)

/-- Exact gain splitting in the Euclidean norm used by the manuscript. -/
theorem cartesian_plane_readout_gain_difference
    (Q : Tensor3) (m n : Vector3) (γ : ℝ) :
    (1 + γ) • cartesianPlaneReadout Q m - cartesianPlaneReadout Q n =
      (cartesianPlaneReadout Q m - cartesianPlaneReadout Q n) +
        γ • cartesianPlaneReadout Q m := by
  ext i
  simpa [cartesianPlaneReadout] using
    congrFun (plane_readout_gain_difference Q m n γ) i

/-- The gain contribution is bounded by the actual true-direction readout,
before applying the source's single-block `1/sqrt 2` sensitivity. -/
theorem cartesian_plane_readout_gain_bound
    (Q : Tensor3) (m n : Vector3) (γ : ℝ) :
    ‖(1 + γ) • cartesianPlaneReadout Q m - cartesianPlaneReadout Q n‖ ≤
      ‖cartesianPlaneReadout Q m - cartesianPlaneReadout Q n‖ +
        |γ| * ‖cartesianPlaneReadout Q m‖ := by
  rw [cartesian_plane_readout_gain_difference]
  simpa [norm_smul] using
    norm_add_le (cartesianPlaneReadout Q m - cartesianPlaneReadout Q n)
      (γ • cartesianPlaneReadout Q m)

/-- The actual stacked Cartesian readings, with one multiplicative gain per
plane. `γ=0` gives the nominal stacked design. -/
noncomputable def stackedCartesianPlaneReadout
    {N : ℕ} (Q : Tensor3) (ell : Fin N → Vector3) (γ : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin N × Fin 3) :=
  toLp 2 (fun p => (1 + γ p.1) * planeReadout Q (ell p.1) p.2)

/-- The squared norm of the actual stacked error is exactly the sum of its
Cartesian block energies. This fixes the norm used in the source theorem. -/
theorem stacked_cartesian_plane_error_norm_sq
    {N : ℕ} (Q : Tensor3) (m n : Fin N → Vector3) (γ : Fin N → ℝ) :
    ‖stackedCartesianPlaneReadout Q m γ -
      stackedCartesianPlaneReadout Q n (fun _ => 0)‖^2 =
      ∑ i : Fin N,
        ‖(1 + γ i) • cartesianPlaneReadout Q (m i) -
          cartesianPlaneReadout Q (n i)‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [stackedCartesianPlaneReadout, cartesianPlaneReadout,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

/-- Per-plane Cartesian error bounds combine by root-sum-square for the
actual stacked readout. This is the source's stacking step. -/
theorem stacked_cartesian_plane_error_bound
    {N : ℕ} (Q : Tensor3) (m n : Fin N → Vector3) (γ : Fin N → ℝ)
    (b : Fin N → ℝ) (r : ℝ)
    (hr : 0 ≤ r) (hb : ∀ i, 0 ≤ b i)
    (hblock : ∀ i,
      ‖(1 + γ i) • cartesianPlaneReadout Q (m i) -
        cartesianPlaneReadout Q (n i)‖ ≤ b i * r) :
    ‖stackedCartesianPlaneReadout Q m γ -
      stackedCartesianPlaneReadout Q n (fun _ => 0)‖ ≤
        Real.sqrt (∑ i : Fin N, (b i)^2) * r := by
  let S := ∑ i : Fin N, (b i)^2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg (b i)
  have hsumsq :
      (∑ i : Fin N,
        ‖(1 + γ i) • cartesianPlaneReadout Q (m i) -
          cartesianPlaneReadout Q (n i)‖^2) ≤ S * r^2 := by
    calc
      _ ≤ ∑ i : Fin N, (b i)^2 * r^2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi := hblock i
        have hbr : 0 ≤ b i * r := mul_nonneg (hb i) hr
        nlinarith [norm_nonneg
          ((1 + γ i) • cartesianPlaneReadout Q (m i) -
            cartesianPlaneReadout Q (n i))]
      _ = S * r^2 := by rw [Finset.sum_mul]
  rw [← stacked_cartesian_plane_error_norm_sq] at hsumsq
  have hrhs : (Real.sqrt S * r)^2 = S * r^2 := by
    rw [mul_pow, Real.sq_sqrt hS]
  nlinarith [norm_nonneg (stackedCartesianPlaneReadout Q m γ -
    stackedCartesianPlaneReadout Q n (fun _ => 0)),
    mul_nonneg (Real.sqrt_nonneg S) hr]

/-- For a symmetric physical tensor, the trace norm in the existing source
proofs is exactly the sum of squared Cartesian matrix entries. -/
theorem symmetric_tensor_trace_square_eq_entry_energy
    (Q : Tensor3) (hQ : Q.IsSymm) :
    (Q * Q).trace = ∑ i : Fin 3, ∑ j : Fin 3, (Q i j)^2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hQ.apply i j]
  ring

/-- Cauchy–Schwarz for the manuscript's trace pairing of symmetric
three-by-three tensors, stated directly in its physical coordinates. -/
theorem symmetric_tensor_trace_cauchy
    (Q R : Tensor3) (hQ : Q.IsSymm) (hR : R.IsSymm) :
    ((Q * R).trace)^2 ≤ (Q * Q).trace * (R * R).trace := by
  have hQR : (Q * R).trace =
      ∑ i : Fin 3, ∑ j : Fin 3, Q i j * R i j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hR.apply i j]
  rw [hQR, symmetric_tensor_trace_square_eq_entry_energy Q hQ,
    symmetric_tensor_trace_square_eq_entry_energy R hR]
  have h := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun p => Q p.1 p.2) (fun p => R p.1 p.2)
  simpa only [Fintype.sum_prod_type] using h

/-- The exact Frobenius energy of the source's symmetric outer product,
before specializing to a unit normal and tangent reading. -/
theorem plane_sym_outer_trace_square
    (y n : Vector3) :
    (planeSymOuter y n * planeSymOuter y n).trace =
      (1/2:ℝ) * ((n ⬝ᵥ n) * (y ⬝ᵥ y) + (n ⬝ᵥ y)^2) := by
  simp [planeSymOuter, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.vecMulVec, Fin.sum_univ_three, dotProduct]
  ring

theorem plane_sym_outer_tangent_unit_energy
    (y n : Vector3) (hn : n ⬝ᵥ n = 1) (hy : n ⬝ᵥ y = 0) :
    (planeSymOuter y n * planeSymOuter y n).trace =
      (1/2:ℝ) * (y ⬝ᵥ y) := by
  rw [plane_sym_outer_trace_square, hn, hy]
  ring

/-- For **every** unit normal, the actual source plane reading has squared
Euclidean sensitivity at most half the STF tensor's Frobenius energy. -/
theorem plane_readout_energy_le_half_frobenius
    (Q : stfSubspace) (n : Vector3) (hn : n ⬝ᵥ n = 1) :
    (planeReadout Q.val n) ⬝ᵥ (planeReadout Q.val n) ≤
      (1/2:ℝ) * (Q.val * Q.val).trace := by
  let y := planeReadout Q.val n
  let B := planeSymOuter y n
  have hy : n ⬝ᵥ y = 0 := plane_projection_tangent n (Q.val *ᵥ n) hn
  have hBsym : B.IsSymm := (plane_sym_outer_is_stf y n hy).1
  have hpair : (Q.val * B).trace = y ⬝ᵥ y :=
    plane_sym_outer_adjoint_tangent Q y n hy
  have hBenergy : (B * B).trace = (1/2:ℝ) * (y ⬝ᵥ y) :=
    plane_sym_outer_tangent_unit_energy y n hn hy
  have hcs := symmetric_tensor_trace_cauchy Q.val B Q.property.1 hBsym
  rw [hpair, hBenergy] at hcs
  have hynonneg : 0 ≤ y ⬝ᵥ y := by
    simp [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
  by_cases hz : y ⬝ᵥ y = 0
  · rw [hz]
    have hQnonneg : 0 ≤ (Q.val * Q.val).trace := by
      rw [symmetric_tensor_trace_square_eq_entry_energy Q.val Q.property.1]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    positivity
  · have hypos : 0 < y ⬝ᵥ y := lt_of_le_of_ne hynonneg (Ne.symm hz)
    have hmul : (y ⬝ᵥ y) * (y ⬝ᵥ y) ≤
        ((1/2:ℝ) * (Q.val * Q.val).trace) * (y ⬝ᵥ y) := by
      nlinarith [hcs]
    exact (mul_le_mul_iff_of_pos_right hypos).mp hmul

/-- The Cartesian Euclidean norm is the dot-product energy used by the
existing physical STF proofs. -/
theorem cartesian_plane_readout_norm_sq
    (Q : Tensor3) (n : Vector3) :
    ‖cartesianPlaneReadout Q n‖^2 =
      planeReadout Q n ⬝ᵥ planeReadout Q n := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [cartesianPlaneReadout, dotProduct]
  ring_nf

/-- The source's universal `1/sqrt 2` single-block operator **upper** bound,
with the Frobenius norm written as the square root of its trace energy. -/
theorem cartesian_plane_readout_le_inv_sqrt_two_frobenius
    (Q : stfSubspace) (n : Vector3) (hn : n ⬝ᵥ n = 1) :
    ‖cartesianPlaneReadout Q.val n‖ ≤
      Real.sqrt ((Q.val * Q.val).trace) / Real.sqrt 2 := by
  have htrace : 0 ≤ (Q.val * Q.val).trace := by
    rw [symmetric_tensor_trace_square_eq_entry_energy Q.val Q.property.1]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hread := plane_readout_energy_le_half_frobenius Q n hn
  rw [← cartesian_plane_readout_norm_sq] at hread
  have h2 : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have htargetsq :
      (Real.sqrt ((Q.val * Q.val).trace) / Real.sqrt 2)^2 =
        (1/2:ℝ) * (Q.val * Q.val).trace := by
    rw [div_pow, Real.sq_sqrt htrace, h2]
    ring
  have htargetnonneg :
      0 ≤ Real.sqrt ((Q.val * Q.val).trace) / Real.sqrt 2 :=
    div_nonneg (Real.sqrt_nonneg _) h2pos.le
  nlinarith [norm_nonneg (cartesianPlaneReadout Q.val n)]

/-- Matrix action is bounded by Frobenius energy in the manuscript's raw
Cartesian coordinates. This supplies the `‖Q‖₂ ≤ ‖Q‖F` step. -/
theorem tensor_mulvec_energy_le_entry_energy
    (Q : Tensor3) (v : Vector3) :
    (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) ≤
      (∑ i : Fin 3, ∑ j : Fin 3, (Q i j)^2) * (v ⬝ᵥ v) := by
  have hrow (i : Fin 3) :
      ((Q *ᵥ v) i)^2 ≤
        (∑ j : Fin 3, (Q i j)^2) * (∑ j : Fin 3, (v j)^2) := by
    simpa [Matrix.mulVec, dotProduct] using
      (Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (Fin 3)) (Q i) v)
  simp only [dotProduct]
  calc
    (∑ i : Fin 3, (Q *ᵥ v) i * (Q *ᵥ v) i) =
        ∑ i : Fin 3, ((Q *ᵥ v) i)^2 := by simp [pow_two]
    _ ≤ ∑ i : Fin 3,
        (∑ j : Fin 3, (Q i j)^2) * (∑ j : Fin 3, (v j)^2) := by
          exact Finset.sum_le_sum fun i _ => hrow i
    _ = (∑ i : Fin 3, ∑ j : Fin 3, (Q i j)^2) *
        (∑ j : Fin 3, v j * v j) := by
          simp [pow_two, Finset.sum_mul]

theorem symmetric_tensor_mulvec_energy_le_frobenius
    (Q : Tensor3) (hQ : Q.IsSymm) (v : Vector3) :
    (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) ≤
      (Q * Q).trace * (v ⬝ᵥ v) := by
  rw [symmetric_tensor_trace_square_eq_entry_energy Q hQ]
  exact tensor_mulvec_energy_le_entry_energy Q v

/-- The three-dimensional Gram determinant is the squared scalar triple
product. This is the exact positive remainder behind the sharp projector
perturbation bound. -/
theorem three_vector_gram_remainder
    (m n v : Vector3) :
    ((m ⬝ᵥ m) * (n ⬝ᵥ n) - (m ⬝ᵥ n)^2) * (v ⬝ᵥ v) -
      ((n ⬝ᵥ n) * (m ⬝ᵥ v)^2 +
        (m ⬝ᵥ m) * (n ⬝ᵥ v)^2 -
        2 * (m ⬝ᵥ n) * (m ⬝ᵥ v) * (n ⬝ᵥ v)) =
      (v ⬝ᵥ (m ⨯₃ n))^2 := by
  simp [dotProduct, cross_apply, Fin.sum_univ_three]
  ring

/-- Exact energy of the difference between two plane projections on a
Cartesian vector. -/
theorem plane_projection_difference_energy
    (m n v : Vector3) (hm : m ⬝ᵥ m = 1) (hn : n ⬝ᵥ n = 1) :
    (planeProjection m v - planeProjection n v) ⬝ᵥ
      (planeProjection m v - planeProjection n v) =
      (m ⬝ᵥ v)^2 + (n ⬝ᵥ v)^2 -
        2 * (m ⬝ᵥ n) * (m ⬝ᵥ v) * (n ⬝ᵥ v) := by
  rw [plane_projection_direction_difference]
  simp [dotProduct_sub, dotProduct_smul, dotProduct_comm, hm, hn]
  ring

/-- The manuscript's sharp projector-difference bound, squared, for every
pair of unit normals and every Cartesian vector. -/
theorem plane_projection_difference_energy_le_direction_energy
    (m n v : Vector3) (hm : m ⬝ᵥ m = 1) (hn : n ⬝ᵥ n = 1) :
    (planeProjection m v - planeProjection n v) ⬝ᵥ
      (planeProjection m v - planeProjection n v) ≤
      ((m - n) ⬝ᵥ (m - n)) * (v ⬝ᵥ v) := by
  have hdelta : (m - n) ⬝ᵥ (m - n) =
      2 * (1 - m ⬝ᵥ n) := by
    simp [dotProduct_sub, dotProduct_comm, hm, hn]
    ring
  have hgram := three_vector_gram_remainder m n v
  rw [hm, hn] at hgram
  have hproj := plane_projection_difference_energy m n v hm hn
  have hvnonneg : 0 ≤ v ⬝ᵥ v := by
    simp [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have hnonneg : 0 ≤ (1 - m ⬝ᵥ n)^2 * (v ⬝ᵥ v) :=
    mul_nonneg (sq_nonneg _) hvnonneg
  rw [hproj, hdelta]
  nlinarith [sq_nonneg (v ⬝ᵥ (m ⨯₃ n))]

theorem cartesian_vector_norm_sq (v : Vector3) :
    ‖(toLp 2 v : EuclideanSpace ℝ (Fin 3))‖^2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct]
  ring_nf

/-- The source's `‖P_m-P_n‖₂ ≤ ‖m-n‖` in pointwise form, with all norms
the actual Cartesian Euclidean norms. -/
theorem plane_projection_direction_lipschitz
    (m n v : Vector3) (hm : m ⬝ᵥ m = 1) (hn : n ⬝ᵥ n = 1) :
    ‖(toLp 2 (planeProjection m v - planeProjection n v) :
      EuclideanSpace ℝ (Fin 3))‖ ≤
      ‖(toLp 2 (m - n) : EuclideanSpace ℝ (Fin 3))‖ *
        ‖(toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ := by
  have h := plane_projection_difference_energy_le_direction_energy m n v hm hn
  rw [← cartesian_vector_norm_sq, ← cartesian_vector_norm_sq,
    ← cartesian_vector_norm_sq] at h
  have hnonneg : 0 ≤
      ‖(toLp 2 (m - n) : EuclideanSpace ℝ (Fin 3))‖ *
        ‖(toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg (toLp 2
    (planeProjection m v - planeProjection n v) : EuclideanSpace ℝ (Fin 3))]

theorem plane_projection_energy_eq
    (n v : Vector3) (hn : n ⬝ᵥ n = 1) :
    planeProjection n v ⬝ᵥ planeProjection n v =
      (v ⬝ᵥ v) - (n ⬝ᵥ v)^2 := by
  simp [planeProjection, dotProduct_sub,
    dotProduct_smul, dotProduct_comm, hn]
  ring

/-- Unit-normal plane projection cannot enlarge Cartesian Euclidean norm. -/
theorem cartesian_plane_projection_norm_le
    (n v : Vector3) (hn : n ⬝ᵥ n = 1) :
    ‖(toLp 2 (planeProjection n v) : EuclideanSpace ℝ (Fin 3))‖ ≤
      ‖(toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ := by
  have h := plane_projection_energy_eq n v hn
  rw [← cartesian_vector_norm_sq, ← cartesian_vector_norm_sq] at h
  nlinarith [sq_nonneg (n ⬝ᵥ v),
    norm_nonneg (toLp 2 (planeProjection n v) : EuclideanSpace ℝ (Fin 3)),
    norm_nonneg (toLp 2 v : EuclideanSpace ℝ (Fin 3))]

/-- The manuscript's `‖Q‖₂ ≤ ‖Q‖F` step, for a symmetric source tensor. -/
theorem cartesian_tensor_action_norm_le_frobenius
    (Q : Tensor3) (hQ : Q.IsSymm) (v : Vector3) :
    ‖(toLp 2 (Q *ᵥ v) : EuclideanSpace ℝ (Fin 3))‖ ≤
      Real.sqrt ((Q * Q).trace) *
        ‖(toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ := by
  have htrace : 0 ≤ (Q * Q).trace := by
    rw [symmetric_tensor_trace_square_eq_entry_energy Q hQ]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h := symmetric_tensor_mulvec_energy_le_frobenius Q hQ v
  rw [← cartesian_vector_norm_sq, ← cartesian_vector_norm_sq] at h
  have hr : (Real.sqrt ((Q * Q).trace))^2 = (Q * Q).trace :=
    Real.sq_sqrt htrace
  have hnonneg : 0 ≤ Real.sqrt ((Q * Q).trace) *
      ‖(toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg (toLp 2 (Q *ᵥ v) : EuclideanSpace ℝ (Fin 3))]

/-- The printed `2 δ` direction-change coefficient for the **actual**
normalized Cartesian plane readout and every pair of unit normals. -/
theorem cartesian_plane_readout_direction_bound
    (Q : stfSubspace) (m n : Vector3)
    (hm : m ⬝ᵥ m = 1) (hn : n ⬝ᵥ n = 1) :
    ‖cartesianPlaneReadout Q.val m - cartesianPlaneReadout Q.val n‖ ≤
      2 * ‖(toLp 2 (m - n) : EuclideanSpace ℝ (Fin 3))‖ *
        Real.sqrt ((Q.val * Q.val).trace) := by
  let δ := ‖(toLp 2 (m - n) : EuclideanSpace ℝ (Fin 3))‖
  let F := Real.sqrt ((Q.val * Q.val).trace)
  let a : EuclideanSpace ℝ (Fin 3) :=
    toLp 2 (planeProjection m (Q.val *ᵥ (m - n)))
  let b : EuclideanSpace ℝ (Fin 3) :=
    toLp 2 (planeProjection m (Q.val *ᵥ n) -
      planeProjection n (Q.val *ᵥ n))
  have hsplit : cartesianPlaneReadout Q.val m -
      cartesianPlaneReadout Q.val n = a + b := by
    ext i
    simpa [a, b, cartesianPlaneReadout] using
      congrFun (plane_readout_direction_difference Q.val m n) i
  have hn_norm : ‖(toLp 2 n : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    have h := cartesian_vector_norm_sq n
    rw [hn] at h
    nlinarith [norm_nonneg (toLp 2 n : EuclideanSpace ℝ (Fin 3))]
  have ha : ‖a‖ ≤ F * δ := by
    calc
      ‖a‖ ≤ ‖(toLp 2 (Q.val *ᵥ (m - n)) :
          EuclideanSpace ℝ (Fin 3))‖ :=
        cartesian_plane_projection_norm_le m _ hm
      _ ≤ F * δ := cartesian_tensor_action_norm_le_frobenius
        Q.val Q.property.1 (m - n)
  have hb : ‖b‖ ≤ δ * F := by
    calc
      ‖b‖ ≤ δ * ‖(toLp 2 (Q.val *ᵥ n) :
          EuclideanSpace ℝ (Fin 3))‖ :=
        plane_projection_direction_lipschitz m n _ hm hn
      _ ≤ δ * (F * ‖(toLp 2 n : EuclideanSpace ℝ (Fin 3))‖) := by
        exact mul_le_mul_of_nonneg_left
          (cartesian_tensor_action_norm_le_frobenius Q.val Q.property.1 n)
          (norm_nonneg _)
      _ = δ * F := by rw [hn_norm, mul_one]
  rw [hsplit]
  have htri := norm_add_le a b
  dsimp [δ, F] at ha hb ⊢
  nlinarith

/-- The paper's exact one-plane calibration coefficient
`2 δ + |γ|/sqrt 2`, bound to its actual normalized Cartesian readout. -/
theorem cartesian_plane_readout_direction_gain_bound
    (Q : stfSubspace) (m n : Vector3) (γ : ℝ)
    (hm : m ⬝ᵥ m = 1) (hn : n ⬝ᵥ n = 1) :
    ‖(1 + γ) • cartesianPlaneReadout Q.val m -
      cartesianPlaneReadout Q.val n‖ ≤
      (2 * ‖(toLp 2 (m - n) : EuclideanSpace ℝ (Fin 3))‖ +
        |γ| / Real.sqrt 2) *
        Real.sqrt ((Q.val * Q.val).trace) := by
  have hgain := cartesian_plane_readout_gain_bound Q.val m n γ
  have hdir := cartesian_plane_readout_direction_bound Q m n hm hn
  have hone := cartesian_plane_readout_le_inv_sqrt_two_frobenius Q m hm
  have hmult := mul_le_mul_of_nonneg_left hone (abs_nonneg γ)
  calc
    _ ≤ ‖cartesianPlaneReadout Q.val m - cartesianPlaneReadout Q.val n‖ +
        |γ| * ‖cartesianPlaneReadout Q.val m‖ := hgain
    _ ≤ 2 * ‖(toLp 2 (m - n) : EuclideanSpace ℝ (Fin 3))‖ *
          Real.sqrt ((Q.val * Q.val).trace) +
        |γ| * (Real.sqrt ((Q.val * Q.val).trace) / Real.sqrt 2) :=
      add_le_add hdir hmult
    _ = _ := by ring

/-- The manuscript's displayed root-sum-square direction/gain bound for
the actual stacked Cartesian plane readings, pointwise in the STF tensor. -/
theorem stacked_cartesian_plane_direction_gain_bound
    {N : ℕ} (Q : stfSubspace)
    (m n : Fin N → Vector3) (γ : Fin N → ℝ)
    (hm : ∀ i, m i ⬝ᵥ m i = 1)
    (hn : ∀ i, n i ⬝ᵥ n i = 1) :
    ‖stackedCartesianPlaneReadout Q.val m γ -
      stackedCartesianPlaneReadout Q.val n (fun _ => 0)‖ ≤
      Real.sqrt (∑ i : Fin N,
        (2 * ‖(toLp 2 (m i - n i) : EuclideanSpace ℝ (Fin 3))‖ +
          |γ i| / Real.sqrt 2)^2) *
        Real.sqrt ((Q.val * Q.val).trace) := by
  apply stacked_cartesian_plane_error_bound Q.val m n γ
    (fun i => 2 * ‖(toLp 2 (m i - n i) : EuclideanSpace ℝ (Fin 3))‖ +
      |γ i| / Real.sqrt 2)
    (Real.sqrt ((Q.val * Q.val).trace))
  · exact Real.sqrt_nonneg _
  · intro i
    positivity
  · intro i
    exact cartesian_plane_readout_direction_gain_bound Q (m i) (n i)
      (γ i) (hm i) (hn i)

/-- The stacked Cartesian design is an actual linear map on the physical STF
tensor space, with a fixed direction and gain for each plane. -/
noncomputable def stackedCartesianPlaneDesign
    {N : ℕ} (ell : Fin N → Vector3) (γ : Fin N → ℝ) :
    stfSubspace →ₗ[ℝ] EuclideanSpace ℝ (Fin N × Fin 3) where
  toFun Q := stackedCartesianPlaneReadout Q.val ell γ
  map_add' := by
    intro Q R
    ext p
    simp [stackedCartesianPlaneReadout, plane_readout_add, mul_add]
  map_smul' := by
    intro c Q
    ext p
    simp [stackedCartesianPlaneReadout, plane_readout_smul,
      mul_left_comm]

/-- The paper's Frobenius-orthonormal five-coordinate tensor map, equipped
with the Euclidean parameter norm used by `s_min(D)`. -/
noncomputable def calibrationCoordinateTensor :
    EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] stfSubspace :=
  (twoFullPhysicalCoordinateLinearMap (1 : Tensor3) (by simp)).comp
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).toLinearMap

theorem calibration_coordinate_frobenius_norm_sq
    (x : EuclideanSpace ℝ (Fin 5)) :
    ((calibrationCoordinateTensor x).val *
      (calibrationCoordinateTensor x).val).trace = ‖x‖^2 := by
  change twoFullFrobeniusPair
      (twoFullPhysicalCoordinateLinearEquiv (1 : Tensor3) (by simp) x.ofLp)
      (twoFullPhysicalCoordinateLinearEquiv (1 : Tensor3) (by simp) x.ofLp) = _
  rw [two_full_physical_coordinate_frobenius_norm]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct]
  ring_nf

/-- The source's stacked design in Frobenius-orthonormal five coordinates. -/
noncomputable def calibrationCartesianDesign
    {N : ℕ} (ell : Fin N → Vector3) (γ : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin 5) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin N × Fin 3) :=
  (stackedCartesianPlaneDesign ell γ).comp calibrationCoordinateTensor

/-- The displayed `‖D̃-D‖₂ ≤ ε_D` bound for the **actual stacked
Cartesian design**, with Euclidean data norm and Frobenius-orthonormal
five-coordinate tensor norm. -/
theorem calibration_cartesian_design_operator_bound
    {N : ℕ} (m n : Fin N → Vector3) (γ : Fin N → ℝ)
    (hm : ∀ i, m i ⬝ᵥ m i = 1)
    (hn : ∀ i, n i ⬝ᵥ n i = 1) :
    ‖(calibrationCartesianDesign m γ -
      calibrationCartesianDesign n (fun _ => 0)).toContinuousLinearMap‖ ≤
      Real.sqrt (∑ i : Fin N,
        (2 * ‖(toLp 2 (m i - n i) : EuclideanSpace ℝ (Fin 3))‖ +
          |γ i| / Real.sqrt 2)^2) := by
  let E : EuclideanSpace ℝ (Fin 5) →L[ℝ]
      EuclideanSpace ℝ (Fin N × Fin 3) :=
    (calibrationCartesianDesign m γ -
      calibrationCartesianDesign n (fun _ => 0)).toContinuousLinearMap
  change ‖E‖ ≤ _
  apply E.opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  have hE : E x =
      stackedCartesianPlaneReadout (calibrationCoordinateTensor x).val m γ -
        stackedCartesianPlaneReadout (calibrationCoordinateTensor x).val n
          (fun _ => 0) := rfl
  rw [hE]
  have h := stacked_cartesian_plane_direction_gain_bound
    (calibrationCoordinateTensor x) m n γ hm hn
  rw [calibration_coordinate_frobenius_norm_sq,
    Real.sqrt_sq (norm_nonneg x)] at h
  exact h

/-- A fixed orthogonal projection of data cannot enlarge an operator norm.
This covers the manuscript's final tangent-coordinate contraction step once
the nominal tangent space and its orthonormal frame are fixed. -/
theorem fixed_orthogonal_projection_operator_norm_le
    {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    (K : Submodule ℝ Y) (T : X →L[ℝ] Y) :
    ‖K.orthogonalProjectionOnto.comp T‖ ≤ ‖T‖ := by
  let R : X →L[ℝ] K := K.orthogonalProjectionOnto.comp T
  change ‖R‖ ≤ ‖T‖
  apply R.opNorm_le_bound (norm_nonneg T)
  intro x
  change ‖K.orthogonalProjectionOnto (T x)‖ ≤ ‖T‖ * ‖x‖
  exact (K.norm_orthogonalProjectionOnto_apply_le (T x)).trans (T.le_opNorm x)

end Continuance.OrbitalQuadrupole
