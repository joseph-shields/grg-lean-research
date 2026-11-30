import Continuance.SpinReadout.AngleResolved

/-!
# PUB05 Lemma 4.1: arbitrary-axis coordinate bridge

Rodrigues' active rotation formula supplies the manuscript's general
unit-axis rotation. The proof checks its oriented correlation record
by exact algebra in the three coordinates.
-/

namespace Continuance.SpinReadout

/-- The three scalar coordinates of a rotation axis. -/
def axis3 (a b c : ℝ) : Bloch3 := ![a, b, c]

theorem axis3_coordinates (n : Bloch3) :
    axis3 (n 0) (n 1) (n 2) = n := by
  funext i
  fin_cases i <;> rfl

/-- Rodrigues' active rotation matrix about `(a,b,c)` through `θ`.
The axis is assumed unit in the results that use it as a rotation. -/
noncomputable def rotationAxis (θ a b c : ℝ) : Correlation3 :=
  let co := Real.cos θ
  let si := Real.sin θ
  let d := 1 - co
  ![![co + d*a*a, d*a*b - si*c, d*a*c + si*b],
    ![d*b*a + si*c, co + d*b*b, d*b*c - si*a],
    ![d*c*a - si*b, d*c*b + si*a, co + d*c*c]]

/-- The same Rodrigues rotation with its axis supplied as a vector. -/
noncomputable def rotationAbout (θ : ℝ) (n : Bloch3) : Correlation3 :=
  rotationAxis θ (n 0) (n 1) (n 2)

theorem rotation_axis_z_eq_rotation_z (θ : ℝ) :
    rotationAxis θ 0 0 1 = rotationZ θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationAxis, rotationZ]

/-- A real three-vector's scalar product with another. -/
def dot3 (p q : Bloch3) : ℝ := ∑ i : Fin 3, p i * q i

/-- The coordinate cross product, in the source's active orientation. -/
def cross3 (p q : Bloch3) : Bloch3 :=
  ![p 1*q 2 - p 2*q 1,
    p 2*q 0 - p 0*q 2,
    p 0*q 1 - p 1*q 0]

/-- The symmetric matrix's trace in source coordinates. -/
def symmetricTrace (x z w : ℝ) : ℝ := x + z + w

/-- The source's matrix `I₃ - nnᵀ`, kept as a concrete matrix so its
action on a vector can be checked without a frame convention. -/
noncomputable def axisProjection (n : Bloch3) : Correlation3 :=
  fun i j => (if i = j then 1 else 0) - n i * n j

theorem axis_projection_mulVec (n q : Bloch3) :
    (axisProjection n).mulVec q =
      fun i => q i - dot3 n q * n i := by
  funext i
  fin_cases i <;>
    simp [axisProjection, Matrix.mulVec, dotProduct, dot3,
      Fin.sum_univ_three] <;>
    ring

theorem symmetric_trace_eq_matrix_trace (x y z u v w : ℝ) :
    (symmetricCorrelation x y z u v w).trace =
      symmetricTrace x z w := by
  rw [Matrix.trace_fin_three]
  simp [symmetricCorrelation, symmetricTrace]

/-- Every symmetric real three-by-three matrix has exactly the six
coordinates used in the source proof. -/
theorem symmetric_correlation_coordinates
    (S : Correlation3) (hS : S.transpose = S) :
    S = symmetricCorrelation
      (S 0 0) (S 0 1) (S 1 1) (S 0 2) (S 1 2) (S 2 2) := by
  have h10 : S 1 0 = S 0 1 := by
    have h := congrArg (fun M : Correlation3 => M 0 1) hS
    simpa using h
  have h20 : S 2 0 = S 0 2 := by
    have h := congrArg (fun M : Correlation3 => M 0 2) hS
    simpa using h
  have h21 : S 2 1 = S 1 2 := by
    have h := congrArg (fun M : Correlation3 => M 1 2) hS
    simpa using h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symmetricCorrelation, h10, h20, h21]

/-- The cross-product form of the manuscript's component calculation.
This identity itself holds for any axis coordinates; unit length is
needed only when interpreting the matrix as a physical rotation. -/
theorem rotation_axis_oriented_formula
    (θ a b c x y z u v w : ℝ) :
    orientedCorrelation
      (rotationAxis θ a b c * symmetricCorrelation x y z u v w) =
      fun i => Real.sin θ / 2 *
          (symmetricTrace x z w * axis3 a b c i -
            (symmetricCorrelation x y z u v w).mulVec (axis3 a b c) i) -
        (1 - Real.cos θ) / 2 *
          cross3 (axis3 a b c)
            ((symmetricCorrelation x y z u v w).mulVec (axis3 a b c)) i := by
  funext i
  fin_cases i <;>
    simp only [orientedCorrelation, Matrix.mul_apply, Matrix.mulVec_apply_eq_sum,
      Fin.sum_univ_three] <;>
    simp [rotationAxis, symmetricCorrelation, symmetricTrace, axis3, cross3,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- Exact polynomial identity behind the arbitrary-axis norm formula.
The two factors on the right vanish for a unit axis and for sine and
cosine of a common angle, respectively. -/
theorem angle_norm_algebra
    (n q : Bloch3) (t si d : ℝ) :
    4 * (squaredLength3
      (fun i => si / 2 * (t * n i - q i) - d / 2 * cross3 n q i) -
        d / 2 * squaredLength3 (fun i => q i - dot3 n q * n i) -
        si ^ 2 / 4 * (t - dot3 n q) ^ 2) =
      (squaredLength3 n - 1) *
        (si ^ 2 * t ^ 2 + d ^ 2 * squaredLength3 q -
          2 * d * (dot3 n q) ^ 2) +
      (si ^ 2 + d ^ 2 - 2 * d) *
        (squaredLength3 q - (dot3 n q) ^ 2) := by
  simp [squaredLength3, dot3, cross3, Fin.sum_univ_three]
  ring

/-- The source's norm formula for a unit axis, expressed in terms of
an arbitrary response vector `q` and the plane-trace scalar `t`. -/
theorem angle_norm_of_unit
    (n q : Bloch3) (t si d : ℝ)
    (hunit : squaredLength3 n = 1)
    (hangle : si ^ 2 + d ^ 2 = 2 * d) :
    squaredLength3
      (fun i => si / 2 * (t * n i - q i) - d / 2 * cross3 n q i) =
        d / 2 * squaredLength3 (fun i => q i - dot3 n q * n i) +
        si ^ 2 / 4 * (t - dot3 n q) ^ 2 := by
  have h := angle_norm_algebra n q t si d
  rw [hunit, hangle] at h
  norm_num at h
  linarith

/-- The manuscript's angle-resolved squared norm for a unit axis,
with the perpendicular projection written componentwise. -/
theorem rotation_axis_angle_identity
    (θ a b c x y z u v w : ℝ)
    (hunit : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    squaredLength3
      (orientedCorrelation
        (rotationAxis θ a b c * symmetricCorrelation x y z u v w)) =
      (1 - Real.cos θ) / 2 *
        squaredLength3 (fun i =>
          (symmetricCorrelation x y z u v w).mulVec (axis3 a b c) i -
            dot3 (axis3 a b c)
              ((symmetricCorrelation x y z u v w).mulVec (axis3 a b c)) *
                axis3 a b c i) +
      (Real.sin θ) ^ 2 / 4 *
        (symmetricTrace x z w -
          dot3 (axis3 a b c)
            ((symmetricCorrelation x y z u v w).mulVec (axis3 a b c))) ^ 2 := by
  rw [rotation_axis_oriented_formula]
  apply angle_norm_of_unit
  · simpa [squaredLength3, axis3, Fin.sum_univ_three] using hunit
  · nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The same identity with the source's matrix projection and matrix
trace, rather than their expanded coordinate expressions. -/
theorem rotation_axis_source_norm_identity
    (θ a b c x y z u v w : ℝ)
    (hunit : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    squaredLength3
      (orientedCorrelation
        (rotationAxis θ a b c * symmetricCorrelation x y z u v w)) =
      (1 - Real.cos θ) / 2 *
        squaredLength3
          ((axisProjection (axis3 a b c)).mulVec
            ((symmetricCorrelation x y z u v w).mulVec (axis3 a b c))) +
      (Real.sin θ) ^ 2 / 4 *
        ((symmetricCorrelation x y z u v w).trace -
          dot3 (axis3 a b c)
            ((symmetricCorrelation x y z u v w).mulVec (axis3 a b c))) ^ 2 := by
  simpa only [axis_projection_mulVec, symmetric_trace_eq_matrix_trace] using
    rotation_axis_angle_identity θ a b c x y z u v w hunit

/-- The Rodrigues matrix fixes its stated unit axis. -/
theorem rotation_axis_fixes_axis
    (θ a b c : ℝ) (hunit : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    (rotationAxis θ a b c).mulVec (axis3 a b c) = axis3 a b c := by
  funext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, rotationAxis, axis3,
      Fin.sum_univ_three]
    linear_combination (1 - Real.cos θ) * a * hunit
  · simp [Matrix.mulVec, dotProduct, rotationAxis, axis3,
      Fin.sum_univ_three]
    linear_combination (1 - Real.cos θ) * b * hunit
  · simp [Matrix.mulVec, dotProduct, rotationAxis, axis3,
      Fin.sum_univ_three]
    linear_combination (1 - Real.cos θ) * c * hunit

/-- Polynomial Gram identity for Rodrigues' matrix. It records the
only two residuals: axis length and the sine/cosine relation. -/
theorem rotation_axis_gram_component
    (θ a b c : ℝ) (i j : Fin 3) :
    ((rotationAxis θ a b c).transpose * rotationAxis θ a b c) i j -
        (if i = j then 1 else 0) =
      ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 - 1) *
        ((if i = j then 1 else 0) - axis3 a b c i * axis3 a b c j) +
      (a ^ 2 + b ^ 2 + c ^ 2 - 1) *
        ((Real.sin θ) ^ 2 * (if i = j then 1 else 0) +
          (1 - Real.cos θ) ^ 2 * axis3 a b c i * axis3 a b c j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply] <;>
    simp [rotationAxis, axis3, -Real.cos_sq_add_sin_sq,
      -Real.sin_sq_add_cos_sq] <;>
    ring

/-- The unit-axis Rodrigues matrix is orthogonal. -/
theorem rotation_axis_transpose_mul_self
    (θ a b c : ℝ) (hunit : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    (rotationAxis θ a b c).transpose * rotationAxis θ a b c = 1 := by
  ext i j
  have h := rotation_axis_gram_component θ a b c i j
  have htrig : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 - 1 = 0 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [htrig, hunit] at h
  simp only [zero_mul, add_zero, sub_self, zero_mul] at h
  have h' := sub_eq_zero.mp h
  rw [Matrix.one_apply]
  exact h'

/-- Determinant of Rodrigues' matrix before imposing unit length. -/
theorem rotation_axis_det_formula (θ a b c : ℝ) :
    (rotationAxis θ a b c).det =
      (Real.cos θ + (1 - Real.cos θ) * (a ^ 2 + b ^ 2 + c ^ 2)) *
        ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 *
          (a ^ 2 + b ^ 2 + c ^ 2)) := by
  rw [Matrix.det_fin_three]
  simp [rotationAxis]
  ring

/-- Unit-axis Rodrigues rotations preserve orientation. -/
theorem rotation_axis_det_one
    (θ a b c : ℝ) (hunit : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    (rotationAxis θ a b c).det = 1 := by
  rw [rotation_axis_det_formula, hunit]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem rotation_about_fixes_axis
    (θ : ℝ) (n : Bloch3) (hunit : squaredLength3 n = 1) :
    (rotationAbout θ n).mulVec n = n := by
  have hc : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [squaredLength3, Fin.sum_univ_three] using hunit
  simpa only [rotationAbout, axis3_coordinates] using
    rotation_axis_fixes_axis θ (n 0) (n 1) (n 2) hc

theorem rotation_about_orthogonal
    (θ : ℝ) (n : Bloch3) (hunit : squaredLength3 n = 1) :
    (rotationAbout θ n).transpose * rotationAbout θ n = 1 := by
  have hc : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [squaredLength3, Fin.sum_univ_three] using hunit
  exact rotation_axis_transpose_mul_self θ (n 0) (n 1) (n 2) hc

theorem rotation_about_det_one
    (θ : ℝ) (n : Bloch3) (hunit : squaredLength3 n = 1) :
    (rotationAbout θ n).det = 1 := by
  have hc : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [squaredLength3, Fin.sum_univ_three] using hunit
  exact rotation_axis_det_one θ (n 0) (n 1) (n 2) hc

/-- A three-vector has zero squared Euclidean length exactly when
all its components vanish. -/
theorem squared_length3_eq_zero_iff (p : Bloch3) :
    squaredLength3 p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have h' : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 0 := by
      simpa [squaredLength3, Fin.sum_univ_three] using h
    funext i
    fin_cases i
    · change p 0 = 0
      nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
    · change p 1 = 0
      nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
    · change p 2 = 0
      nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  · rintro rfl
    simp [squaredLength3]

/-- The unit-axis version of the source's nonzero-sine hidden-direction
classification, stated as the exact vector eigenvalue equation. -/
theorem rotation_axis_hidden_iff_of_sin_ne_zero
    (θ a b c x y z u v w : ℝ)
    (hunit : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (hsin : Real.sin θ ≠ 0) :
    orientedCorrelation
      (rotationAxis θ a b c * symmetricCorrelation x y z u v w) = 0 ↔
      (symmetricCorrelation x y z u v w).mulVec (axis3 a b c) =
        fun i => symmetricTrace x z w * axis3 a b c i := by
  let n := axis3 a b c
  let q := (symmetricCorrelation x y z u v w).mulVec n
  let t := symmetricTrace x z w
  let m := dot3 n q
  have hn : squaredLength3 n = 1 := by
    simpa [n, squaredLength3, axis3, Fin.sum_univ_three] using hunit
  have hd : 0 < (1 - Real.cos θ) / 2 := by
    have hs : 0 < (Real.sin θ) ^ 2 := sq_pos_of_ne_zero hsin
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (1 + Real.cos θ)]
  have hs : 0 < (Real.sin θ) ^ 2 / 4 := by positivity
  have hnorm := rotation_axis_angle_identity θ a b c x y z u v w hunit
  change squaredLength3
      (orientedCorrelation
        (rotationAxis θ a b c * symmetricCorrelation x y z u v w)) =
      (1 - Real.cos θ) / 2 *
        squaredLength3 (fun i => q i - m * n i) +
      (Real.sin θ) ^ 2 / 4 * (t - m) ^ 2 at hnorm
  have hdot : dot3 n (fun i => t * n i) = t := by
    calc
      dot3 n (fun i => t * n i) = t * squaredLength3 n := by
        simp [dot3, squaredLength3, Fin.sum_univ_three]
        ring
      _ = t := by rw [hn]; ring
  constructor
  · intro hz
    have hsum : (1 - Real.cos θ) / 2 *
        squaredLength3 (fun i => q i - m * n i) +
        (Real.sin θ) ^ 2 / 4 * (t - m) ^ 2 = 0 := by
      rw [← hnorm]
      simp [hz, squaredLength3]
    have hpnonneg : 0 ≤ squaredLength3 (fun i => q i - m * n i) := by
      simp [squaredLength3, Fin.sum_univ_three]
      positivity
    have htnonneg : 0 ≤ (t - m) ^ 2 := sq_nonneg _
    have hpterm : (1 - Real.cos θ) / 2 *
        squaredLength3 (fun i => q i - m * n i) = 0 := by
      have hqterm : 0 ≤ (Real.sin θ) ^ 2 / 4 * (t - m) ^ 2 :=
        mul_nonneg (le_of_lt hs) htnonneg
      have hpt : 0 ≤ (1 - Real.cos θ) / 2 *
          squaredLength3 (fun i => q i - m * n i) :=
        mul_nonneg (le_of_lt hd) hpnonneg
      linarith
    have hpzero : (fun i => q i - m * n i) = 0 :=
      (squared_length3_eq_zero_iff _).mp
        ((mul_eq_zero.mp hpterm).resolve_left (ne_of_gt hd))
    have htzero : t - m = 0 := by
      have htterm : (Real.sin θ) ^ 2 / 4 * (t - m) ^ 2 = 0 := by
        rw [hpterm] at hsum
        simpa using hsum
      have hsq : (t - m) ^ 2 = 0 :=
        (mul_eq_zero.mp htterm).resolve_left (ne_of_gt hs)
      nlinarith
    change q = fun i => t * n i
    funext i
    have hi := congrArg (fun p : Bloch3 => p i) hpzero
    simp only [Pi.zero_apply] at hi
    have hmt : m = t := by linarith
    calc
      q i = m * n i := sub_eq_zero.mp hi
      _ = t * n i := by rw [hmt]
  · intro hq
    change q = (fun i => t * n i) at hq
    have hm : m = t := by
      dsimp [m]
      rw [hq]
      exact hdot
    have hp : (fun i => q i - m * n i) = 0 := by
      rw [hq, hm]
      funext i
      simp
    have hlen : squaredLength3
        (orientedCorrelation
          (rotationAxis θ a b c * symmetricCorrelation x y z u v w)) = 0 := by
      rw [hnorm, hp, hm]
      simp [squaredLength3]
    exact (squared_length3_eq_zero_iff _).mp hlen

/-- A unit-axis perpendicular component vanishes exactly for a vector
parallel to that axis. -/
theorem projected_zero_iff_parallel
    (n q : Bloch3) (hunit : squaredLength3 n = 1) :
    (fun i => q i - dot3 n q * n i) = 0 ↔
      ∃ k : ℝ, q = fun i => k * n i := by
  constructor
  · intro h
    refine ⟨dot3 n q, ?_⟩
    funext i
    have hi := congrArg (fun p : Bloch3 => p i) h
    simp only [Pi.zero_apply] at hi
    exact sub_eq_zero.mp hi
  · rintro ⟨k, rfl⟩
    have hd : dot3 n (fun i => k * n i) = k := by
      calc
        dot3 n (fun i => k * n i) = k * squaredLength3 n := by
          simp [dot3, squaredLength3, Fin.sum_univ_three]
          ring
        _ = k := by rw [hunit]; ring
    rw [hd]
    funext i
    simp

/-- A half-turn leaves exactly the correlation changes whose axis
response is parallel to the axis. The sine/cosine hypotheses include
every angle representing a half-turn. -/
theorem rotation_axis_half_turn_hidden_iff
    (θ a b c x y z u v w : ℝ)
    (hunit : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (hsin : Real.sin θ = 0) (hcos : Real.cos θ = -1) :
    orientedCorrelation
      (rotationAxis θ a b c * symmetricCorrelation x y z u v w) = 0 ↔
      ∃ k : ℝ,
        (symmetricCorrelation x y z u v w).mulVec (axis3 a b c) =
          fun i => k * axis3 a b c i := by
  let n := axis3 a b c
  let q := (symmetricCorrelation x y z u v w).mulVec n
  let m := dot3 n q
  have hn : squaredLength3 n = 1 := by
    simpa [n, squaredLength3, axis3, Fin.sum_univ_three] using hunit
  have hnorm := rotation_axis_angle_identity θ a b c x y z u v w hunit
  change squaredLength3
      (orientedCorrelation
        (rotationAxis θ a b c * symmetricCorrelation x y z u v w)) =
      (1 - Real.cos θ) / 2 *
        squaredLength3 (fun i => q i - m * n i) +
      (Real.sin θ) ^ 2 / 4 *
        (symmetricTrace x z w - m) ^ 2 at hnorm
  rw [hsin, hcos] at hnorm
  norm_num at hnorm
  change _ ↔ ∃ k : ℝ, q = fun i => k * n i
  rw [← projected_zero_iff_parallel n q hn]
  constructor
  · intro h
    apply (squared_length3_eq_zero_iff _).mp
    rw [← hnorm]
    simp [h, squaredLength3]
  · intro h
    apply (squared_length3_eq_zero_iff _).mp
    rw [hnorm, h]
    simp [squaredLength3]

/-- Every identity-angle rotation hides a symmetric correlation
change, for any axis coordinates. -/
theorem rotation_axis_identity_hidden
    (θ a b c x y z u v w : ℝ)
    (hsin : Real.sin θ = 0) (hcos : Real.cos θ = 1) :
    orientedCorrelation
      (rotationAxis θ a b c * symmetricCorrelation x y z u v w) = 0 := by
  rw [rotation_axis_oriented_formula]
  simp [hsin, hcos]
  funext i
  rfl

/-- PUB05 Lemma 4.1, displayed identity: every symmetric correlation
matrix and every unit rotation axis. `axisProjection n` is `I₃-nnᵀ`;
`dot3 n (S.mulVec n)` is the scalar `nᵀSn`. -/
theorem angle_resolved_hidden_direction_norm
    (θ a b c : ℝ) (S : Correlation3)
    (hS : S.transpose = S)
    (hunit : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    squaredLength3 (orientedCorrelation (rotationAxis θ a b c * S)) =
      (1 - Real.cos θ) / 2 *
        squaredLength3
          ((axisProjection (axis3 a b c)).mulVec
            (S.mulVec (axis3 a b c))) +
      (Real.sin θ) ^ 2 / 4 *
        (S.trace - dot3 (axis3 a b c) (S.mulVec (axis3 a b c))) ^ 2 := by
  have heq := symmetric_correlation_coordinates S hS
  simpa only [← heq] using
    rotation_axis_source_norm_identity θ a b c
      (S 0 0) (S 0 1) (S 1 1) (S 0 2) (S 1 2) (S 2 2) hunit

/-- PUB05 Lemma 4.1, nonzero-sine clause, for every symmetric matrix
and every unit axis. -/
theorem angle_resolved_hidden_direction_iff
    (θ a b c : ℝ) (S : Correlation3)
    (hS : S.transpose = S)
    (hunit : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (hsin : Real.sin θ ≠ 0) :
    orientedCorrelation (rotationAxis θ a b c * S) = 0 ↔
      S.mulVec (axis3 a b c) = fun i => S.trace * axis3 a b c i := by
  have heq := symmetric_correlation_coordinates S hS
  have htrace : S.trace = symmetricTrace (S 0 0) (S 1 1) (S 2 2) := by
    rw [Matrix.trace_fin_three]
    rfl
  simpa only [← heq, ← htrace] using
    rotation_axis_hidden_iff_of_sin_ne_zero θ a b c
      (S 0 0) (S 0 1) (S 1 1) (S 0 2) (S 1 2) (S 2 2) hunit hsin

/-- PUB05 Lemma 4.1, all-axis half-turn clause. -/
theorem angle_resolved_half_turn_iff
    (θ a b c : ℝ) (S : Correlation3)
    (hS : S.transpose = S)
    (hunit : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (hsin : Real.sin θ = 0) (hcos : Real.cos θ = -1) :
    orientedCorrelation (rotationAxis θ a b c * S) = 0 ↔
      ∃ k : ℝ, S.mulVec (axis3 a b c) = fun i => k * axis3 a b c i := by
  have heq := symmetric_correlation_coordinates S hS
  simpa only [← heq] using
    rotation_axis_half_turn_hidden_iff θ a b c
      (S 0 0) (S 0 1) (S 1 1) (S 0 2) (S 1 2) (S 2 2)
      hunit hsin hcos

/-- PUB05 Lemma 4.1, all-axis identity-rotation clause. -/
theorem angle_resolved_identity_hidden
    (θ a b c : ℝ) (S : Correlation3)
    (hS : S.transpose = S)
    (hsin : Real.sin θ = 0) (hcos : Real.cos θ = 1) :
    orientedCorrelation (rotationAxis θ a b c * S) = 0 := by
  have heq := symmetric_correlation_coordinates S hS
  simpa only [← heq] using
    rotation_axis_identity_hidden θ a b c
      (S 0 0) (S 0 1) (S 1 1) (S 0 2) (S 1 2) (S 2 2) hsin hcos

/-- The source's full Lemma 4.1 norm identity, with a vector-valued
unit axis and the Rodrigues rotation `rotationAbout θ n`. -/
theorem angle_resolved_norm
    (θ : ℝ) (n : Bloch3) (S : Correlation3)
    (hunit : squaredLength3 n = 1) (hS : S.transpose = S) :
    squaredLength3 (orientedCorrelation (rotationAbout θ n * S)) =
      (1 - Real.cos θ) / 2 *
        squaredLength3 ((axisProjection n).mulVec (S.mulVec n)) +
      (Real.sin θ) ^ 2 / 4 *
        (S.trace - dot3 n (S.mulVec n)) ^ 2 := by
  have hc : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [squaredLength3, Fin.sum_univ_three] using hunit
  simpa only [rotationAbout, axis3_coordinates] using
    angle_resolved_hidden_direction_norm θ (n 0) (n 1) (n 2) S hS hc

/-- For a nonzero sine, the hidden direction satisfies exactly
`Sn = (tr S)n`. -/
theorem angle_resolved_hidden_iff
    (θ : ℝ) (n : Bloch3) (S : Correlation3)
    (hunit : squaredLength3 n = 1) (hS : S.transpose = S)
    (hsin : Real.sin θ ≠ 0) :
    orientedCorrelation (rotationAbout θ n * S) = 0 ↔
      S.mulVec n = fun i => S.trace * n i := by
  have hc : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [squaredLength3, Fin.sum_univ_three] using hunit
  simpa only [rotationAbout, axis3_coordinates] using
    angle_resolved_hidden_direction_iff θ (n 0) (n 1) (n 2)
      S hS hc hsin

/-- Every half-turn hides exactly the directions with `Sn` parallel
to its unit axis. -/
theorem angle_resolved_half_turn
    (θ : ℝ) (n : Bloch3) (S : Correlation3)
    (hunit : squaredLength3 n = 1) (hS : S.transpose = S)
    (hsin : Real.sin θ = 0) (hcos : Real.cos θ = -1) :
    orientedCorrelation (rotationAbout θ n * S) = 0 ↔
      ∃ k : ℝ, S.mulVec n = fun i => k * n i := by
  have hc : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [squaredLength3, Fin.sum_univ_three] using hunit
  simpa only [rotationAbout, axis3_coordinates] using
    angle_resolved_half_turn_iff θ (n 0) (n 1) (n 2)
      S hS hc hsin hcos

/-- An identity-angle rotation imposes no extra condition on a
symmetric correlation change. -/
theorem angle_resolved_identity
    (θ : ℝ) (n : Bloch3) (S : Correlation3)
    (hS : S.transpose = S)
    (hsin : Real.sin θ = 0) (hcos : Real.cos θ = 1) :
    orientedCorrelation (rotationAbout θ n * S) = 0 := by
  simpa only [rotationAbout, axis3_coordinates] using
    angle_resolved_identity_hidden θ (n 0) (n 1) (n 2)
      S hS hsin hcos

end Continuance.SpinReadout
