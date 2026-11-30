import Continuance.TidalReconstruction.RulerDrift
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-!
# PUB03 Riccati and trace kinematics

The pointwise identities and the differentiability of `L = X' X⁻¹` are
derived from an invertible twice differentiated matrix path.
-/

namespace Continuance.TidalReconstruction

private abbrev Square (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- Velocity gradient in the source paragraph. -/
noncomputable def velocityGradient {d : ℕ}
    (position velocity : Square d) : Square d :=
  velocity * position⁻¹

/-- Symmetric and skew parts of the velocity gradient. -/
noncomputable def velocitySymmetricPart {d : ℕ} (L : Square d) : Square d :=
  (1 / 2 : ℝ) • (L + L.transpose)

noncomputable def velocitySkewPart {d : ℕ} (L : Square d) : Square d :=
  (1 / 2 : ℝ) • (L - L.transpose)

theorem velocity_parts_sum {d : ℕ} (L : Square d) :
    velocitySymmetricPart L + velocitySkewPart L = L := by
  unfold velocitySymmetricPart velocitySkewPart
  module

theorem velocity_symmetric_part_transpose {d : ℕ} (L : Square d) :
    (velocitySymmetricPart L).transpose = velocitySymmetricPart L := by
  simp [velocitySymmetricPart, Matrix.transpose_smul,
    Matrix.transpose_add, add_comm]

theorem velocity_skew_part_transpose {d : ℕ} (L : Square d) :
    (velocitySkewPart L).transpose = -velocitySkewPart L := by
  simp [velocitySkewPart, Matrix.transpose_smul,
    sub_eq_add_neg]

/-- A symmetric matrix is trace-orthogonal to a skew matrix. -/
theorem symmetric_skew_trace_zero {d : ℕ}
    (D omega : Square d)
    (hD : D.transpose = D) (hOmega : omega.transpose = -omega) :
    Matrix.trace (D * omega) = 0 := by
  have htranspose := Matrix.trace_transpose (D * omega)
  rw [Matrix.transpose_mul, hOmega, hD, Matrix.neg_mul,
    Matrix.trace_neg, Matrix.trace_mul_comm] at htranspose
  linarith

/-- The rotation square enters the trace with a negative sign. -/
theorem skew_square_trace_eq_negative_frobenius {d : ℕ}
    (omega : Square d) (hOmega : omega.transpose = -omega) :
    Matrix.trace (omega * omega) = -frobeniusNormSquared omega := by
  simp [frobeniusNormSquared, hOmega]

/-- The source's quadratic trace decomposition for any velocity gradient. -/
theorem velocity_square_trace_decomposition {d : ℕ} (L : Square d) :
    Matrix.trace (L * L) =
      Matrix.trace (velocitySymmetricPart L * velocitySymmetricPart L) -
        frobeniusNormSquared (velocitySkewPart L) := by
  let D := velocitySymmetricPart L
  let omega := velocitySkewPart L
  have hL : D + omega = L := velocity_parts_sum L
  have hD : D.transpose = D := velocity_symmetric_part_transpose L
  have hOmega : omega.transpose = -omega := velocity_skew_part_transpose L
  have hcross : Matrix.trace (D * omega) = 0 :=
    symmetric_skew_trace_zero D omega hD hOmega
  have hcross' : Matrix.trace (omega * D) = 0 := by
    rw [← Matrix.trace_mul_comm]
    exact hcross
  have hsquare := skew_square_trace_eq_negative_frobenius omega hOmega
  change Matrix.trace (L * L) =
    Matrix.trace (D * D) - frobeniusNormSquared omega
  conv_lhs => rw [← hL]
  simp only [Matrix.add_mul, Matrix.mul_add,
    Matrix.trace_add, hcross, hcross', hsquare]
  ring

/-- Invertibility makes `L X` the actual source velocity. -/
theorem velocity_gradient_times_position {d : ℕ}
    (position velocity : Square d) (hunit : IsUnit position) :
    velocityGradient position velocity * position = velocity := by
  have hleft : position⁻¹ * position = 1 :=
    Matrix.nonsing_inv_mul position
      ((Matrix.isUnit_iff_isUnit_det position).mp hunit)
  simp [velocityGradient, Matrix.mul_assoc, hleft]

/-- The source skew pairing is twice the material-frame rotation. -/
theorem pairing_eq_twice_velocity_rotation {d : ℕ}
    (position velocity : Square d) (hunit : IsUnit position) :
    relativeMotionPairing position velocity =
      2 • (position.transpose *
        velocitySkewPart (velocityGradient position velocity) * position) := by
  let L := velocityGradient position velocity
  have hLX : L * position = velocity :=
    velocity_gradient_times_position position velocity hunit
  change relativeMotionPairing position velocity =
    2 • (position.transpose * velocitySkewPart L * position)
  calc
    _ = position.transpose * (L - L.transpose) * position := by
      rw [← hLX]
      unfold relativeMotionPairing
      rw [Matrix.transpose_mul]
      noncomm_ring
    _ = 2 • (position.transpose * velocitySkewPart L * position) := by
      unfold velocitySkewPart
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      module

/-- The trace of a matrix path has the trace of its matrix derivative. -/
theorem matrix_trace_hasDerivAt {d : ℕ}
    (L : ℝ → Square d) (dL : Square d) (time : ℝ)
    (hL : HasDerivAt L dL time) :
    HasDerivAt (fun t => Matrix.trace (L t)) (Matrix.trace dL) time := by
  have hs : HasDerivAt
      (fun t => ∑ i : Fin d, L t i i)
      (∑ i : Fin d, dL i i) time := by
    convert (HasDerivAt.sum (u := Finset.univ) (fun i _ =>
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hL i) i))) using 1
    funext t
    simp only [Finset.sum_apply]
  simpa only [Matrix.trace, Matrix.diag_apply] using hs

/-- A pointwise Riccati law from actual derivative records and invertibility. -/
theorem velocity_gradient_riccati_of_derivative {d : ℕ}
    (position velocity acceleration gradient gradientDerivative tide :
      ℝ → Square d)
    (hPosition : ∀ t, HasDerivAt position (velocity t) t)
    (hVelocity : ∀ t, HasDerivAt velocity (acceleration t) t)
    (hGradient : ∀ t, HasDerivAt gradient (gradientDerivative t) t)
    (hDefinition : ∀ t, gradient t =
      velocityGradient (position t) (velocity t))
    (hInvertible : ∀ t, IsUnit (position t))
    (hJacobi : ∀ t, acceleration t = -(tide t * position t))
    (time : ℝ) :
    gradientDerivative time + gradient time * gradient time + tide time = 0 := by
  have hLX : ∀ t, gradient t * position t = velocity t := by
    intro t
    rw [hDefinition t]
    exact velocity_gradient_times_position _ _ (hInvertible t)
  have hproduct := camera_matrix_mul_hasDerivAt gradient position
    (gradientDerivative time) (velocity time) time
    (hGradient time) (hPosition time)
  have hsame : HasDerivAt velocity
      (gradientDerivative time * position time +
        gradient time * velocity time) time := by
    simpa only [hLX] using hproduct
  have hsecond : gradientDerivative time * position time +
      gradient time * velocity time = acceleration time := by
    ext i j
    exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hsame i) j).unique
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hVelocity time) i) j)
  have hright : position time * (position time)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (position time)
      ((Matrix.isUnit_iff_isUnit_det _).mp (hInvertible time))
  have hzero :
      (gradientDerivative time + gradient time * gradient time + tide time) *
        position time = 0 := by
    calc
      _ = (gradientDerivative time * position time +
            gradient time * (gradient time * position time)) +
            tide time * position time := by noncomm_ring
      _ = (gradientDerivative time * position time +
            gradient time * velocity time) +
            tide time * position time := by rw [hLX time]
      _ = acceleration time + tide time * position time := by rw [hsecond]
      _ = 0 := by rw [hJacobi time]; abel
  calc
    _ = (gradientDerivative time + gradient time * gradient time + tide time) *
        position time * (position time)⁻¹ := by
      rw [Matrix.mul_assoc, hright, Matrix.mul_one]
    _ = 0 := by rw [hzero, Matrix.zero_mul]

/-- The source trace formula, conditional on the recorded derivative of `L`. -/
theorem riccati_trace_decomposition_of_derivative {d : ℕ}
    (gradientDerivative gradient tide : Square d)
    (hRiccati : gradientDerivative + gradient * gradient + tide = 0) :
    Matrix.trace tide =
      -Matrix.trace gradientDerivative -
        Matrix.trace (velocitySymmetricPart gradient *
          velocitySymmetricPart gradient) +
        frobeniusNormSquared (velocitySkewPart gradient) := by
  have htrace := congrArg Matrix.trace hRiccati
  simp only [Matrix.trace_add, Matrix.trace_zero] at htrace
  rw [velocity_square_trace_decomposition] at htrace
  linarith

noncomputable section InverseDerivative

variable {d : ℕ}

local instance : NormedRing (Square d) := Matrix.linftyOpNormedRing
local instance : NormedAlgebra ℝ (Square d) := Matrix.linftyOpNormedAlgebra

/-- Matrix inversion has its actual noncommutative derivative at each unit. -/
theorem velocity_matrix_inverse_hasDerivAt
    (position : ℝ → Square d) (velocity : Square d) (time : ℝ)
    (hPosition : HasDerivAt position velocity time)
    (hUnit : IsUnit (position time)) :
    HasDerivAt (fun t => (position t)⁻¹)
      (-((position time)⁻¹ * velocity * (position time)⁻¹)) time := by
  obtain ⟨unit, hUnitEq⟩ := hUnit
  have hInverse := hasFDerivAt_ringInverse (𝕜 := ℝ) unit
  rw [hUnitEq] at hInverse
  have hComposed := hInverse.comp_hasDerivAt time hPosition
  convert hComposed using 1
  · rfl
  · funext t
    simp only [Matrix.nonsing_inv_eq_ringInverse, Function.comp_apply]
  · rw [← hUnitEq, ← Matrix.coe_units_inv]
    simp [ContinuousLinearMap.mulLeftRight_apply]

/-- Differentiating the actual gradient `X' X⁻¹` needs no extra `L'` premise. -/
theorem velocity_gradient_hasDerivAt
    (position velocity : ℝ → Square d)
    (dPosition dVelocity : Square d) (time : ℝ)
    (hPosition : HasDerivAt position dPosition time)
    (hVelocity : HasDerivAt velocity dVelocity time)
    (hUnit : IsUnit (position time)) :
    HasDerivAt (fun t => velocityGradient (position t) (velocity t))
      (dVelocity * (position time)⁻¹ -
        velocityGradient (position time) (velocity time) *
          dPosition * (position time)⁻¹) time := by
  have hInverse := velocity_matrix_inverse_hasDerivAt
    position dPosition time hPosition hUnit
  have hProduct := camera_matrix_mul_hasDerivAt
    velocity (fun t => (position t)⁻¹)
    dVelocity (-((position time)⁻¹ * dPosition * (position time)⁻¹))
    time hVelocity hInverse
  have hDerivativeEq :
      dVelocity * (position time)⁻¹ +
        velocity time * -((position time)⁻¹ * dPosition * (position time)⁻¹) =
      dVelocity * (position time)⁻¹ -
        velocityGradient (position time) (velocity time) *
          dPosition * (position time)⁻¹ := by
    unfold velocityGradient
    noncomm_ring
  rw [hDerivativeEq] at hProduct
  change HasDerivAt (fun t => velocity t * (position t)⁻¹)
    (dVelocity * (position time)⁻¹ -
      velocityGradient (position time) (velocity time) *
        dPosition * (position time)⁻¹) time
  exact hProduct

end InverseDerivative

/-- The source Riccati equation from twice differentiated invertible motion. -/
theorem velocity_gradient_riccati {d : ℕ}
    (position velocity acceleration tide : ℝ → Square d)
    (hPosition : ∀ t, HasDerivAt position (velocity t) t)
    (hVelocity : ∀ t, HasDerivAt velocity (acceleration t) t)
    (hInvertible : ∀ t, IsUnit (position t))
    (hJacobi : ∀ t, acceleration t = -(tide t * position t))
    (time : ℝ) :
    let L := fun t => velocityGradient (position t) (velocity t)
    let dL := fun t => acceleration t * (position t)⁻¹ -
      L t * velocity t * (position t)⁻¹
    dL time + L time * L time + tide time = 0 := by
  dsimp
  apply velocity_gradient_riccati_of_derivative
    position velocity acceleration
    (fun t => velocityGradient (position t) (velocity t))
    (fun t => acceleration t * (position t)⁻¹ -
      velocityGradient (position t) (velocity t) * velocity t *
        (position t)⁻¹)
    tide hPosition hVelocity
  · intro t
    exact velocity_gradient_hasDerivAt position velocity
      (velocity t) (acceleration t) t
      (hPosition t) (hVelocity t) (hInvertible t)
  · intro t
    rfl
  · exact hInvertible
  · exact hJacobi

/-- The printed trace identity uses the actual derivative of `tr L`. -/
theorem velocity_gradient_trace_kinematics {d : ℕ}
    (position velocity acceleration tide : ℝ → Square d)
    (hPosition : ∀ t, HasDerivAt position (velocity t) t)
    (hVelocity : ∀ t, HasDerivAt velocity (acceleration t) t)
    (hInvertible : ∀ t, IsUnit (position t))
    (hJacobi : ∀ t, acceleration t = -(tide t * position t))
    (time : ℝ) :
    let L := fun t => velocityGradient (position t) (velocity t)
    let dL := fun t => acceleration t * (position t)⁻¹ -
      L t * velocity t * (position t)⁻¹
    HasDerivAt (fun t => Matrix.trace (L t)) (Matrix.trace (dL time)) time ∧
    Matrix.trace (tide time) =
      -Matrix.trace (dL time) -
        Matrix.trace (velocitySymmetricPart (L time) *
          velocitySymmetricPart (L time)) +
        frobeniusNormSquared (velocitySkewPart (L time)) := by
  dsimp
  have hL := velocity_gradient_hasDerivAt position velocity
    (velocity time) (acceleration time) time
    (hPosition time) (hVelocity time) (hInvertible time)
  have hRiccati := velocity_gradient_riccati position velocity acceleration tide
    hPosition hVelocity hInvertible hJacobi time
  exact ⟨matrix_trace_hasDerivAt _ _ time hL,
    riccati_trace_decomposition_of_derivative _ _ _ hRiccati⟩

/-- The Gram derivative is similar to twice the source symmetric gradient. -/
theorem gram_inverse_derivative_similarity {d : ℕ}
    (position velocity : Square d) (hUnit : IsUnit position) :
    let gram := position.transpose * position
    let gramDerivative := position.transpose * velocity +
      velocity.transpose * position
    let L := velocityGradient position velocity
    gram⁻¹ * gramDerivative =
      position⁻¹ * (L + L.transpose) * position := by
  dsimp
  let L := velocityGradient position velocity
  have hLX : L * position = velocity :=
    velocity_gradient_times_position position velocity hUnit
  have hRight : position * position⁻¹ = 1 :=
    Matrix.mul_nonsing_inv position
      ((Matrix.isUnit_iff_isUnit_det position).mp hUnit)
  have hLeft : position⁻¹ * position = 1 :=
    Matrix.nonsing_inv_mul position
      ((Matrix.isUnit_iff_isUnit_det position).mp hUnit)
  have hTransposeLeft : (position.transpose)⁻¹ * position.transpose = 1 := by
    rw [← Matrix.transpose_nonsing_inv]
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using
      congrArg Matrix.transpose hRight
  simp only [velocityGradient, Matrix.mul_inv_rev, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, Matrix.mul_add, Matrix.add_mul]
  calc
    _ = position⁻¹ * ((position.transpose)⁻¹ * position.transpose) * velocity +
        position⁻¹ * ((position.transpose)⁻¹ * velocity.transpose) * position := by
          noncomm_ring
    _ = position⁻¹ * velocity +
        position⁻¹ * ((position.transpose)⁻¹ * velocity.transpose) * position := by
          rw [hTransposeLeft, Matrix.mul_one]
    _ = position⁻¹ * (velocity * position⁻¹) * position +
        position⁻¹ * ((position.transpose)⁻¹ * velocity.transpose) * position := by
          simp only [Matrix.mul_assoc, hLeft, Matrix.mul_one]

/-- Trace does not depend on the coordinates used to represent an operator. -/
theorem velocity_trace_similarity {d : ℕ}
    (position operator : Square d) (hUnit : IsUnit position) :
    Matrix.trace (position⁻¹ * operator * position) =
      Matrix.trace operator := by
  have hRight : position * position⁻¹ = 1 :=
    Matrix.mul_nonsing_inv position
      ((Matrix.isUnit_iff_isUnit_det position).mp hUnit)
  rw [Matrix.trace_mul_comm (position⁻¹ * operator) position]
  rw [← Matrix.mul_assoc position position⁻¹ operator,
    hRight, Matrix.one_mul]

/-- The measured Gram rate fixes the trace of the velocity gradient. -/
theorem gram_rate_fixes_velocity_trace {d : ℕ}
    (position velocity : Square d) (hUnit : IsUnit position) :
    let gram := position.transpose * position
    let gramDerivative := position.transpose * velocity +
      velocity.transpose * position
    let L := velocityGradient position velocity
    Matrix.trace (gram⁻¹ * gramDerivative) = 2 * Matrix.trace L := by
  dsimp
  rw [gram_inverse_derivative_similarity position velocity hUnit]
  rw [velocity_trace_similarity position _ hUnit]
  simp only [Matrix.trace_add, Matrix.trace_transpose]
  ring

/-- The Gram rate also fixes the quadratic symmetric trace. -/
theorem gram_rate_fixes_symmetric_square {d : ℕ}
    (position velocity : Square d) (hUnit : IsUnit position) :
    let gram := position.transpose * position
    let gramDerivative := position.transpose * velocity +
      velocity.transpose * position
    let L := velocityGradient position velocity
    Matrix.trace ((gram⁻¹ * gramDerivative) *
      (gram⁻¹ * gramDerivative)) =
        4 * Matrix.trace (velocitySymmetricPart L *
          velocitySymmetricPart L) := by
  dsimp
  rw [gram_inverse_derivative_similarity position velocity hUnit]
  have hRight : position * position⁻¹ = 1 :=
    Matrix.mul_nonsing_inv position
      ((Matrix.isUnit_iff_isUnit_det position).mp hUnit)
  let A := velocityGradient position velocity +
    (velocityGradient position velocity).transpose
  change Matrix.trace ((position⁻¹ * A * position) *
    (position⁻¹ * A * position)) =
      4 * Matrix.trace (velocitySymmetricPart
        (velocityGradient position velocity) *
          velocitySymmetricPart (velocityGradient position velocity))
  have hProduct :
      (position⁻¹ * A * position) * (position⁻¹ * A * position) =
        position⁻¹ * (A * A) * position := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc position position⁻¹ (A * position),
      hRight, Matrix.one_mul]
  rw [hProduct, velocity_trace_similarity position (A * A) hUnit]
  unfold velocitySymmetricPart
  simp only [smul_mul_assoc, mul_smul_comm, Matrix.trace_smul]
  ring

end Continuance.TidalReconstruction
