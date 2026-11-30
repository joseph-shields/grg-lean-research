import Continuance.TidalReconstruction.CompleteInverse
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Group
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # GRG T6: ordered comparison and the existing tidal inverse

Source: condensed construction v0.15, T6 and retained tidal geometry;
atlas T6a, T6c, R6. Geometry/calibration hypotheses are retained.
-/

namespace Continuance.GRG

/-- Exchange reverses transport; the closed comparison doubles that reversal. -/
theorem opposed_commutator {G : Type*} [Group G] (S T : G)
    (hopposed : S * T * S⁻¹ = T⁻¹) :
    S * T * S⁻¹ * T⁻¹ = (T * T)⁻¹ := by
  rw [hopposed, mul_inv_rev]

/-- The quadratic mismatch has exactly the kernel of the mismatch readings. -/
theorem common_response_kernel
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (difference : E →L[ℝ] F) :
    ((ContinuousLinearMap.adjoint difference).comp difference).ker = difference.ker :=
  difference.ker_adjoint_comp_self

/-- Enhanced terminology reuses the original sign convention exactly. -/
abbrev tidalSkew {dimension : ℕ}
    (position velocity : Matrix (Fin dimension) (Fin dimension) ℝ) :=
  Continuance.TidalReconstruction.relativeMotionPairing position velocity

/-- The GRG readout is the existing Gram/skew coefficient, without a new model. -/
noncomputable def tidalVelocity {dimension : ℕ}
    (position gramInverse gramDerivative skew : Matrix (Fin dimension) (Fin dimension) ℝ) :=
  position * Continuance.TidalReconstruction.shapeLiftCoefficient
    gramInverse gramDerivative skew

theorem tidal_velocity_is_existing_inverse {dimension : ℕ}
    (position positionInverse gramInverse velocity gramDerivative skew :
      Matrix (Fin dimension) (Fin dimension) ℝ)
    (hposition : position * positionInverse = 1)
    (hgram : gramInverse * (position.transpose * position) = 1)
    (hderivative : gramDerivative =
      position.transpose * velocity + velocity.transpose * position)
    (hskew : skew = tidalSkew position velocity) :
    velocity = tidalVelocity position gramInverse gramDerivative skew := by
  exact Continuance.TidalReconstruction.compatible_velocity_forced
    position positionInverse gramInverse velocity gramDerivative skew
    hposition hgram hderivative hskew

/-- Direct re-export of the full existing existence/uniqueness theorem.
Its original C², interval, positivity and initial-orientation conditions remain. -/
abbrev completeTidalInverse :=
  @Continuance.TidalReconstruction.complete_shape_skew_inverse_forward

/-- In complex coordinates, multiplication by I is the real quarter-turn J. -/
def opposedGenerator : ℂ × ℂ := (Complex.I, -Complex.I)

theorem complex_generator_is_quarter_turn (z : ℂ) :
    (Complex.I * z).re = -z.im ∧ (Complex.I * z).im = z.re := by
  simp [Complex.mul_re, Complex.mul_im]

theorem exchange_reverses_opposed_generator : opposedGenerator.swap = -opposedGenerator := by
  simp [opposedGenerator]

/-- The actual exponential exp(αK), acting on the two opposed planes. -/
noncomputable def opposedTransport (angle : ℝ) (state : ℂ × ℂ) : ℂ × ℂ :=
  NormedSpace.exp (angle • opposedGenerator) * state

theorem opposed_transport_coordinates (angle : ℝ) (state : ℂ × ℂ) :
    opposedTransport angle state =
      (Complex.exp ((angle : ℂ) * Complex.I) * state.1,
        Complex.exp (-((angle : ℂ) * Complex.I)) * state.2) := by
  ext <;> simp [opposedTransport, opposedGenerator, Complex.exp_eq_exp_ℂ,
    RCLike.real_smul_eq_coe_mul]

theorem opposed_transport_add (a b : ℝ) (state : ℂ × ℂ) :
    opposedTransport a (opposedTransport b state) = opposedTransport (a + b) state := by
  simp only [opposed_transport_coordinates]
  ext <;> dsimp
  all_goals rw [← mul_assoc, ← Complex.exp_add]; congr 1 <;> push_cast <;> ring

theorem opposed_transport_inverse (a : ℝ) (state : ℂ × ℂ) :
    opposedTransport (-a) (opposedTransport a state) = state := by
  rw [opposed_transport_add]
  simp [opposed_transport_coordinates]

/-- T6, with S its own inverse and T(-α) the checked inverse transport. -/
theorem opposed_exponential_commutator (angle : ℝ) (state : ℂ × ℂ) :
    (opposedTransport angle ((opposedTransport (-angle) state).swap)).swap =
      opposedTransport (-2 * angle) state := by
  simp only [opposed_transport_coordinates]
  ext <;> dsimp
  all_goals rw [← mul_assoc, ← Complex.exp_add]; congr 1 <;> push_cast <;> ring

theorem opposed_quarter_turn_commutator (state : ℂ × ℂ) :
    (opposedTransport (Real.pi / 2) ((opposedTransport (-(Real.pi / 2)) state).swap)).swap =
      -state := by
  rw [opposed_exponential_commutator]
  have ha : -2 * (Real.pi / 2) = -Real.pi := by ring
  rw [ha, opposed_transport_coordinates]
  ext <;> simp [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]

end Continuance.GRG
