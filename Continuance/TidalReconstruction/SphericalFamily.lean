import Continuance.TidalReconstruction.TraceMinimum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Three-dimensional equal-shape Jacobi family

The explicit rotation history in PUB03 Proposition 6.1.
-/

namespace Continuance.TidalReconstruction

private abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

/-- Rotation around the third coordinate axis. -/
noncomputable def zRotation (angle : ℝ) : M3 :=
  !![Real.cos angle, -Real.sin angle, 0;
     Real.sin angle, Real.cos angle, 0;
     0, 0, 1]

/-- The infinitesimal generator of `zRotation`. -/
def zGenerator : M3 :=
  !![0, -1, 0;
     1, 0, 0;
     0, 0, 0]

/-- The plane on which the rotation acts. -/
def zPlane : M3 :=
  !![1, 0, 0;
     0, 1, 0;
     0, 0, 0]

theorem z_generator_transpose : zGenerator.transpose = -zGenerator := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [zGenerator]

theorem z_generator_square : zGenerator * zGenerator = -zPlane := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [zGenerator, zPlane, Matrix.mul_apply, Fin.sum_univ_succ]

theorem z_rotation_orthogonal (angle : ℝ) :
    (zRotation angle).transpose * zRotation angle = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zRotation, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    nlinarith [Real.sin_sq_add_cos_sq angle]

theorem z_rotation_generator_commutes (angle : ℝ) :
    zGenerator * zRotation angle = zRotation angle * zGenerator := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zRotation, zGenerator, Matrix.mul_apply, Fin.sum_univ_succ]

theorem z_rotation_preserves_generator (angle : ℝ) :
    (zRotation angle).transpose * zGenerator * zRotation angle = zGenerator := by
  rw [Matrix.mul_assoc]
  rw [z_rotation_generator_commutes]
  rw [← Matrix.mul_assoc, z_rotation_orthogonal, Matrix.one_mul]

/-- Differentiating the explicit trigonometric matrix gives its
infinitesimal generator. -/
theorem z_rotation_hasDerivAt (angle : ℝ) :
    HasDerivAt zRotation (zGenerator * zRotation angle) angle := by
  have neg_sin : HasDerivAt (fun x : ℝ => -Real.sin x)
      (-Real.cos angle) angle := by
    convert (Real.hasDerivAt_sin angle).neg using 1
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    first
    | simpa [zRotation, zGenerator, Matrix.mul_apply, Fin.sum_univ_succ]
        using (Real.hasDerivAt_cos angle)
    | simpa [zRotation, zGenerator, Matrix.mul_apply, Fin.sum_univ_succ]
        using (Real.hasDerivAt_sin angle)
    | simpa [zRotation, zGenerator, Matrix.mul_apply, Fin.sum_univ_succ]
        using neg_sin
    | simpa [zRotation, zGenerator, Matrix.mul_apply, Fin.sum_univ_succ]
        using (hasDerivAt_const angle (0 : ℝ))
    | simpa [zRotation, zGenerator, Matrix.mul_apply, Fin.sum_univ_succ]
        using (hasDerivAt_const angle (1 : ℝ))

theorem z_generator_rotation_hasDerivAt (angle : ℝ) :
    HasDerivAt (fun x => zGenerator * zRotation x)
      (zGenerator * zGenerator * zRotation angle) angle := by
  have neg_sin : HasDerivAt (fun x : ℝ => -Real.sin x)
      (-Real.cos angle) angle := by
    convert (Real.hasDerivAt_sin angle).neg using 1
  have neg_cos : HasDerivAt (fun x : ℝ => -Real.cos x)
      (Real.sin angle) angle := by
    convert (Real.hasDerivAt_cos angle).neg using 1
    ring
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    first
    | simpa [zRotation, zGenerator, Matrix.mul_apply, Fin.sum_univ_succ]
        using (Real.hasDerivAt_cos angle)
    | simpa [zRotation, zGenerator, Matrix.mul_apply, Fin.sum_univ_succ]
        using (Real.hasDerivAt_sin angle)
    | simpa [zRotation, zGenerator, Matrix.mul_apply, Fin.sum_univ_succ]
        using neg_sin
    | simpa [zRotation, zGenerator, Matrix.mul_apply, Fin.sum_univ_succ]
        using neg_cos
    | simpa [zRotation, zGenerator, Matrix.mul_apply, Fin.sum_univ_succ]
        using (hasDerivAt_const angle (0 : ℝ))

/-- The common radial factor in the source family. -/
def radialScale (alpha time : ℝ) : ℝ := 1 + alpha * time

/-- The decelerating rotation angle in the source family. -/
noncomputable def rotationAngle (alpha omega time : ℝ) : ℝ :=
  omega * time / radialScale alpha time

theorem radial_scale_hasDerivAt (alpha time : ℝ) :
    HasDerivAt (radialScale alpha) alpha time := by
  convert ((hasDerivAt_id time).const_mul alpha).const_add 1 using 1
  funext x
  simp [radialScale]
  simp

theorem rotation_angle_hasDerivAt
    (alpha omega time : ℝ) (nonzero : radialScale alpha time ≠ 0) :
    HasDerivAt (rotationAngle alpha omega)
      (omega / (radialScale alpha time) ^ 2) time := by
  have numerator : HasDerivAt (fun t : ℝ => omega * t) omega time := by
    convert (hasDerivAt_id time).const_mul omega using 1 <;> simp
  have quotient := numerator.div (radial_scale_hasDerivAt alpha time) nonzero
  convert quotient using 1
  · rfl
  · dsimp [radialScale]
    congr 1
    ring

theorem rotation_rate_hasDerivAt
    (alpha omega time : ℝ) (nonzero : radialScale alpha time ≠ 0) :
    HasDerivAt (fun t => omega / radialScale alpha t)
      (-(omega * alpha) / radialScale alpha time ^ 2) time := by
  have quotient := (hasDerivAt_const time omega).div
    (radial_scale_hasDerivAt alpha time) nonzero
  convert quotient using 1; ring

/-- On the expanding branch, a nonzero rotation's angular-speed magnitude falls. -/
theorem spherical_angular_speed_decreases
    (alpha omega earlier later : ℝ)
    (expanding : 0 < alpha) (nonzero : omega ≠ 0)
    (ordered : earlier < later) (scale_positive : 0 < radialScale alpha earlier) :
    |omega| / radialScale alpha later ^ 2 <
      |omega| / radialScale alpha earlier ^ 2 := by
  have scale_order : radialScale alpha earlier < radialScale alpha later := by
    dsimp [radialScale]
    nlinarith
  have later_positive : 0 < radialScale alpha later :=
    lt_trans scale_positive scale_order
  have square_order : radialScale alpha earlier ^ 2 <
      radialScale alpha later ^ 2 := by nlinarith
  have abs_positive : 0 < |omega| := abs_pos.mpr nonzero
  apply (div_lt_div_iff₀ (sq_pos_of_pos later_positive)
    (sq_pos_of_pos scale_positive)).2
  nlinarith

/-- Connecting-vector matrix in the equal-shape family. -/
noncomputable def sphericalPosition (alpha omega time : ℝ) : M3 :=
  (radialScale alpha time) • zRotation (rotationAngle alpha omega time)

/-- Its candidate actual velocity, written without a second angle derivative. -/
noncomputable def sphericalVelocity (alpha omega time : ℝ) : M3 :=
  alpha • zRotation (rotationAngle alpha omega time) +
    (omega / radialScale alpha time) •
      (zGenerator * zRotation (rotationAngle alpha omega time))

theorem spherical_position_hasDerivAt
    (alpha omega time : ℝ) (nonzero : radialScale alpha time ≠ 0) :
    HasDerivAt (sphericalPosition alpha omega)
      (sphericalVelocity alpha omega time) time := by
  have angle_derivative := rotation_angle_hasDerivAt alpha omega time nonzero
  have scale_identity : radialScale alpha time *
      (omega / radialScale alpha time ^ 2) =
      omega / radialScale alpha time := by
    field_simp [nonzero]
  apply hasDerivAt_pi.mpr
  intro row
  apply hasDerivAt_pi.mpr
  intro column
  have rotation_entry := (hasDerivAt_pi.mp
    ((hasDerivAt_pi.mp
      (z_rotation_hasDerivAt (rotationAngle alpha omega time))) row)) column
  have entry_derivative := (radial_scale_hasDerivAt alpha time).mul
    (rotation_entry.comp time angle_derivative)
  convert entry_derivative using 1
  · funext t
    simp [sphericalPosition, Matrix.smul_apply, smul_eq_mul,
      Function.comp_apply, Pi.mul_apply]
  · simp only [sphericalVelocity, Matrix.add_apply, Matrix.smul_apply,
      Function.comp_apply]
    rw [← scale_identity]
    ring

/-- The distance history is independent of the rotation rate. -/
theorem spherical_gram (alpha omega time : ℝ) :
    (sphericalPosition alpha omega time).transpose *
      sphericalPosition alpha omega time =
        (radialScale alpha time ^ 2) • (1 : M3) := by
  simp only [sphericalPosition, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  rw [z_rotation_orthogonal]
  congr 1
  ring

/-- The fixed skew record stated in the manuscript. -/
def sphericalSkew (omega : ℝ) : M3 := (2 * omega) • zGenerator

/-- The diagonal tide stated in the manuscript. -/
noncomputable def sphericalTide (alpha omega time : ℝ) : M3 :=
  (omega ^ 2 / radialScale alpha time ^ 4) • zPlane

theorem spherical_skew_record
    (alpha omega time : ℝ) (nonzero : radialScale alpha time ≠ 0) :
    relativeMotionPairing (sphericalPosition alpha omega time)
      (sphericalVelocity alpha omega time) = sphericalSkew omega := by
  let scale := radialScale alpha time
  let rotation := zRotation (rotationAngle alpha omega time)
  have ortho : rotation.transpose * rotation = 1 :=
    z_rotation_orthogonal _
  have generator : rotation.transpose * (zGenerator * rotation) =
      zGenerator := by
    rw [← Matrix.mul_assoc, z_rotation_preserves_generator]
  have coefficient : omega / radialScale alpha time *
      radialScale alpha time = omega := by
    field_simp [nonzero]
  have first : (sphericalPosition alpha omega time).transpose *
      sphericalVelocity alpha omega time =
      (scale * alpha) • (1 : M3) + omega • zGenerator := by
    simp only [sphericalPosition, sphericalVelocity,
      Matrix.transpose_smul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    rw [ortho, generator, coefficient]
    simp [scale, mul_comm]
  have second : (sphericalVelocity alpha omega time).transpose *
      sphericalPosition alpha omega time =
      (scale * alpha) • (1 : M3) - omega • zGenerator := by
    calc
      _ = ((sphericalPosition alpha omega time).transpose *
          sphericalVelocity alpha omega time).transpose := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = ((scale * alpha) • (1 : M3) + omega • zGenerator).transpose :=
        congrArg Matrix.transpose first
      _ = _ := by
        simp only [Matrix.transpose_add, Matrix.transpose_smul,
          Matrix.transpose_one, z_generator_transpose, smul_neg]
        abel
  simp only [relativeMotionPairing, first, second, sphericalSkew]
  module

/-- The angular acceleration cancels the radial-angular cross term;
the remaining rotation square is the stated diagonal tide. -/
theorem spherical_acceleration_algebra
    (alpha omega time : ℝ) :
    (alpha * (omega / radialScale alpha time ^ 2)) •
        (zGenerator * zRotation (rotationAngle alpha omega time)) +
      (-(omega * alpha) / radialScale alpha time ^ 2) •
        (zGenerator * zRotation (rotationAngle alpha omega time)) +
      ((omega / radialScale alpha time) *
          (omega / radialScale alpha time ^ 2)) •
        (zGenerator * zGenerator *
          zRotation (rotationAngle alpha omega time)) =
      -(sphericalTide alpha omega time * sphericalPosition alpha omega time) := by
  let scale := radialScale alpha time
  let rotation := zRotation (rotationAngle alpha omega time)
  have cancel : alpha * (omega / scale ^ 2) +
      (-(omega * alpha) / scale ^ 2) = 0 := by ring
  have coefficient : (omega / scale) * (omega / scale ^ 2) =
      omega ^ 2 / scale ^ 3 := by
    field_simp
  have tide_coefficient : (omega ^ 2 / scale ^ 4) * scale =
      omega ^ 2 / scale ^ 3 := by
    field_simp
  have generator_square : zGenerator * zGenerator * rotation =
      -(zPlane * rotation) := by rw [z_generator_square, Matrix.neg_mul]
  calc
    _ = (alpha * (omega / scale ^ 2) +
          (-(omega * alpha) / scale ^ 2)) • (zGenerator * rotation) -
        ((omega / scale) * (omega / scale ^ 2)) •
          (zPlane * rotation) := by
      rw [generator_square]
      module
    _ = -((omega ^ 2 / scale ^ 3) • (zPlane * rotation)) := by
      rw [cancel, coefficient]
      simp
    _ = _ := by
      simp only [sphericalTide, sphericalPosition, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul]
      rw [mul_comm (radialScale alpha time)
        (omega ^ 2 / radialScale alpha time ^ 4)]
      rw [tide_coefficient]

/-- The actual velocity differentiates to the Jacobi acceleration
for the displayed symmetric diagonal tide. -/
theorem spherical_velocity_hasDerivAt
    (alpha omega time : ℝ) (nonzero : radialScale alpha time ≠ 0) :
    HasDerivAt (sphericalVelocity alpha omega)
      (-(sphericalTide alpha omega time * sphericalPosition alpha omega time))
      time := by
  have angle_derivative := rotation_angle_hasDerivAt alpha omega time nonzero
  have rate_derivative := rotation_rate_hasDerivAt alpha omega time nonzero
  apply hasDerivAt_pi.mpr
  intro row
  apply hasDerivAt_pi.mpr
  intro column
  have rotation_entry := (hasDerivAt_pi.mp
    ((hasDerivAt_pi.mp
      (z_rotation_hasDerivAt (rotationAngle alpha omega time))) row)) column
  have generator_entry := (hasDerivAt_pi.mp
    ((hasDerivAt_pi.mp
      (z_generator_rotation_hasDerivAt
        (rotationAngle alpha omega time))) row)) column
  have rotation_time := rotation_entry.comp time angle_derivative
  have generator_time := generator_entry.comp time angle_derivative
  have derivative_entry := (rotation_time.const_mul alpha).add
    (rate_derivative.mul generator_time)
  convert derivative_entry using 1
  · funext t
    simp [sphericalVelocity, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Function.comp_apply]
  · have algebra := congrArg (fun matrix : M3 => matrix row column)
      (spherical_acceleration_algebra alpha omega time)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at algebra
    simpa only [Function.comp_apply, mul_assoc, add_assoc,
      mul_comm, mul_left_comm] using algebra.symm

theorem z_plane_symmetric : zPlane.transpose = zPlane := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [zPlane]

theorem spherical_tide_symmetric (alpha omega time : ℝ) :
    (sphericalTide alpha omega time).transpose =
      sphericalTide alpha omega time := by
  simp [sphericalTide, Matrix.transpose_smul, z_plane_symmetric]

/-- The source's explicit family solves the Jacobi equation and has
the displayed Gram, constant skew record and symmetric diagonal tide. -/
theorem spherical_family_jacobi
    (alpha omega time : ℝ) (positive : 0 < radialScale alpha time) :
    HasDerivAt (sphericalPosition alpha omega)
      (sphericalVelocity alpha omega time) time ∧
    HasDerivAt (sphericalVelocity alpha omega)
      (-(sphericalTide alpha omega time *
        sphericalPosition alpha omega time)) time ∧
    (sphericalPosition alpha omega time).transpose *
      sphericalPosition alpha omega time =
        (radialScale alpha time ^ 2) • (1 : M3) ∧
    relativeMotionPairing (sphericalPosition alpha omega time)
      (sphericalVelocity alpha omega time) = sphericalSkew omega ∧
    (sphericalTide alpha omega time).transpose =
      sphericalTide alpha omega time := by
  have nonzero := ne_of_gt positive
  exact ⟨spherical_position_hasDerivAt alpha omega time nonzero,
    spherical_velocity_hasDerivAt alpha omega time nonzero,
    spherical_gram alpha omega time,
    spherical_skew_record alpha omega time nonzero,
    spherical_tide_symmetric alpha omega time⟩

theorem spherical_tide_trace (alpha omega time : ℝ) :
    Matrix.trace (sphericalTide alpha omega time) =
      2 * omega ^ 2 / radialScale alpha time ^ 4 := by
  simp [sphericalTide, Matrix.trace,
    Matrix.diag, zPlane, Fin.sum_univ_succ, smul_eq_mul]
  ring

/-- Reversing the source family's rotation changes its skew record's sign. -/
theorem spherical_skew_reversed (omega : ℝ) :
    sphericalSkew (-omega) = -sphericalSkew omega := by
  ext i j
  simp [sphericalSkew, Matrix.smul_apply, smul_eq_mul]

/-- The two rotation directions have the same actual tidal matrix. -/
theorem spherical_tide_reversed (alpha omega time : ℝ) :
    sphericalTide alpha (-omega) time = sphericalTide alpha omega time := by
  simp [sphericalTide]

theorem spherical_skew_reversal_distinct (omega : ℝ) (nonzero : omega ≠ 0) :
    sphericalSkew (-omega) ≠ sphericalSkew omega := by
  intro equal
  have entry := congrArg (fun matrix : M3 => matrix 0 1) equal
  have : omega = 0 := by
    norm_num [sphericalSkew, zGenerator, Matrix.smul_apply] at entry
    linarith
  exact nonzero this

/-- The common Gram history and its first two derivatives, as displayed
immediately before the numbered proposition. -/
def sphericalGram (alpha time : ℝ) : M3 :=
  (radialScale alpha time ^ 2) • 1

def sphericalGramFirst (alpha time : ℝ) : M3 :=
  (2 * alpha * radialScale alpha time) • 1

def sphericalGramSecond (alpha : ℝ) : M3 :=
  (2 * alpha ^ 2) • 1

theorem spherical_gram_identity (alpha omega time : ℝ) :
    (sphericalPosition alpha omega time).transpose *
      sphericalPosition alpha omega time = sphericalGram alpha time :=
  spherical_gram alpha omega time

theorem spherical_gram_hasDerivAt (alpha time : ℝ) :
    HasDerivAt (sphericalGram alpha) (sphericalGramFirst alpha time) time := by
  have scalar_derivative : HasDerivAt
      (fun t => radialScale alpha t ^ 2)
      (2 * alpha * radialScale alpha time) time := by
    convert (radial_scale_hasDerivAt alpha time).pow 2 using 1; ring
  apply hasDerivAt_pi.mpr
  intro row
  apply hasDerivAt_pi.mpr
  intro column
  have entry := scalar_derivative.mul_const ((1 : M3) row column)
  convert entry using 1
  · funext t
    simp [sphericalGram, Matrix.smul_apply, smul_eq_mul]
  · simp [sphericalGramFirst, Matrix.smul_apply, smul_eq_mul]

theorem spherical_gram_first_hasDerivAt (alpha time : ℝ) :
    HasDerivAt (sphericalGramFirst alpha)
      (sphericalGramSecond alpha) time := by
  have scalar_derivative : HasDerivAt
      (fun t => 2 * alpha * radialScale alpha t)
      (2 * alpha ^ 2) time := by
    convert (radial_scale_hasDerivAt alpha time).const_mul (2 * alpha)
      using 1; ring
  apply hasDerivAt_pi.mpr
  intro row
  apply hasDerivAt_pi.mpr
  intro column
  have entry := scalar_derivative.mul_const ((1 : M3) row column)
  convert entry using 1
  · funext t
    simp [sphericalGramFirst, Matrix.smul_apply, smul_eq_mul]
  · simp [sphericalGramSecond, Matrix.smul_apply, smul_eq_mul]

theorem spherical_gram_entry_deriv
    (alpha time : ℝ) (row column : Fin 3) :
    deriv (fun t => sphericalGram alpha t row column) time =
      sphericalGramFirst alpha time row column :=
  ((hasDerivAt_pi.mp
    ((hasDerivAt_pi.mp (spherical_gram_hasDerivAt alpha time)) row)) column).deriv

theorem spherical_gram_entry_second_deriv
    (alpha time : ℝ) (row column : Fin 3) :
    deriv (fun t => sphericalGramFirst alpha t row column) time =
      sphericalGramSecond alpha row column :=
  ((hasDerivAt_pi.mp
    ((hasDerivAt_pi.mp (spherical_gram_first_hasDerivAt alpha time)) row)) column).deriv

theorem spherical_gram_positive
    (alpha time : ℝ) (positive : 0 < radialScale alpha time) :
    (sphericalGram alpha time).PosDef := by
  exact Matrix.PosDef.smul Matrix.PosDef.one (pow_pos positive 2)

theorem spherical_tide_continuousAt
    (alpha omega time : ℝ) (positive : 0 < radialScale alpha time) :
    ContinuousAt (sphericalTide alpha omega) time := by
  have scale_continuous := (radial_scale_hasDerivAt alpha time).continuousAt
  have coefficient_continuous : ContinuousAt
      (fun t => omega ^ 2 / radialScale alpha t ^ 4) time :=
    continuousAt_const.div (scale_continuous.pow 4)
      (pow_ne_zero 4 (ne_of_gt positive))
  apply continuousAt_pi.mpr
  intro row
  apply continuousAt_pi.mpr
  intro column
  simpa only [sphericalTide, Matrix.smul_apply, smul_eq_mul] using
    coefficient_continuous.mul_const (zPlane row column)

theorem spherical_equal_shape_distinct_trace
    (alpha omega time : ℝ)
    (positive : 0 < radialScale alpha time)
    (nonzero_omega : omega ≠ 0) :
    (sphericalPosition alpha omega time).transpose *
        sphericalPosition alpha omega time =
      (sphericalPosition alpha 0 time).transpose *
        sphericalPosition alpha 0 time ∧
    Matrix.trace (sphericalTide alpha 0 time) = 0 ∧
    0 < Matrix.trace (sphericalTide alpha omega time) := by
  constructor
  · rw [spherical_gram_identity, spherical_gram_identity]
  constructor
  · simp [spherical_tide_trace]
  · rw [spherical_tide_trace]
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero nonzero_omega))
      (pow_pos positive _)

end Continuance.TidalReconstruction
