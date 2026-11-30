import Continuance.TidalReconstruction.SphericalFamily
import Mathlib.Tactic

/-!
# PUB03 rotating-camera correction

The camera identity is derived from actual first and second matrix derivatives.
The static-cloud example then separates apparent acceleration from physical tide.
-/

namespace Continuance.TidalReconstruction

private abbrev Square (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- Product rule for real-time paths of finite square matrices. -/
theorem camera_matrix_mul_hasDerivAt {d : ℕ}
    (A B : ℝ → Square d) (A' B' : Square d) (time : ℝ)
    (hA : HasDerivAt A A' time) (hB : HasDerivAt B B' time) :
    HasDerivAt (fun t => A t * B t) (A' * B time + A time * B') time := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hs : HasDerivAt
      (fun t => ∑ k : Fin d, A t i k * B t k j)
      (∑ k : Fin d, (A' i k * B time k j + A time i k * B' k j)) time := by
    convert (HasDerivAt.sum (u := Finset.univ) (fun k _ =>
      ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) k).mul
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp hB k) j)))) using 1
    funext t
    simp only [Finset.sum_apply, Pi.mul_apply]
  convert hs using 1
  · funext t
    simp only [Matrix.mul_apply]
  · simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

/-- Sum rule for real-time paths of finite square matrices. -/
theorem camera_matrix_add_hasDerivAt {d : ℕ}
    (A B : ℝ → Square d) (A' B' : Square d) (time : ℝ)
    (hA : HasDerivAt A A' time) (hB : HasDerivAt B B' time) :
    HasDerivAt (fun t => A t + B t) (A' + B') time := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  convert (hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j).add
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hB i) j) using 1
  · funext t
    rfl
  · simp

theorem camera_matrix_const_hasDerivAt {d : ℕ}
    (matrix : Square d) (time : ℝ) :
    HasDerivAt (fun _ : ℝ => matrix) 0 time := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  simpa using hasDerivAt_const time (matrix i j)

/-- Transposing a matrix path transposes its derivative. -/
theorem camera_matrix_transpose_hasDerivAt {d : ℕ}
    (A : ℝ → Square d) (A' : Square d) (time : ℝ)
    (hA : HasDerivAt A A' time) :
    HasDerivAt (fun t => (A t).transpose) A'.transpose time := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  simpa only [Matrix.transpose_apply] using
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hA j) i)

/-- Coordinate and derivative records in the source's camera formula. -/
def cameraObserved {d : ℕ} (O X : ℝ → Square d) (time : ℝ) : Square d :=
  O time * X time

def cameraAngularVelocity {d : ℕ} (O dO : ℝ → Square d)
    (time : ℝ) : Square d :=
  dO time * (O time).transpose

def cameraAngularAcceleration {d : ℕ} (O dO ddO : ℝ → Square d)
    (time : ℝ) : Square d :=
  ddO time * (O time).transpose + dO time * (dO time).transpose

def cameraObservedVelocity {d : ℕ} (O X dO dX : ℝ → Square d)
    (time : ℝ) : Square d :=
  dO time * X time + O time * dX time

def cameraObservedAcceleration {d : ℕ}
    (O X dO dX ddO ddX : ℝ → Square d)
    (time : ℝ) : Square d :=
  ddO time * X time + 2 • (dO time * dX time) + O time * ddX time

/-- The named camera angular velocity has the printed derivative. -/
theorem camera_angular_velocity_hasDerivAt {d : ℕ}
    (O dO : ℝ → Square d) (ddO : Square d) (time : ℝ)
    (hO : HasDerivAt O (dO time) time)
    (hdO : HasDerivAt dO ddO time) :
    HasDerivAt (cameraAngularVelocity O dO)
      (ddO * (O time).transpose + dO time * (dO time).transpose) time := by
  change HasDerivAt (fun t => dO t * (O t).transpose)
    (ddO * (O time).transpose + dO time * (dO time).transpose) time
  exact camera_matrix_mul_hasDerivAt dO (fun t => (O t).transpose)
    ddO (dO time).transpose time hdO
    (camera_matrix_transpose_hasDerivAt O (dO time) time hO)

/-- The observed velocity really is the first derivative of `Y=OX`. -/
theorem camera_observed_hasDerivAt {d : ℕ}
    (O X dO dX : ℝ → Square d) (time : ℝ)
    (hO : HasDerivAt O (dO time) time)
    (hX : HasDerivAt X (dX time) time) :
    HasDerivAt (cameraObserved O X)
      (cameraObservedVelocity O X dO dX time) time := by
  change HasDerivAt (fun t => O t * X t)
    (dO time * X time + O time * dX time) time
  exact camera_matrix_mul_hasDerivAt O X (dO time) (dX time) time hO hX

/-- The observed acceleration really is the second derivative of `Y=OX`. -/
theorem camera_observed_velocity_hasDerivAt {d : ℕ}
    (O X dO dX ddO ddX : ℝ → Square d) (time : ℝ)
    (hO : HasDerivAt O (dO time) time)
    (hX : HasDerivAt X (dX time) time)
    (hdO : HasDerivAt dO (ddO time) time)
    (hdX : HasDerivAt dX (ddX time) time) :
    HasDerivAt (cameraObservedVelocity O X dO dX)
      (cameraObservedAcceleration O X dO dX ddO ddX time) time := by
  have hleft := camera_matrix_mul_hasDerivAt dO X
    (ddO time) (dX time) time hdO hX
  have hright := camera_matrix_mul_hasDerivAt O dX
    (dO time) (ddX time) time hO hdX
  convert camera_matrix_add_hasDerivAt
    (fun t => dO t * X t) (fun t => O t * dX t)
    (ddO time * X time + dO time * dX time)
    (dO time * dX time + O time * ddX time) time hleft hright using 1
  · funext t
    rfl
  · simp only [cameraObservedAcceleration, two_smul]
    abel

/-- Pure matrix algebra behind the camera correction. -/
theorem rotating_camera_acceleration_algebra {d : ℕ}
    (O X dO dX ddO ddX omega domega : Square d)
    (hfirst : omega * O = dO)
    (hsecond : domega * O + omega * dO = ddO) :
    O * ddX =
      (ddO * X + 2 • (dO * dX) + O * ddX) -
        2 • (omega * (dO * X + O * dX)) +
        (omega * omega - domega) * (O * X) := by
  rw [← hsecond, ← hfirst]
  noncomm_ring

/-- The source camera correction, with all derivatives tied to their paths. -/
theorem rotating_camera_acceleration_identity {d : ℕ}
    (O X dO dX ddO ddX : ℝ → Square d) (time : ℝ)
    (hO : ∀ t, HasDerivAt O (dO t) t)
    (hX : ∀ t, HasDerivAt X (dX t) t)
    (hdO : ∀ t, HasDerivAt dO (ddO t) t)
    (hdX : ∀ t, HasDerivAt dX (ddX t) t)
    (horth : ∀ t, (O t).transpose * O t = 1) :
    HasDerivAt (cameraObserved O X)
      (cameraObservedVelocity O X dO dX time) time ∧
    HasDerivAt (cameraObservedVelocity O X dO dX)
      (cameraObservedAcceleration O X dO dX ddO ddX time) time ∧
    O time * ddX time =
      cameraObservedAcceleration O X dO dX ddO ddX time -
        2 • (cameraAngularVelocity O dO time *
          cameraObservedVelocity O X dO dX time) +
        (cameraAngularVelocity O dO time * cameraAngularVelocity O dO time -
          cameraAngularAcceleration O dO ddO time) *
      cameraObserved O X time := by
  refine ⟨camera_observed_hasDerivAt O X dO dX time (hO time) (hX time),
    camera_observed_velocity_hasDerivAt O X dO dX ddO ddX time
      (hO time) (hX time) (hdO time) (hdX time), ?_⟩
  let omega := cameraAngularVelocity O dO
  let domega := cameraAngularAcceleration O dO ddO
  have homega : ∀ t, HasDerivAt omega (domega t) t := by
    intro t
    exact camera_angular_velocity_hasDerivAt O dO (ddO t) t (hO t) (hdO t)
  have hrotation : ∀ t, omega t * O t = dO t := by
    intro t
    simp [omega, cameraAngularVelocity, Matrix.mul_assoc, horth t]
  have hsecond : domega time * O time + omega time * dO time = ddO time := by
    have hprod := camera_matrix_mul_hasDerivAt omega O
      (domega time) (dO time) time (homega time) (hO time)
    have hsame : HasDerivAt dO
        (domega time * O time + omega time * dO time) time := by
      simpa only [hrotation] using hprod
    ext i j
    exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hsame i) j).unique
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hdO time) i) j)
  have hfirst : omega time * O time = dO time := hrotation time
  change O time * ddX time =
    (ddO time * X time + 2 • (dO time * dX time) + O time * ddX time) -
      2 • (omega time * (dO time * X time + O time * dX time)) +
      (omega time * omega time - domega time) * (O time * X time)
  exact rotating_camera_acceleration_algebra
    (O time) (X time) (dO time) (dX time) (ddO time) (ddX time)
    (omega time) (domega time) hfirst hsecond

private abbrev M3 := Square 3

/-- The paper's rotating camera around a physically static cloud. -/
noncomputable def rotatingCamera (frequency time : ℝ) : M3 :=
  zRotation (frequency * time)

noncomputable def rotatingCameraVelocity (frequency time : ℝ) : M3 :=
  frequency • (zGenerator * rotatingCamera frequency time)

noncomputable def rotatingCameraAcceleration (frequency time : ℝ) : M3 :=
  frequency ^ 2 • ((zGenerator * zGenerator) *
    rotatingCamera frequency time)

/-- Time derivatives of the explicit camera path are genuine derivatives. -/
theorem rotating_camera_hasDerivAt (frequency time : ℝ) :
    HasDerivAt (rotatingCamera frequency)
      (rotatingCameraVelocity frequency time) time := by
  have hangle : HasDerivAt (fun t : ℝ => frequency * t) frequency time := by
    convert (hasDerivAt_id time).const_mul frequency using 1 <;> simp
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hentry := hasDerivAt_pi.mp
    (hasDerivAt_pi.mp (z_rotation_hasDerivAt (frequency * time)) i) j
  convert hentry.comp time hangle using 1
  · funext t
    rfl
  · simp only [rotatingCameraVelocity, rotatingCamera, Matrix.smul_apply,
      smul_eq_mul]
    ring

theorem rotating_camera_velocity_hasDerivAt (frequency time : ℝ) :
    HasDerivAt (rotatingCameraVelocity frequency)
      (rotatingCameraAcceleration frequency time) time := by
  have hangle : HasDerivAt (fun t : ℝ => frequency * t) frequency time := by
    convert (hasDerivAt_id time).const_mul frequency using 1 <;> simp
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hentry := hasDerivAt_pi.mp
    (hasDerivAt_pi.mp
      (z_generator_rotation_hasDerivAt (frequency * time)) i) j
  have hcomp := (hentry.comp time hangle).const_mul frequency
  convert hcomp using 1
  · funext t
    simp [rotatingCameraVelocity, rotatingCamera, Matrix.smul_apply,
      smul_eq_mul]
  · simp only [rotatingCameraAcceleration, rotatingCamera, Matrix.smul_apply,
      smul_eq_mul]
    ring

/-- A square rotation is orthogonal on both sides. -/
theorem rotating_camera_rows_orthogonal (angle : ℝ) :
    zRotation angle * (zRotation angle).transpose = 1 := by
  exact mul_eq_one_comm.mp (z_rotation_orthogonal angle)

theorem rotating_camera_inverse (frequency time : ℝ) :
    (rotatingCamera frequency time)⁻¹ =
      (rotatingCamera frequency time).transpose := by
  exact Matrix.inv_eq_left_inv (z_rotation_orthogonal _)

/-- The naive tidal matrix inferred from the camera's coordinate acceleration. -/
theorem rotating_camera_false_tide (frequency time : ℝ) :
    -(rotatingCameraAcceleration frequency time) *
        (rotatingCamera frequency time).transpose =
      frequency ^ 2 • zPlane := by
  calc
    _ = frequency ^ 2 •
        (zPlane * (rotatingCamera frequency time *
          (rotatingCamera frequency time).transpose)) := by
      simp [rotatingCameraAcceleration, z_generator_square, Matrix.mul_assoc]
    _ = frequency ^ 2 • zPlane := by
      simp [rotatingCamera, rotating_camera_rows_orthogonal]

/-- The displayed diagonal entries of that false tide. -/
theorem rotating_camera_false_tide_entries (frequency time : ℝ) :
    -(rotatingCameraAcceleration frequency time) *
        (rotatingCamera frequency time)⁻¹ =
      !![frequency ^ 2, 0, 0;
         0, frequency ^ 2, 0;
         0, 0, 0] := by
  rw [rotating_camera_inverse, rotating_camera_false_tide]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zPlane, Matrix.smul_apply, smul_eq_mul]

/-- Applying the full correction to the static cloud restores zero acceleration. -/
theorem rotating_camera_static_corrected_zero (frequency time : ℝ) :
    rotatingCameraAcceleration frequency time -
      2 • (cameraAngularVelocity (rotatingCamera frequency)
        (rotatingCameraVelocity frequency) time *
        rotatingCameraVelocity frequency time) +
      (cameraAngularVelocity (rotatingCamera frequency)
          (rotatingCameraVelocity frequency) time *
          cameraAngularVelocity (rotatingCamera frequency)
            (rotatingCameraVelocity frequency) time -
        cameraAngularAcceleration (rotatingCamera frequency)
          (rotatingCameraVelocity frequency)
          (rotatingCameraAcceleration frequency) time) *
        rotatingCamera frequency time = 0 := by
  have h := rotating_camera_acceleration_identity
    (rotatingCamera frequency) (fun _ => (1 : M3))
    (rotatingCameraVelocity frequency) (fun _ => (0 : M3))
    (rotatingCameraAcceleration frequency) (fun _ => (0 : M3))
    time (fun t => rotating_camera_hasDerivAt frequency t)
    (fun t => camera_matrix_const_hasDerivAt 1 t)
    (fun t => rotating_camera_velocity_hasDerivAt frequency t)
    (fun t => camera_matrix_const_hasDerivAt 0 t)
    (fun t => z_rotation_orthogonal (frequency * t))
  simpa only [cameraObservedAcceleration, cameraObservedVelocity,
    cameraObserved, Matrix.mul_one, Matrix.mul_zero,
    Matrix.zero_mul, zero_add, add_zero, smul_zero] using h.2.2.symm

/-- Even the naively inferred skew record is constant in this example. -/
theorem rotating_camera_constant_naive_skew (frequency time : ℝ) :
    relativeMotionPairing (rotatingCamera frequency time)
      (rotatingCameraVelocity frequency time) =
      (2 * frequency) • zGenerator := by
  let R := rotatingCamera frequency time
  have hgen : R.transpose * zGenerator * R = zGenerator :=
    z_rotation_preserves_generator _
  have hleft : R.transpose * (zGenerator * R) = zGenerator := by
    simpa only [Matrix.mul_assoc] using hgen
  have hright : (zGenerator * R).transpose * R = -zGenerator := by
    rw [Matrix.transpose_mul, z_generator_transpose]
    calc
      R.transpose * -zGenerator * R = -(R.transpose * zGenerator * R) := by
        noncomm_ring
      _ = -zGenerator := by rw [hgen]
  change R.transpose * (frequency • (zGenerator * R)) -
    (frequency • (zGenerator * R)).transpose * R =
      (2 * frequency) • zGenerator
  rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
    hleft, hright]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.neg_apply]
  ring

end Continuance.TidalReconstruction
