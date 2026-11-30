import Continuance.OrbitalQuadrupole.Readout
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# PUB06: the true-anomaly angular moment

The Kepler time-average change of variables is a separate obligation.
The weighted angular integral below is proved, not numerically sampled.
-/

namespace Continuance.OrbitalQuadrupole

open Matrix MeasureTheory

/-- Radial unit-vector formula in an orthonormal orbital plane. -/
noncomputable def radialDirection (u v : Vector3) (f : ℝ) : Vector3 :=
  Real.cos f • u + Real.sin f • v

/-- An antiderivative of one weighted radial tensor entry. -/
noncomputable def angularMomentPrimitive (A B D e f : ℝ) : ℝ :=
  A * (f / 2 + Real.sin f * Real.cos f / 2 +
    e * (Real.sin f - Real.sin f ^ 3 / 3)) +
  B * (f / 2 - Real.sin f * Real.cos f / 2 + e * Real.sin f ^ 3 / 3) +
  D * (Real.sin f ^ 2 / 2 - e * Real.cos f ^ 3 / 3)

theorem angular_moment_primitive_hasDerivAt (A B D e f : ℝ) :
    HasDerivAt (angularMomentPrimitive A B D e)
      ((1 + e * Real.cos f) *
        (A * Real.cos f ^ 2 + B * Real.sin f ^ 2 +
          D * Real.sin f * Real.cos f)) f := by
  have hid := (hasDerivAt_id f).div_const 2
  have hs := Real.hasDerivAt_sin f
  have hc := Real.hasDerivAt_cos f
  have hsc := (hs.mul hc).div_const 2
  have hsin3 := (hs.pow 3).div_const 3
  have hcos3 := (hc.pow 3).div_const 3
  have h := (((hid.add hsc).add ((hs.sub hsin3).const_mul e)).const_mul A).add
    ((((hid.sub hsc).add (hsin3.const_mul e)).const_mul B).add
      ((((hs.pow 2).div_const 2).sub (hcos3.const_mul e)).const_mul D))
  convert h using 1
  · funext x
    simp [angularMomentPrimitive]
    ring
  · norm_num
    linear_combination (A / 2 + B / 2 + A * e * Real.cos f) *
      (Real.sin_sq_add_cos_sq f)

/-- Every entry has an exact full-turn integral; all eccentric cubic
terms cancel at the endpoints. -/
theorem weighted_radial_angular_moment (u v : Vector3) (e : ℝ) (i j : Fin 3) :
    (∫ f in (0 : ℝ)..(2 * Real.pi),
      (1 + e * Real.cos f) * radialDirection u v f i * radialDirection u v f j) =
      Real.pi * (u i * u j + v i * v j) := by
  have hderiv : ∀ f : ℝ,
      HasDerivAt
        (angularMomentPrimitive (u i * u j) (v i * v j) (u i * v j + v i * u j) e)
        ((1 + e * Real.cos f) * radialDirection u v f i * radialDirection u v f j)
        f := by
    intro f
    convert angular_moment_primitive_hasDerivAt
      (u i * u j) (v i * v j) (u i * v j + v i * u j) e f using 1
    simp [radialDirection, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hcont : Continuous (fun f : ℝ =>
      (1 + e * Real.cos f) * radialDirection u v f i * radialDirection u v f j) := by
    unfold radialDirection
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun f _ => hderiv f) (hcont.intervalIntegrable 0 (2 * Real.pi))]
  simp [angularMomentPrimitive, Real.sin_two_mul, Real.cos_two_mul]
  ring

/-- The source's proposed true-anomaly expression for the time-averaged
radial tensor. Its equality to the physical time average still requires
the Kepler period/Jacobian change of variables. -/
noncomputable def trueAnomalyMoment (u v : Vector3) (a e : ℝ) : Tensor3 :=
  fun i j =>
    (∫ f in (0 : ℝ)..(2 * Real.pi),
      (1 + e * Real.cos f) * radialDirection u v f i * radialDirection u v f j) /
        (2 * Real.pi * a ^ 3 * (1 - e ^ 2) ^ (3 / 2 : ℝ))

/-- Evaluating that integral yields the exact matrix labeled `eq:average` in the source,
under the supplied orbital-frame identity. -/
theorem true_anomaly_moment_entry (u v n : Vector3) (a e : ℝ)
    (hframe : vecMulVec u u + vecMulVec v v = (1 : Tensor3) - vecMulVec n n)
    (i j : Fin 3) :
    trueAnomalyMoment u v a e i j =
      ((if i = j then 1 else 0) - n i * n j) /
        (2 * a ^ 3 * (1 - e ^ 2) ^ (3 / 2 : ℝ)) := by
  have hentry := congrArg (fun M : Tensor3 => M i j) hframe
  have hentry' :
      u i * u j + v i * v j = (if i = j then 1 else 0) - n i * n j := by
    simpa [Matrix.vecMulVec, Matrix.one_apply] using hentry
  unfold trueAnomalyMoment
  rw [weighted_radial_angular_moment, hentry']
  by_cases hd : 2 * a ^ 3 * (1 - e ^ 2) ^ (3 / 2 : ℝ) = 0
  · have hden : 2 * Real.pi * a ^ 3 * (1 - e ^ 2) ^ (3 / 2 : ℝ) = 0 := by
      calc
        _ = Real.pi * (2 * a ^ 3 * (1 - e ^ 2) ^ (3 / 2 : ℝ)) := by ring
        _ = 0 := by rw [hd, mul_zero]
    simp [hd, hden]
  · field_simp

/-- The in-plane radial curve has unit length in an orthonormal frame. -/
theorem radial_direction_unit (u v : Vector3) (f : ℝ)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) :
    radialDirection u v f ⬝ᵥ radialDirection u v f = 1 := by
  have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huv
  simp [radialDirection, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, hu, hv, huv, hvu]
  nlinarith [Real.sin_sq_add_cos_sq f]

/-- Contracting the angular moment with a trace-free tensor yields the
source's averaged quadrupole sign and factor. The displayed frame identity
is supplied here; time normalization is not inferred from this theorem. -/
theorem trace_free_plane_contraction (Q : Tensor3) (u v n : Vector3)
    (htrace : Q.trace = 0)
    (hframe : vecMulVec u u + vecMulVec v v = (1 : Tensor3) - vecMulVec n n) :
    (∑ i : Fin 3, ∑ j : Fin 3, Q i j * (u i * u j + v i * v j)) =
      -apsidalReadout Q n := by
  have hentry (i j : Fin 3) := congrArg (fun M : Tensor3 => M i j) hframe
  have hentry' (i j : Fin 3) :
      u i * u j + v i * v j = (if i = j then 1 else 0) - n i * n j := by
    simpa [Matrix.vecMulVec, Matrix.one_apply] using hentry i j
  simp_rw [hentry']
  simp [apsidalReadout, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.trace_fin_three] at htrace ⊢
  nlinarith [htrace]

end Continuance.OrbitalQuadrupole
