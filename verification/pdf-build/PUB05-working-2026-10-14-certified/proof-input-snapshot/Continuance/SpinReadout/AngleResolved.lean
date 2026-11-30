import Continuance.SpinReadout.SwapExponential
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# PUB05 Lemma 4.1: angle-resolved hidden correlation directions

The source first computes a rotation about the third coordinate axis.
This module checks that calculation and its endpoint cases. The
arbitrary-axis Rodrigues proof is in `GeneralAxis.lean`.
-/

namespace Continuance.SpinReadout

/-- The source's six-entry symmetric correlation matrix, in the
`x,y,z,u,v,w` notation of its proof. -/
def symmetricCorrelation (x y z u v w : ℝ) : Correlation3 :=
  ![![x, y, u], ![y, z, v], ![u, v, w]]

theorem symmetric_correlation_transpose
    (x y z u v w : ℝ) :
    (symmetricCorrelation x y z u v w).transpose =
      symmetricCorrelation x y z u v w := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Active rotation about the third coordinate axis. -/
noncomputable def rotationZ (θ : ℝ) : Correlation3 :=
  ![![Real.cos θ, -Real.sin θ, 0],
    ![Real.sin θ, Real.cos θ, 0],
    ![0, 0, 1]]

/-- The three components printed in the manuscript's coordinate
proof, with its orientation convention. -/
theorem rotation_z_oriented_components
    (θ x y z u v w : ℝ) :
    orientedCorrelation
      (rotationZ θ * symmetricCorrelation x y z u v w) =
        ![(-Real.sin θ * u + (1 - Real.cos θ) * v) / 2,
          ((Real.cos θ - 1) * u - Real.sin θ * v) / 2,
          Real.sin θ * (x + z) / 2] := by
  funext i
  fin_cases i <;>
    simp only [orientedCorrelation, Matrix.mul_apply, Fin.sum_univ_three] <;>
    simp [rotationZ, symmetricCorrelation] <;>
    ring

/-- Squared Euclidean length of a real three-component record. -/
def squaredLength3 (v : Bloch3) : ℝ :=
  ∑ i : Fin 3, (v i) ^ 2

theorem rotation_z_angle_identity
    (θ x y z u v w : ℝ) :
    squaredLength3
      (orientedCorrelation
        (rotationZ θ * symmetricCorrelation x y z u v w)) =
      ((1 - Real.cos θ) / 2) * (u ^ 2 + v ^ 2) +
        ((Real.sin θ) ^ 2 / 4) * (x + z) ^ 2 := by
  rw [rotation_z_oriented_components]
  simp [squaredLength3, Fin.sum_univ_three]
  have hcoef : (Real.sin θ) ^ 2 + (1 - Real.cos θ) ^ 2 =
      2 * (1 - Real.cos θ) := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  calc
    _ = (((Real.sin θ) ^ 2 + (1 - Real.cos θ) ^ 2) / 4) *
          (u ^ 2 + v ^ 2) +
        ((Real.sin θ) ^ 2 / 4) * (x + z) ^ 2 := by ring
    _ = _ := by rw [hcoef]; ring

/-- Away from the endpoint angles, a third-axis rotation hides exactly
the matrices whose third-axis mixed entries and plane trace vanish. -/
theorem rotation_z_hidden_iff_of_sin_ne_zero
    (θ x y z u v w : ℝ) (hsin : Real.sin θ ≠ 0) :
    orientedCorrelation
      (rotationZ θ * symmetricCorrelation x y z u v w) = 0 ↔
      u = 0 ∧ v = 0 ∧ x + z = 0 := by
  have hs : 0 < (Real.sin θ) ^ 2 := sq_pos_of_ne_zero hsin
  have hc : 0 < (1 - Real.cos θ) / 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ,
      sq_nonneg (1 + Real.cos θ)]
  constructor
  · intro h
    have hn : ((1 - Real.cos θ) / 2) * (u ^ 2 + v ^ 2) +
        ((Real.sin θ) ^ 2 / 4) * (x + z) ^ 2 = 0 := by
      calc
        _ = squaredLength3
              (orientedCorrelation
                (rotationZ θ * symmetricCorrelation x y z u v w)) :=
            (rotation_z_angle_identity θ x y z u v w).symm
        _ = 0 := by simp [h, squaredLength3]
    have h1 : 0 ≤ u ^ 2 + v ^ 2 := by positivity
    have h2 : 0 ≤ (x + z) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ ((Real.sin θ) ^ 2 / 4) * (x + z) ^ 2 := by positivity
    have hfirst : ((1 - Real.cos θ) / 2) * (u ^ 2 + v ^ 2) = 0 := by
      have hfirst_nonneg : 0 ≤ ((1 - Real.cos θ) / 2) * (u ^ 2 + v ^ 2) :=
        mul_nonneg (le_of_lt hc) h1
      linarith
    have huv : u ^ 2 + v ^ 2 = 0 :=
      (mul_eq_zero.mp hfirst).resolve_left (ne_of_gt hc)
    have ht : x + z = 0 := by
      have hterm : ((Real.sin θ) ^ 2 / 4) * (x + z) ^ 2 = 0 := by
        rw [huv] at hn
        simpa using hn
      have hsq : (x + z) ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left
        (ne_of_gt (by positivity : 0 < (Real.sin θ) ^ 2 / 4))
      nlinarith
    constructor
    · nlinarith [sq_nonneg v]
    constructor
    · nlinarith [sq_nonneg u]
    · exact ht
  · rintro ⟨rfl, rfl, htrace⟩
    rw [rotation_z_oriented_components]
    simp [htrace]

/-- The identity rotation leaves every symmetric correlation hidden. -/
theorem rotation_z_zero_hidden (x y z u v w : ℝ) :
    orientedCorrelation
      (rotationZ 0 * symmetricCorrelation x y z u v w) = 0 := by
  rw [rotation_z_oriented_components]
  simp

/-- A half-turn only tests the entries mixing the axis and its plane. -/
theorem rotation_z_pi_hidden_iff (x y z u v w : ℝ) :
    orientedCorrelation
      (rotationZ Real.pi * symmetricCorrelation x y z u v w) = 0 ↔
      u = 0 ∧ v = 0 := by
  rw [rotation_z_oriented_components]
  norm_num [Real.sin_pi, Real.cos_pi]
  constructor
  · rintro ⟨hv, hu, _⟩
    exact ⟨hu, hv⟩
  · rintro ⟨hu, hv⟩
    exact ⟨hv, hu, Subsingleton.elim _ _⟩

end Continuance.SpinReadout
