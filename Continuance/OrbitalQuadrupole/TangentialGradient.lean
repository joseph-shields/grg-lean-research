import Continuance.OrbitalQuadrupole.Readout

/-!
# PUB06 tangential gradient of the quadrupole form

For a unit normal and a tangent direction, the directional slope of nᵀQn is
twice the pairing with the normalized plane-turn vector. The limit is taken
through nonzero real increments and uses the actual symmetric source tensor.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix
open Filter
open scoped Topology

def quadraticOnNormal (Q : Tensor3) (n : Vector3) : ℝ := n ⬝ᵥ (Q *ᵥ n)

theorem quadratic_path_expansion (Q : Tensor3) (hQ : Q.transpose = Q)
    (n v : Vector3) (t : ℝ) :
    quadraticOnNormal Q (n + t • v) =
      quadraticOnNormal Q n + 2 * t * (v ⬝ᵥ (Q *ᵥ n)) +
        t ^ 2 * quadraticOnNormal Q v := by
  have hcomm : n ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (Q *ᵥ n) :=
    (show Q.IsSymm from hQ).dotProduct_mulVec_comm
  simp only [quadraticOnNormal, Matrix.mulVec_add, Matrix.mulVec_smul,
    add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  rw [hcomm]
  ring

theorem tangent_plane_pairing (Q : Tensor3) (n v : Vector3)
    (hv : n ⬝ᵥ v = 0) :
    v ⬝ᵥ planeReadout Q n = v ⬝ᵥ (Q *ᵥ n) := by
  simp [planeReadout, planeProjection, dotProduct_sub, dotProduct_smul,
    dotProduct_comm v n, hv]

theorem quadratic_tangent_slope (Q : Tensor3) (hQ : Q.transpose = Q)
    (n v : Vector3) (hv : n ⬝ᵥ v = 0) (t : ℝ) (ht : t ≠ 0) :
    (quadraticOnNormal Q (n + t • v) - quadraticOnNormal Q n) / t =
      2 * (v ⬝ᵥ planeReadout Q n) + t * quadraticOnNormal Q v := by
  rw [quadratic_path_expansion Q hQ n v t,
    tangent_plane_pairing Q n v hv]
  field_simp [ht]
  ring

theorem plane_readout_half_tangent_gradient (Q : Tensor3)
    (hQ : Q.transpose = Q) (n v : Vector3)
    (_hnunit : n ⬝ᵥ n = 1) (hv : n ⬝ᵥ v = 0) :
    Tendsto
      (fun t : ℝ =>
        (quadraticOnNormal Q (n + t • v) - quadraticOnNormal Q n) / t)
      (𝓝[≠] (0 : ℝ)) (𝓝 (2 * (v ⬝ᵥ planeReadout Q n))) := by
  have hid : Tendsto (fun t : ℝ => t) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto
      (fun t : ℝ => 2 * (v ⬝ᵥ planeReadout Q n) +
        t * quadraticOnNormal Q v)
      (𝓝[≠] (0 : ℝ)) (𝓝 (2 * (v ⬝ᵥ planeReadout Q n))) := by
    convert tendsto_const_nhds.add (hid.mul tendsto_const_nhds) using 1
    simp
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := by simpa using ht
  exact (quadratic_tangent_slope Q hQ n v hv t ht0).symm

end Continuance.OrbitalQuadrupole
