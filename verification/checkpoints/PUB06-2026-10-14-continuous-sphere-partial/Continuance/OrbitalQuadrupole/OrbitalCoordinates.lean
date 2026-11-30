import Continuance.OrbitalQuadrupole.OrbitalKinematics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# PUB06: intrinsic apsidal rate in orbital-angle coordinates

The standard node/inclination/periapsis frame is differentiated explicitly.
Its intrinsic rotation is omega_dot + cos(inclination) * node_dot.
The identity is algebraic even at endpoint inclinations; interpreting the
separate angles as orbital observations requires the nonsingular chart.
-/

namespace Continuance.OrbitalQuadrupole

open Matrix

noncomputable def nodeDirection (node : ℝ) : Vector3 :=
  ![Real.cos node, Real.sin node, 0]

noncomputable def inclinedPlaneDirection (node inclination : ℝ) : Vector3 :=
  ![-Real.sin node * Real.cos inclination,
    Real.cos node * Real.cos inclination, Real.sin inclination]

noncomputable def periapsisDirection (node inclination periapsis : ℝ) : Vector3 :=
  Real.cos periapsis • nodeDirection node +
    Real.sin periapsis • inclinedPlaneDirection node inclination

noncomputable def transverseDirection (node inclination periapsis : ℝ) : Vector3 :=
  (-Real.sin periapsis) • nodeDirection node +
    Real.cos periapsis • inclinedPlaneDirection node inclination

noncomputable def coordinateNormal (node inclination : ℝ) : Vector3 :=
  ![Real.sin node * Real.sin inclination,
    -Real.cos node * Real.sin inclination, Real.cos inclination]

theorem node_plane_orthonormal (node inclination : ℝ) :
    nodeDirection node ⬝ᵥ nodeDirection node = 1 ∧
    inclinedPlaneDirection node inclination ⬝ᵥ inclinedPlaneDirection node inclination = 1 ∧
    nodeDirection node ⬝ᵥ inclinedPlaneDirection node inclination = 0 := by
  simp [nodeDirection, inclinedPlaneDirection, dotProduct, Fin.sum_univ_three]
  constructor
  · nlinarith [Real.sin_sq_add_cos_sq node]
  constructor
  · linear_combination Real.cos inclination ^ 2 * (Real.sin_sq_add_cos_sq node) +
      Real.sin_sq_add_cos_sq inclination
  · ring

theorem coordinate_directions_orthonormal (node inclination periapsis : ℝ) :
    periapsisDirection node inclination periapsis ⬝ᵥ periapsisDirection node inclination periapsis = 1 ∧
    transverseDirection node inclination periapsis ⬝ᵥ transverseDirection node inclination periapsis = 1 ∧
    periapsisDirection node inclination periapsis ⬝ᵥ transverseDirection node inclination periapsis = 0 := by
  have h := node_plane_orthonormal node inclination
  have hreverse : inclinedPlaneDirection node inclination ⬝ᵥ nodeDirection node = 0 := by
    rw [dotProduct_comm]; exact h.2.2
  simp [periapsisDirection, transverseDirection, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, h.1, h.2.1, h.2.2, hreverse]
  constructor
  · nlinarith [Real.sin_sq_add_cos_sq periapsis]
  constructor
  · nlinarith [Real.sin_sq_add_cos_sq periapsis]
  · ring

theorem coordinate_normal_cross (node inclination periapsis : ℝ) :
    periapsisDirection node inclination periapsis ⨯₃
      transverseDirection node inclination periapsis = coordinateNormal node inclination := by
  have hrot : periapsisDirection node inclination periapsis ⨯₃
      transverseDirection node inclination periapsis =
      nodeDirection node ⨯₃ inclinedPlaneDirection node inclination := by
    have hcross (c s : ℝ) :
        (c • nodeDirection node + s • inclinedPlaneDirection node inclination) ⨯₃
          ((-s) • nodeDirection node + c • inclinedPlaneDirection node inclination) =
        (s ^ 2 + c ^ 2) • (nodeDirection node ⨯₃ inclinedPlaneDirection node inclination) := by
        ext k
        fin_cases k <;>
          simp [cross_apply,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
    rw [periapsisDirection, transverseDirection, hcross, Real.sin_sq_add_cos_sq]
    simp
  rw [hrot]
  ext k
  fin_cases k
  · simp [nodeDirection, inclinedPlaneDirection, coordinateNormal, cross_apply]
  · simp [nodeDirection, inclinedPlaneDirection, coordinateNormal, cross_apply]
  · simp [nodeDirection, inclinedPlaneDirection, coordinateNormal, cross_apply]
    linear_combination Real.cos inclination * (Real.sin_sq_add_cos_sq node)

noncomputable def periapsisNodePartial (node inclination periapsis : ℝ) : Vector3 :=
  ![-Real.sin node * Real.cos periapsis - Real.cos node * Real.sin periapsis * Real.cos inclination,
    Real.cos node * Real.cos periapsis - Real.sin node * Real.sin periapsis * Real.cos inclination, 0]

noncomputable def periapsisInclinationPartial (node inclination periapsis : ℝ) : Vector3 :=
  ![Real.sin node * Real.sin periapsis * Real.sin inclination,
    -Real.cos node * Real.sin periapsis * Real.sin inclination,
    Real.sin periapsis * Real.cos inclination]

noncomputable def periapsisDirectionVelocity (node inclination periapsis
    nodeRate inclinationRate periapsisRate : ℝ) : Vector3 :=
  nodeRate • periapsisNodePartial node inclination periapsis +
    inclinationRate • periapsisInclinationPartial node inclination periapsis +
      periapsisRate • transverseDirection node inclination periapsis

theorem periapsis_direction_hasDerivAt (node inclination periapsis : ℝ → ℝ)
    (nodeRate inclinationRate periapsisRate t : ℝ)
    (hnode : HasDerivAt node nodeRate t)
    (hinc : HasDerivAt inclination inclinationRate t)
    (hper : HasDerivAt periapsis periapsisRate t) :
    HasDerivAt (fun s => periapsisDirection (node s) (inclination s) (periapsis s))
      (periapsisDirectionVelocity (node t) (inclination t) (periapsis t)
        nodeRate inclinationRate periapsisRate) t := by
  have hncos := hnode.cos
  have hnsin := hnode.sin
  have hicos := hinc.cos
  have hisin := hinc.sin
  have hpcos := hper.cos
  have hpsin := hper.sin
  apply hasDerivAt_pi.mpr
  intro k
  fin_cases k
  · convert (hncos.mul hpcos).sub ((hnsin.mul hpsin).mul hicos) using 1
    · funext s
      simp [periapsisDirection, nodeDirection, inclinedPlaneDirection]
      ring
    · simp [periapsisDirectionVelocity, periapsisNodePartial, periapsisInclinationPartial,
        transverseDirection, nodeDirection, inclinedPlaneDirection]
      ring
  · convert (hnsin.mul hpcos).add ((hncos.mul hpsin).mul hicos) using 1
    · funext s
      simp [periapsisDirection, nodeDirection, inclinedPlaneDirection]
      ring
    · simp [periapsisDirectionVelocity, periapsisNodePartial, periapsisInclinationPartial,
        transverseDirection, nodeDirection, inclinedPlaneDirection]
      ring
  · convert hpsin.mul hisin using 1
    · funext s
      simp [periapsisDirection, nodeDirection, inclinedPlaneDirection]
    · simp [periapsisDirectionVelocity, periapsisNodePartial, periapsisInclinationPartial,
        transverseDirection, nodeDirection, inclinedPlaneDirection]
      ring

theorem transverse_node_partial (node inclination periapsis : ℝ) :
    transverseDirection node inclination periapsis ⬝ᵥ
      periapsisNodePartial node inclination periapsis = Real.cos inclination := by
  simp [transverseDirection, nodeDirection, inclinedPlaneDirection,
    periapsisNodePartial, dotProduct, Fin.sum_univ_three]
  linear_combination
    Real.cos inclination * (Real.sin periapsis ^ 2 + Real.cos periapsis ^ 2) *
      (Real.sin_sq_add_cos_sq node) +
    Real.cos inclination * (Real.sin_sq_add_cos_sq periapsis)

theorem transverse_inclination_partial (node inclination periapsis : ℝ) :
    transverseDirection node inclination periapsis ⬝ᵥ
      periapsisInclinationPartial node inclination periapsis = 0 := by
  simp [transverseDirection, nodeDirection, inclinedPlaneDirection,
    periapsisInclinationPartial, dotProduct, Fin.sum_univ_three]
  linear_combination
    (-Real.sin periapsis * Real.cos periapsis * Real.cos inclination * Real.sin inclination) *
      (Real.sin_sq_add_cos_sq node)

/-- The source coordinate formula, including cancellation of inclination
velocity from the intrinsic in-plane rotation. -/
theorem intrinsic_coordinate_rate (node inclination periapsis
    nodeRate inclinationRate periapsisRate : ℝ) :
    coordinateNormal node inclination ⬝ᵥ
      (periapsisDirection node inclination periapsis ⨯₃
        periapsisDirectionVelocity node inclination periapsis
          nodeRate inclinationRate periapsisRate) =
      periapsisRate + Real.cos inclination * nodeRate := by
  have h := coordinate_directions_orthonormal node inclination periapsis
  have hreverse : transverseDirection node inclination periapsis ⬝ᵥ
      periapsisDirection node inclination periapsis = 0 := by
    rw [dotProduct_comm]; exact h.2.2
  rw [← coordinate_normal_cross node inclination periapsis, cross_dot_cross,
    h.1, hreverse]
  simp [periapsisDirectionVelocity, dotProduct_add, dotProduct_smul,
    transverse_node_partial, transverse_inclination_partial, h.2.1]
  ring

/-- Actual differentiable angle histories satisfy both the vector
derivative and the source's intrinsic-coordinate expression. -/
theorem orbital_coordinate_history (node inclination periapsis : ℝ → ℝ)
    (nodeRate inclinationRate periapsisRate t : ℝ)
    (hnode : HasDerivAt node nodeRate t)
    (hinc : HasDerivAt inclination inclinationRate t)
    (hper : HasDerivAt periapsis periapsisRate t) :
    HasDerivAt (fun s => periapsisDirection (node s) (inclination s) (periapsis s))
      (periapsisDirectionVelocity (node t) (inclination t) (periapsis t)
        nodeRate inclinationRate periapsisRate) t ∧
    coordinateNormal (node t) (inclination t) ⬝ᵥ
      (periapsisDirection (node t) (inclination t) (periapsis t) ⨯₃
        periapsisDirectionVelocity (node t) (inclination t) (periapsis t)
          nodeRate inclinationRate periapsisRate) =
      periapsisRate + Real.cos (inclination t) * nodeRate := by
  exact ⟨periapsis_direction_hasDerivAt node inclination periapsis
    nodeRate inclinationRate periapsisRate t hnode hinc hper,
    intrinsic_coordinate_rate (node t) (inclination t) (periapsis t)
      nodeRate inclinationRate periapsisRate⟩

/-- Changing eccentricity magnitude contributes no intrinsic angular rate.
The positive-magnitude condition is the source's periapsis observation domain. -/
theorem coordinate_eccentricity_intrinsic_rate (node inclination periapsis
    nodeRate inclinationRate periapsisRate eccentricity eccentricityRate : ℝ)
    (he : 0 < eccentricity) :
    intrinsicApsidalVelocity (periapsisDirection node inclination periapsis)
      (coordinateNormal node inclination)
      (eccentricityRate • periapsisDirection node inclination periapsis +
        eccentricity • periapsisDirectionVelocity node inclination periapsis
          nodeRate inclinationRate periapsisRate) eccentricity =
      periapsisRate + Real.cos inclination * nodeRate := by
  have h := coordinate_directions_orthonormal node inclination periapsis
  have hreverse : transverseDirection node inclination periapsis ⬝ᵥ
      periapsisDirection node inclination periapsis = 0 := by
    rw [dotProduct_comm]; exact h.2.2
  rw [← coordinate_normal_cross node inclination periapsis,
    intrinsic_apsidal_velocity_eq _ _ _ _ h.1 h.2.2]
  simp [dotProduct_add, dotProduct_smul, hreverse, periapsisDirectionVelocity,
    transverse_node_partial, transverse_inclination_partial, h.2.1]
  field_simp
  ring

end Continuance.OrbitalQuadrupole
