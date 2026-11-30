import Continuance.SourcePairFiltering.GreenSphereRotation01
import Mathlib.Tactic

/-!
# PUB04: all three physical coordinate rotation paths

A coordinate permutation conjugates the checked 01 cosine/sine path into the
02 and 12 paths. One shared proof transports the derivatives, continuity and
compact-parameter bounds. The three resulting second variations vanish for
the actual Haar-derived sphere measure and every smooth compact spatial test.
-/

namespace Continuance.SourcePairFiltering
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S3 := Metric.sphere (0 : E3) 1
noncomputable def greenCoordinatePerm (e : Equiv.Perm (Fin 3)) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
noncomputable def greenRotationBy (P : E3 ≃ₗᵢ[ℝ] E3) (t : ℝ) : E3 ≃ₗᵢ[ℝ] E3 :=
  P.symm.trans ((greenRotation01 t).trans P)
noncomputable def greenSkewBy (P : E3 ≃ₗᵢ[ℝ] E3) (x : E3) : E3 :=
  P (greenSkew01 (P.symm x))
theorem green_rotationBy_zero (P : E3 ≃ₗᵢ[ℝ] E3) (x : E3) : greenRotationBy P 0 x = x := by
  simp [greenRotationBy, green_rotation01_zero]
theorem green_rotationBy_deriv (P : E3 ≃ₗᵢ[ℝ] E3) (x : E3) (u : ℝ) :
    HasDerivAt (fun t : ℝ => greenRotationBy P t x)
      (greenSkewBy P (greenRotationBy P u x)) u := by
  have h := (P.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    (x := greenRotation01 u (P.symm x))).comp_hasDerivAt u
      (green_rotation01_hasDerivAt (P.symm x) u)
  convert h using 1
  · funext t; simp [greenRotationBy]
  · simp [greenSkewBy, greenRotationBy]
private theorem green_rotationBy_skew (P : E3 ≃ₗᵢ[ℝ] E3) (t : ℝ) (x : E3) :
    greenSkewBy P (greenRotationBy P t x) = P (greenSkew01 (greenRotation01 t (P.symm x))) := by
  simp [greenSkewBy, greenRotationBy]
theorem green_rotationBy_accel (P : E3 ≃ₗᵢ[ℝ] E3) (x : E3) (u : ℝ) :
    HasDerivAt (fun t : ℝ => greenSkewBy P (greenRotationBy P t x))
      (greenSkewBy P (greenSkewBy P (greenRotationBy P u x))) u := by
  have h := (P.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    (x := greenSkew01 (greenRotation01 u (P.symm x)))).comp_hasDerivAt u
      (green_rotation01_accel_hasDerivAt (P.symm x) u)
  convert h using 1
  · funext t; simp [green_rotationBy_skew]
  · simp [greenSkewBy, greenRotationBy]

theorem green_skewBy_continuous (P : E3 ≃ₗᵢ[ℝ] E3) : Continuous (greenSkewBy P) := by
  exact P.continuous.comp (green_skew01_continuous.comp P.symm.continuous)
theorem green_skewBy_norm_le (P : E3 ≃ₗᵢ[ℝ] E3) (x : E3) :
    ‖greenSkewBy P x‖ ≤ ‖x‖ := by
  simpa [greenSkewBy] using green_skew01_norm_le (P.symm x)

theorem green_rotationBy_velocity_continuous (P : E3 ≃ₗᵢ[ℝ] E3) (t : ℝ) :
    Continuous (fun n : S3 => greenSkewBy P (greenRotationBy P t n.1)) :=
  (green_skewBy_continuous P).comp
    ((greenRotationBy P t).continuous.comp continuous_subtype_val)
theorem green_rotationBy_accel_continuous (P : E3 ≃ₗᵢ[ℝ] E3) (t : ℝ) :
    Continuous (fun n : S3 => greenSkewBy P (greenSkewBy P (greenRotationBy P t n.1))) :=
  (green_skewBy_continuous P).comp (green_rotationBy_velocity_continuous P t)
theorem green_rotationBy_bound (P : E3 ≃ₗᵢ[ℝ] E3) (t : ℝ) (n : S3) :
    ‖greenSkewBy P (greenRotationBy P t n.1)‖ ≤ 1 ∧
      ‖greenSkewBy P (greenSkewBy P (greenRotationBy P t n.1))‖ ≤ 1 := by
  have hunit : ‖greenRotationBy P t n.1‖ = 1 := by
    rw [(greenRotationBy P t).norm_map]
    exact mem_sphere_zero_iff_norm.mp n.2
  constructor
  · exact (green_skewBy_norm_le P _).trans_eq hunit
  · exact (green_skewBy_norm_le P _).trans
      ((green_skewBy_norm_le P _).trans_eq hunit)
private def greenPerm02 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
private def greenPerm12 : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans (Equiv.swap 0 1)
private noncomputable def greenP02 : E3 ≃ₗᵢ[ℝ] E3 := greenCoordinatePerm greenPerm02
private noncomputable def greenP12 : E3 ≃ₗᵢ[ℝ] E3 := greenCoordinatePerm greenPerm12
private theorem green_skewBy_02 (x : E3) : greenSkewBy greenP02 x = greenSkew02 x := by
  ext i
  fin_cases i <;> simp [greenSkewBy, greenP02, greenCoordinatePerm, greenPerm02,
    greenSkew01, greenSkew02, Equiv.piCongrLeft', Equiv.swap_apply_def]
private theorem green_skewBy_12 (x : E3) : greenSkewBy greenP12 x = greenSkew12 x := by
  ext i
  fin_cases i <;> simp [greenSkewBy, greenP12, greenCoordinatePerm, greenPerm12,
    greenSkew01, greenSkew12, Equiv.piCongrLeft', Equiv.swap_apply_def]

theorem green_skew02_continuous : Continuous greenSkew02 := by
  convert green_skewBy_continuous greenP02 using 1
  funext x
  exact (green_skewBy_02 x).symm

theorem green_skew12_continuous : Continuous greenSkew12 := by
  convert green_skewBy_continuous greenP12 using 1
  funext x
  exact (green_skewBy_12 x).symm
theorem green_rotation01_joint_continuous :
    Continuous (fun p : ℝ × E3 => greenRotation01 p.1 p.2) := by
  have hfun : (fun p : ℝ × E3 => greenRotation01 p.1 p.2) =
      (fun p => (Real.cos p.1 * p.2 0 - Real.sin p.1 * p.2 1) • greenBasis0 +
        (Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1) • greenBasis1 +
        (p.2 2) • greenBasis2) := by
    funext p
    ext i
    fin_cases i <;> simp [greenRotation01, greenRotation01Isometry,
      greenRotation01Linear, greenBasis0, greenBasis1, greenBasis2]
  rw [hfun]
  fun_prop
theorem green_rotationBy_joint_continuous (P : E3 ≃ₗᵢ[ℝ] E3) :
    Continuous (fun p : ℝ × S3 => greenRotationBy P p.1 p.2.1) := by
  have harg : Continuous (fun p : ℝ × S3 => (p.1, P.symm p.2.1)) := by
    fun_prop
  have hc := P.continuous.comp (green_rotation01_joint_continuous.comp harg)
  convert hc using 1
  funext p
  rfl
theorem green_rotationBy_first_bound (P : E3 ≃ₗᵢ[ℝ] E3)
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤) (r t : ℝ) :
    ∃ C : ℝ, ∀ u ∈ Set.Icc (t - 1) (t + 1), ∀ n : S3,
      ‖(fderiv ℝ φ (r • greenRotationBy P u n.1))
        (r • greenSkewBy P (greenRotationBy P u n.1))‖ ≤ C := by
  let h : ℝ × S3 → ℝ := fun p =>
    (fderiv ℝ φ (r • greenRotationBy P p.1 p.2.1))
      (r • greenSkewBy P (greenRotationBy P p.1 p.2.1))
  have hc : Continuous h := by
    exact (((φ.contDiff.continuous_fderiv (by simp)).comp
      ((green_rotationBy_joint_continuous P).const_smul r)).clm_apply
      (((green_skewBy_continuous P).comp
        (green_rotationBy_joint_continuous P)).const_smul r))
  let K : Set (ℝ × S3) := Set.Icc (t - 1) (t + 1) ×ˢ Set.univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le (s := h '' K)).mp
    ((hK.image hc).isBounded)
  refine ⟨C, ?_⟩
  intro u hu n
  exact hC (h (u,n)) ⟨(u,n), ⟨hu, Set.mem_univ n⟩, rfl⟩
theorem green_rotationBy_second_bound (P : E3 ≃ₗᵢ[ℝ] E3)
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤) (r t : ℝ) :
    ∃ C : ℝ, ∀ u ∈ Set.Icc (t - 1) (t + 1), ∀ n : S3,
      ‖((greenSpatialHessian φ (r • greenRotationBy P u n.1))
          (r • greenSkewBy P (greenRotationBy P u n.1)))
          (r • greenSkewBy P (greenRotationBy P u n.1)) +
        (fderiv ℝ φ (r • greenRotationBy P u n.1))
          (r • greenSkewBy P (greenSkewBy P (greenRotationBy P u n.1)))‖ ≤ C := by
  let h : ℝ × S3 → ℝ := fun p =>
    ((greenSpatialHessian φ (r • greenRotationBy P p.1 p.2.1))
        (r • greenSkewBy P (greenRotationBy P p.1 p.2.1)))
        (r • greenSkewBy P (greenRotationBy P p.1 p.2.1)) +
      (fderiv ℝ φ (r • greenRotationBy P p.1 p.2.1))
        (r • greenSkewBy P (greenSkewBy P (greenRotationBy P p.1 p.2.1)))
  have hp := green_rotationBy_joint_continuous P
  have hv := (green_skewBy_continuous P).comp hp
  have ha := (green_skewBy_continuous P).comp hv
  have hc : Continuous h := by
    apply Continuous.add
    · exact (((green_test_hessian_continuous φ).comp (hp.const_smul r)).clm_apply
        (hv.const_smul r)).clm_apply (hv.const_smul r)
    · exact (((φ.contDiff.continuous_fderiv (by simp)).comp (hp.const_smul r)).clm_apply
        (ha.const_smul r))
  let K : Set (ℝ × S3) := Set.Icc (t - 1) (t + 1) ×ˢ Set.univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le (s := h '' K)).mp
    ((hK.image hc).isBounded)
  refine ⟨C, ?_⟩
  intro u hu n
  exact hC (h (u,n)) ⟨(u,n), ⟨hu, Set.mem_univ n⟩, rfl⟩
theorem green_rotationBy_second_variation_zero (P : E3 ≃ₗᵢ[ℝ] E3)
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤) (r : ℝ) :
    (∫ n : S3,
      ((greenSpatialHessian φ (r • n.1))
          (r • greenSkewBy P n.1)) (r • greenSkewBy P n.1) +
        (fderiv ℝ φ (r • n.1))
          (r • greenSkewBy P (greenSkewBy P n.1))
      ∂((MeasureTheory.volume : MeasureTheory.Measure E3).toSphere)) = 0 := by
  have h := green_sphere_isometry_path_second_variation_zero
    (greenRotationBy P) φ r 0
    (fun u n => greenSkewBy P (greenRotationBy P u n.1))
    (fun u n => greenSkewBy P (greenSkewBy P (greenRotationBy P u n.1)))
    (fun u n => green_rotationBy_deriv P n.1 u)
    (fun u n => green_rotationBy_accel P n.1 u)
    (green_rotationBy_velocity_continuous P)
    (green_rotationBy_accel_continuous P)
    (green_rotationBy_first_bound P φ r)
    (green_rotationBy_second_bound P φ r 0)
  simpa only [green_rotationBy_zero] using h
theorem green_sphere_rotation01_variation_zero
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤) (r : ℝ) :
    (∫ n : S3,
      ((greenSpatialHessian φ (r • n.1)) (r • greenSkew01 n.1)) (r • greenSkew01 n.1) +
        (fderiv ℝ φ (r • n.1)) (r • greenSkew01 (greenSkew01 n.1))
      ∂((MeasureTheory.volume : MeasureTheory.Measure E3).toSphere)) = 0 := by
  have hid (x : E3) : greenSkewBy (LinearIsometryEquiv.refl ℝ E3) x = greenSkew01 x := by
    rfl
  simpa only [hid] using
    green_rotationBy_second_variation_zero (LinearIsometryEquiv.refl ℝ E3) φ r

theorem green_sphere_rotation02_variation_zero
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤) (r : ℝ) :
    (∫ n : S3,
      ((greenSpatialHessian φ (r • n.1)) (r • greenSkew02 n.1)) (r • greenSkew02 n.1) +
        (fderiv ℝ φ (r • n.1)) (r • greenSkew02 (greenSkew02 n.1))
      ∂((MeasureTheory.volume : MeasureTheory.Measure E3).toSphere)) = 0 := by
  simpa only [green_skewBy_02] using green_rotationBy_second_variation_zero greenP02 φ r

theorem green_sphere_rotation12_variation_zero
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤) (r : ℝ) :
    (∫ n : S3,
      ((greenSpatialHessian φ (r • n.1)) (r • greenSkew12 n.1)) (r • greenSkew12 n.1) +
        (fderiv ℝ φ (r • n.1)) (r • greenSkew12 (greenSkew12 n.1))
      ∂((MeasureTheory.volume : MeasureTheory.Measure E3).toSphere)) = 0 := by
  simpa only [green_skewBy_12] using green_rotationBy_second_variation_zero greenP12 φ r
end Continuance.SourcePairFiltering
