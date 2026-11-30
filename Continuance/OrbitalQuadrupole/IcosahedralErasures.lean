import Continuance.OrbitalQuadrupole.IcosahedralOptimality
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# PUB06 Corollary 5.2: geometry of retained six-axis readings

The six source axes are pairwise equiangular as unoriented lines. This is
an input to the exact erasure-spectrum calculations.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

theorem ico_distinct_axis_dot_sq (i j : Fin 6) (hij : i ≠ j) :
    (icoAxis i ⬝ᵥ icoAxis j)^2 = (1/5:ℝ) := by
  have hs := ico_scalar_moments.1
  have hp := ico_scalar_moments.2.1
  have hd : (icoSmall^2 - icoLarge^2)^2 = (1/5:ℝ) := by
    nlinarith [sq_nonneg (icoSmall^2 + icoLarge^2)]
  fin_cases i <;> fin_cases j <;>
    simp_all [icoAxis, dotProduct, Fin.sum_univ_three] <;>
    nlinarith [sq_nonneg (icoSmall * icoLarge)]

theorem ico_distinct_axis_dot_ne_zero (i j : Fin 6) (hij : i ≠ j) :
    icoAxis i ⬝ᵥ icoAxis j ≠ 0 := by
  intro h
  have hs := ico_distinct_axis_dot_sq i j hij
  rw [h] at hs
  norm_num at hs

private theorem equiangular_three_gram_positive (a b c : ℝ)
    (ha : a^2 = (1/5:ℝ))
    (hb : b^2 = (1/5:ℝ))
    (hc : c^2 = (1/5:ℝ)) :
    1 + 2*a*b*c - a^2 - b^2 - c^2 > 0 := by
  have hprod : (a*b*c)^2 = (1/125:ℝ) := by
    rw [mul_pow, mul_pow, ha, hb, hc]
    norm_num
  have hlower : -(1/5:ℝ) < a*b*c := by
    nlinarith [sq_nonneg (a*b*c + 1/5)]
  nlinarith

private theorem ico_three_gram_det (f : Fin 3 → Fin 6) :
    (Matrix.gram ℝ
      (fun k : Fin 3 => planeVectorEuclideanEquiv (icoAxis (f k)))).det =
      1 + 2 *
        (icoAxis (f 0) ⬝ᵥ icoAxis (f 1)) *
        (icoAxis (f 0) ⬝ᵥ icoAxis (f 2)) *
        (icoAxis (f 1) ⬝ᵥ icoAxis (f 2)) -
        (icoAxis (f 0) ⬝ᵥ icoAxis (f 1))^2 -
        (icoAxis (f 0) ⬝ᵥ icoAxis (f 2))^2 -
        (icoAxis (f 1) ⬝ᵥ icoAxis (f 2))^2 := by
  simp [Matrix.det_fin_three, Matrix.gram,
    planeVectorEuclideanEquiv, EuclideanSpace.inner_eq_star_dotProduct,
    ico_axis_unit, dotProduct_comm]
  ring

theorem ico_three_axes_span (f : Fin 3 → Fin 6)
    (hf : Function.Injective f) :
    Submodule.span ℝ (Set.range (fun k => icoAxis (f k))) = ⊤ := by
  have h01 : f 0 ≠ f 1 := hf.ne (by decide)
  have h02 : f 0 ≠ f 2 := hf.ne (by decide)
  have h12 : f 1 ≠ f 2 := hf.ne (by decide)
  have hdet : 0 <
      (Matrix.gram ℝ
        (fun k : Fin 3 => planeVectorEuclideanEquiv (icoAxis (f k)))).det := by
    rw [ico_three_gram_det]
    exact equiangular_three_gram_positive _ _ _
      (ico_distinct_axis_dot_sq _ _ h01)
      (ico_distinct_axis_dot_sq _ _ h02)
      (ico_distinct_axis_dot_sq _ _ h12)
  have hli_e : LinearIndependent ℝ
      (fun k : Fin 3 => planeVectorEuclideanEquiv (icoAxis (f k))) :=
    Matrix.linearIndependent_of_det_gram_ne_zero (ne_of_gt hdet)
  have hli : LinearIndependent ℝ (fun k : Fin 3 => icoAxis (f k)) :=
    LinearIndependent.of_comp planeVectorEuclideanEquiv.toLinearMap hli_e
  exact hli.span_eq_top_of_card_eq_finrank (by simp [Vector3])

/-- Any three distinct retained source axes determine every STF tensor
from their actual tangent plane readings. -/
theorem ico_three_distinct_planes_recover (f : Fin 3 → Fin 6)
    (hf : Function.Injective f) :
    Function.Injective (planeObservation (fun k => icoAxis (f k))) := by
  apply (plane_observation_injective_iff_connected_full_span
    (fun k => icoAxis (f k)) (fun k => ico_axis_unit (f k)) 0).2
  constructor
  · exact ico_three_axes_span f hf
  · intro j
    by_cases hj : j = 0
    · subst j
      exact Relation.ReflTransGen.refl
    · apply Relation.ReflTransGen.single
      change icoAxis (f 0) ⬝ᵥ icoAxis (f j) ≠ 0
      exact ico_distinct_axis_dot_ne_zero _ _ (hf.ne (Ne.symm hj))

/-- Two retained plane readings leave a nonzero STF ambiguity, regardless
of which two source axes were retained. -/
theorem ico_two_planes_do_not_recover (f : Fin 2 → Fin 6) :
    ¬ Function.Injective
      (planeObservation (fun k => icoAxis (f k))) := by
  have hle : Module.finrank ℝ
      (Submodule.span ℝ
        (Set.range (fun k : Fin 2 => icoAxis (f k)))) ≤ 2 := by
    simpa [Set.finrank] using
      (finrank_range_le_card (R := ℝ)
        (fun k : Fin 2 => icoAxis (f k)))
  have hproper : Submodule.span ℝ
      (Set.range (fun k : Fin 2 => icoAxis (f k))) ≠ ⊤ := by
    intro htop
    rw [htop] at hle
    norm_num [Vector3] at hle
  exact plane_observation_proper_span_not_injective
    (fun k => icoAxis (f k)) (fun k => ico_axis_unit (f k)) hproper

/-- Squared tangent-reading sensitivity for any retained set of source axes. -/
noncomputable def icoRetainedEnergy (S : Finset (Fin 6))
    (Q : stfSubspace) : ℝ :=
  ∑ i ∈ S,
    planeReadout Q.val (icoAxis i) ⬝ᵥ
      planeReadout Q.val (icoAxis i)

/-- Retained and erased plane energies add to the exact six-plane tight
frame energy, with no numerical approximation. -/
theorem ico_retained_erased_energy (S : Finset (Fin 6))
    (Q : stfSubspace) :
    icoRetainedEnergy S Q +
      icoRetainedEnergy (Finset.univ \ S) Q =
        (6/5:ℝ) * (Q.val * Q.val).trace := by
  have hsubset : S ⊆ (Finset.univ : Finset (Fin 6)) :=
    Finset.subset_univ S
  unfold icoRetainedEnergy
  rw [add_comm, Finset.sum_sdiff hsubset]
  exact ico_plane_reading_tight_frame Q

/-- The information trace of any retained collection is exactly the number
of unit-normal plane records in that collection. -/
theorem ico_retained_information_trace (S : Finset (Fin 6)) :
    (∑ k : Fin 5, icoRetainedEnergy S (icoFrobeniusBasis k)) =
      (S.card : ℝ) := by
  simp only [icoRetainedEnergy]
  rw [Finset.sum_comm]
  simp_rw [one_plane_information_trace (icoAxis _) (ico_axis_unit _)]
  simp

private theorem yz_plane_scalar_bound (x y z w t u v : ℝ)
    (hunit : u^2 + v^2 = 1) :
    (u*z+v*w)^2 + (u*v*(x+2*y)+(v^2-u^2)*t)^2 ≤
      x^2+y^2+x*y+z^2+w^2+t^2 := by
  have hcoeff : 4*(u*v)^2 + (v^2-u^2)^2 = 1 := by
    nlinarith [sq_nonneg (u^2 + v^2)]
  have hid :
      x^2+y^2+x*y+z^2+w^2+t^2 -
        ((u*z+v*w)^2 + (u*v*(x+2*y)+(v^2-u^2)*t)^2) =
      (v*z-u*w)^2 + (3/4:ℝ)*x^2 +
        ((v^2-u^2)*(x+2*y)/2-2*u*v*t)^2 := by
    linear_combination
      -(z^2+w^2)*hunit -
      ((x+2*y)^2/4+t^2)*hcoeff
  nlinarith [sq_nonneg (v*z-u*w),
    sq_nonneg ((v^2-u^2)*(x+2*y)/2-2*u*v*t),
    sq_nonneg x]

private theorem unit_plane_2d_energy (u v B C : ℝ)
    (hunit : u^2 + v^2 = 1) :
    (B-u*(u*B+v*C))^2 + (C-v*(u*B+v*C))^2 =
      (v*B-u*C)^2 := by
  linear_combination
    ((u*B+v*C)^2-B^2-C^2)*hunit

theorem yz_plane_readout_energy (q : Fin 5 → ℝ)
    (u v : ℝ) (hunit : u^2 + v^2 = 1) :
    let n : Vector3 := ![0,u,v]
    planeReadout (stfMatrix q) n ⬝ᵥ
      planeReadout (stfMatrix q) n =
      (u*q 2+v*q 3)^2 +
      (u*v*(q 0+2*q 1)+(v^2-u^2)*q 4)^2 := by
  let B := q 1*u+q 4*v
  let C := q 4*u+(-q 0-q 1)*v
  calc
    _ = (u*q 2+v*q 3)^2 +
        (B-u*(u*B+v*C))^2 +
        (C-v*(u*B+v*C))^2 := by
          simp [B, C, planeReadout, planeProjection, stfMatrix,
            Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          ring
    _ = (u*q 2+v*q 3)^2 + (v*B-u*C)^2 := by
          rw [add_assoc, unit_plane_2d_energy u v B C hunit]
    _ = _ := by dsimp [B,C]; ring

private theorem yz_plane_readout_le_half_frobenius
    (q : Fin 5 → ℝ) (u v : ℝ)
    (hunit : u^2 + v^2 = 1) :
    planeReadout (stfMatrix q) ![0,u,v] ⬝ᵥ
      planeReadout (stfMatrix q) ![0,u,v] ≤
        (1/2:ℝ) * (stfMatrix q * stfMatrix q).trace := by
  rw [yz_plane_readout_energy q u v hunit,
    stf_frobenius_sq_coordinates]
  have h := yz_plane_scalar_bound
    (q 0) (q 1) (q 2) (q 3) (q 4) u v hunit
  nlinarith

theorem xy_plane_readout_energy (q : Fin 5 → ℝ)
    (u v : ℝ) (hunit : u^2 + v^2 = 1) :
    let n : Vector3 := ![u,v,0]
    planeReadout (stfMatrix q) n ⬝ᵥ
      planeReadout (stfMatrix q) n =
      (u*q 3+v*q 4)^2 +
      (u*v*(q 0-q 1)+(v^2-u^2)*q 2)^2 := by
  let B := q 0*u+q 2*v
  let C := q 2*u+q 1*v
  calc
    _ = (u*q 3+v*q 4)^2 +
        (B-u*(u*B+v*C))^2 +
        (C-v*(u*B+v*C))^2 := by
          simp [B, C, planeReadout, planeProjection, stfMatrix,
            Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          ring
    _ = (u*q 3+v*q 4)^2 + (v*B-u*C)^2 := by
          rw [add_assoc, unit_plane_2d_energy u v B C hunit]
    _ = _ := by dsimp [B,C]; ring

private theorem xy_plane_readout_le_half_frobenius
    (q : Fin 5 → ℝ) (u v : ℝ)
    (hunit : u^2 + v^2 = 1) :
    planeReadout (stfMatrix q) ![u,v,0] ⬝ᵥ
      planeReadout (stfMatrix q) ![u,v,0] ≤
        (1/2:ℝ) * (stfMatrix q * stfMatrix q).trace := by
  rw [xy_plane_readout_energy q u v hunit,
    stf_frobenius_sq_coordinates]
  have h := yz_plane_scalar_bound
    (q 0+q 1) (-q 1) (q 3) (q 4) (q 2) u v hunit
  nlinarith

theorem xz_plane_readout_energy (q : Fin 5 → ℝ)
    (u v : ℝ) (hunit : u^2 + v^2 = 1) :
    let n : Vector3 := ![u,0,v]
    planeReadout (stfMatrix q) n ⬝ᵥ
      planeReadout (stfMatrix q) n =
      (u*q 2+v*q 4)^2 +
      (u*v*(2*q 0+q 1)+(v^2-u^2)*q 3)^2 := by
  let B := q 0*u+q 3*v
  let C := q 3*u+(-q 0-q 1)*v
  calc
    _ = (u*q 2+v*q 4)^2 +
        (B-u*(u*B+v*C))^2 +
        (C-v*(u*B+v*C))^2 := by
          simp [B, C, planeReadout, planeProjection, stfMatrix,
            Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          ring
    _ = (u*q 2+v*q 4)^2 + (v*B-u*C)^2 := by
          rw [add_assoc, unit_plane_2d_energy u v B C hunit]
    _ = _ := by dsimp [B,C]; ring

private theorem xz_plane_readout_le_half_frobenius
    (q : Fin 5 → ℝ) (u v : ℝ)
    (hunit : u^2 + v^2 = 1) :
    planeReadout (stfMatrix q) ![u,0,v] ⬝ᵥ
      planeReadout (stfMatrix q) ![u,0,v] ≤
        (1/2:ℝ) * (stfMatrix q * stfMatrix q).trace := by
  rw [xz_plane_readout_energy q u v hunit,
    stf_frobenius_sq_coordinates]
  have h := yz_plane_scalar_bound
    (q 1) (q 0) (q 2) (q 4) (q 3) u v hunit
  nlinarith

/-- Every one of the six actual source planes has squared sensitivity at
most half the STF Frobenius squared norm. -/
theorem ico_one_plane_energy_le_half_frobenius
    (i : Fin 6) (Q : stfSubspace) :
    planeReadout Q.val (icoAxis i) ⬝ᵥ
      planeReadout Q.val (icoAxis i) ≤
        (1/2:ℝ) * (Q.val * Q.val).trace := by
  let q := stfCoordinates Q
  have hQ : stfMatrix q = Q.val := stf_coordinates_reconstruct Q
  rw [← hQ]
  have hs := ico_scalar_moments.1
  have hplus : icoSmall^2 + icoLarge^2 = 1 := hs
  have hminus : icoSmall^2 + (-icoLarge)^2 = 1 := by nlinarith
  have hswap : icoLarge^2 + icoSmall^2 = 1 := by linarith
  have hswapminus : icoLarge^2 + (-icoSmall)^2 = 1 := by nlinarith
  fin_cases i
  · simpa [icoAxis] using
      yz_plane_readout_le_half_frobenius q icoSmall icoLarge hplus
  · simpa [icoAxis] using
      yz_plane_readout_le_half_frobenius q icoSmall (-icoLarge) hminus
  · simpa [icoAxis] using
      xy_plane_readout_le_half_frobenius q icoSmall icoLarge hplus
  · simpa [icoAxis] using
      xy_plane_readout_le_half_frobenius q icoSmall (-icoLarge) hminus
  · simpa [icoAxis] using
      xz_plane_readout_le_half_frobenius q icoLarge icoSmall hswap
  · simpa [icoAxis] using
      xz_plane_readout_le_half_frobenius q icoLarge (-icoSmall) hswapminus

/-- Erasing any one source plane leaves at least 7/10 of the squared STF
norm in the five retained plane readings. -/
theorem ico_five_retained_energy_lower_bound
    (erased : Fin 6) (Q : stfSubspace) :
    icoRetainedEnergy (Finset.univ.erase erased) Q ≥
      (7/10:ℝ) * (Q.val * Q.val).trace := by
  have hsum := ico_retained_erased_energy
    (Finset.univ.erase erased) Q
  have herased : (Finset.univ : Finset (Fin 6)) \
      (Finset.univ.erase erased) = {erased} := by
    ext i
    simp [Finset.mem_sdiff, Finset.mem_erase]
  rw [herased] at hsum
  have hsingle : icoRetainedEnergy {erased} Q =
      planeReadout Q.val (icoAxis erased) ⬝ᵥ
        planeReadout Q.val (icoAxis erased) := by
    simp [icoRetainedEnergy]
  rw [hsingle] at hsum
  have hbound := ico_one_plane_energy_le_half_frobenius erased Q
  linarith

/-- A printed unit tangent direction for each source axis. -/
def icoErasureTangent : Fin 6 → Vector3 :=
  ![![1,0,0], ![1,0,0], ![0,0,1], ![0,0,1],
    ![0,1,0], ![0,1,0]]

theorem ico_erasure_tangent_unit (i : Fin 6) :
    icoErasureTangent i ⬝ᵥ icoErasureTangent i = 1 := by
  fin_cases i <;> norm_num [icoErasureTangent, dotProduct,
    Fin.sum_univ_three]

theorem ico_erasure_tangent_orthogonal (i : Fin 6) :
    icoAxis i ⬝ᵥ icoErasureTangent i = 0 := by
  fin_cases i <;> simp [icoAxis, icoErasureTangent,
    dotProduct, Fin.sum_univ_three]

noncomputable def icoErasureTensor (i : Fin 6) : stfSubspace :=
  ⟨planeSymOuter (icoErasureTangent i) (icoAxis i),
    plane_sym_outer_is_stf _ _ (ico_erasure_tangent_orthogonal i)⟩

theorem ico_erasure_tensor_readout (i : Fin 6) :
    planeReadout (icoErasureTensor i).val (icoAxis i) =
      (1/2:ℝ) • icoErasureTangent i := by
  have hs := ico_scalar_moments.1
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [icoErasureTensor, icoErasureTangent, icoAxis,
      planeSymOuter, planeReadout, planeProjection,
      Matrix.mulVec, Matrix.vecMulVec, dotProduct,
      Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail,
      Pi.smul_apply, Pi.add_apply,
      smul_eq_mul] <;>
    nlinarith

theorem ico_erasure_tensor_frobenius (i : Fin 6) :
    ((icoErasureTensor i).val *
      (icoErasureTensor i).val).trace = (1/2:ℝ) := by
  have h := plane_sym_outer_adjoint_tangent
    (icoErasureTensor i) (icoErasureTangent i) (icoAxis i)
    (ico_erasure_tangent_orthogonal i)
  change ((icoErasureTensor i).val *
      (icoErasureTensor i).val).trace =
      planeReadout (icoErasureTensor i).val (icoAxis i) ⬝ᵥ
        icoErasureTangent i at h
  rw [ico_erasure_tensor_readout] at h
  simpa [dotProduct_smul, ico_erasure_tangent_unit] using h

theorem ico_erasure_tensor_plane_energy (i : Fin 6) :
    planeReadout (icoErasureTensor i).val (icoAxis i) ⬝ᵥ
      planeReadout (icoErasureTensor i).val (icoAxis i) =
        (1/4:ℝ) := by
  rw [ico_erasure_tensor_readout]
  simp [dotProduct_smul, ico_erasure_tangent_unit]
  norm_num

/-- The five-plane 7/10 lower coefficient is sharp for every choice of
the one erased source plane. -/
theorem ico_five_retained_energy_sharp (erased : Fin 6) :
    icoRetainedEnergy (Finset.univ.erase erased)
      (icoErasureTensor erased) =
        (7/10:ℝ) *
          (((icoErasureTensor erased).val *
            (icoErasureTensor erased).val).trace) := by
  have hsum := ico_retained_erased_energy
    (Finset.univ.erase erased) (icoErasureTensor erased)
  have herased : (Finset.univ : Finset (Fin 6)) \
      (Finset.univ.erase erased) = {erased} := by
    ext i
    simp [Finset.mem_sdiff, Finset.mem_erase]
  rw [herased] at hsum
  have hsingle : icoRetainedEnergy {erased}
      (icoErasureTensor erased) = (1/4:ℝ) := by
    simpa [icoRetainedEnergy] using
      ico_erasure_tensor_plane_energy erased
  rw [hsingle, ico_erasure_tensor_frobenius] at hsum
  rw [ico_erasure_tensor_frobenius]
  linarith

/-- The least squared reading sensitivity of every five-retained subset is
exactly 7/10, stated as a universal Rayleigh bound and an attained witness. -/
theorem ico_five_retained_min_sensitivity (erased : Fin 6) :
    (∀ Q : stfSubspace,
      (7/10:ℝ) * (Q.val * Q.val).trace ≤
        icoRetainedEnergy (Finset.univ.erase erased) Q) ∧
    (∃ Q : stfSubspace,
      0 < (Q.val * Q.val).trace ∧
      icoRetainedEnergy (Finset.univ.erase erased) Q =
        (7/10:ℝ) * (Q.val * Q.val).trace) := by
  refine ⟨fun Q => ico_five_retained_energy_lower_bound erased Q,
    ⟨icoErasureTensor erased, ?_,
      ico_five_retained_energy_sharp erased⟩⟩
  rw [ico_erasure_tensor_frobenius]
  norm_num

end Continuance.OrbitalQuadrupole
