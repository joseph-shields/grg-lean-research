import Continuance.OrbitalQuadrupole.TangentialGradient

/-!
# PUB06 degree-four plane-readout norm products

On the unit sphere, the pairing of two normalized plane readings has an
explicit polynomial representative of total degree at most four. This applies
in particular to the squared norm when both tensors are equal.
-/

namespace Continuance.OrbitalQuadrupole

open Matrix MvPolynomial
noncomputable section

private abbrev NormalPolynomial := MvPolynomial (Fin 3) ℝ

private def linearComponent (Q : Tensor3) (i : Fin 3) : NormalPolynomial :=
  ∑ j : Fin 3, C (Q i j) * X j

private def quadraticForm (Q : Tensor3) : NormalPolynomial :=
  ∑ i : Fin 3, X i * linearComponent Q i

/-- Polynomial representative of the pairing of two plane readings on the unit sphere. -/
def planePairPolynomial (Q R : Tensor3) : NormalPolynomial :=
  (∑ i : Fin 3, linearComponent Q i * linearComponent R i) -
    quadraticForm Q * quadraticForm R

private theorem linearComponent_degree (Q : Tensor3) (i : Fin 3) :
    (linearComponent Q i).totalDegree ≤ 1 := by
  unfold linearComponent
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by simp)

private theorem quadraticForm_degree (Q : Tensor3) :
    (quadraticForm Q).totalDegree ≤ 2 := by
  unfold quadraticForm
  apply totalDegree_finsetSum_le
  intro i _
  calc
    (X i * linearComponent Q i).totalDegree ≤
        (X i : NormalPolynomial).totalDegree +
          (linearComponent Q i).totalDegree := totalDegree_mul _ _
    _ ≤ 2 := by simpa using Nat.add_le_add_left (linearComponent_degree Q i) 1

theorem planePairPolynomial_degree (Q R : Tensor3) :
    (planePairPolynomial Q R).totalDegree ≤ 4 := by
  unfold planePairPolynomial
  apply le_trans (totalDegree_sub _ _)
  apply max_le
  · apply le_trans (totalDegree_finsetSum_le (d := 2) ?_) (by omega)
    intro i _
    calc
      (linearComponent Q i * linearComponent R i).totalDegree ≤
          (linearComponent Q i).totalDegree +
            (linearComponent R i).totalDegree := totalDegree_mul _ _
      _ ≤ 2 := by
        have hQ := linearComponent_degree Q i
        have hR := linearComponent_degree R i
        omega
  · calc
      (quadraticForm Q * quadraticForm R).totalDegree ≤
          (quadraticForm Q).totalDegree + (quadraticForm R).totalDegree :=
            totalDegree_mul _ _
      _ ≤ 4 := by
        have hQ := quadraticForm_degree Q
        have hR := quadraticForm_degree R
        omega

private theorem linearComponent_eval (Q : Tensor3) (i : Fin 3) (n : Vector3) :
    eval n (linearComponent Q i) = (Q *ᵥ n) i := by
  simp [linearComponent, Matrix.mulVec, dotProduct]

private theorem quadraticForm_eval (Q : Tensor3) (n : Vector3) :
    eval n (quadraticForm Q) = n ⬝ᵥ (Q *ᵥ n) := by
  simp [quadraticForm, dotProduct, linearComponent_eval]

theorem planePairPolynomial_eval (Q R : Tensor3) (n : Vector3) :
    eval n (planePairPolynomial Q R) =
      (Q *ᵥ n) ⬝ᵥ (R *ᵥ n) -
        (n ⬝ᵥ (Q *ᵥ n)) * (n ⬝ᵥ (R *ᵥ n)) := by
  simp [planePairPolynomial, dotProduct, linearComponent_eval, quadraticForm_eval]

theorem plane_readout_pair_is_quartic (Q R : Tensor3) (n : Vector3)
    (hn : n ⬝ᵥ n = 1) :
    planeReadout Q n ⬝ᵥ planeReadout R n =
      eval n (planePairPolynomial Q R) := by
  rw [planePairPolynomial_eval]
  simp only [planeReadout, planeProjection, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, hn, smul_eq_mul]
  rw [dotProduct_comm (Q *ᵥ n) n]
  ring

theorem plane_readout_norm_sq_is_quartic (Q : Tensor3) (n : Vector3)
    (hn : n ⬝ᵥ n = 1) :
    planeReadout Q n ⬝ᵥ planeReadout Q n =
      eval n (planePairPolynomial Q Q) ∧
      (planePairPolynomial Q Q).totalDegree ≤ 4 :=
  ⟨plane_readout_pair_is_quartic Q Q n hn, planePairPolynomial_degree Q Q⟩

end
end Continuance.OrbitalQuadrupole
