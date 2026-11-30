import Continuance.OrbitalQuadrupole.IcosahedralThreePlaneAll

/-!
# PUB06 supplement: oriented triple classes

The twenty three-axis subsets are ordered as in the existing retained-set table.
The sign of the product of their three pairwise dot products is invariant under
reversing any one normal. This binds the supplement's two classes to actual
source axes, independently of the characteristic-polynomial calculation.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

/-- Ordered representatives for the existing twenty-subset table. -/
def icoTripleAxes : Fin 20 → Fin 6 × Fin 6 × Fin 6 :=
  ![(0,1,2), (0,1,3), (0,1,4), (0,1,5),
    (0,2,3), (0,2,4), (0,2,5), (0,3,4), (0,3,5), (0,4,5),
    (1,2,3), (1,2,4), (1,2,5), (1,3,4), (1,3,5), (1,4,5),
    (2,3,4), (2,3,5), (2,4,5), (3,4,5)]

/-- The supplement's negative triple class has ten members. -/
def icoNegativeTriple : Finset (Fin 20) :=
  {0, 1, 6, 7, 9, 11, 14, 15, 16, 17}

theorem ico_negative_triple_card : icoNegativeTriple.card = 10 := by decide

theorem ico_triple_axes_match_subset (t : Fin 20) :
    let a := icoTripleAxes t
    ({a.1, a.2.1, a.2.2} : Finset (Fin 6)) = icoThreeSubset t := by
  fin_cases t <;> decide

/-- The ordered normals associated with one retained-set row. -/
def icoTripleAxis (t : Fin 20) : Fin 3 → Fin 6 :=
  let a := icoTripleAxes t
  ![a.1, a.2.1, a.2.2]

theorem ico_triple_axis_injective (t : Fin 20) :
    Function.Injective (icoTripleAxis t) := by
  fin_cases t <;> decide

noncomputable def icoTripleGramProduct (t : Fin 20) : ℝ :=
  let a := icoTripleAxes t
  (icoAxis a.1 ⬝ᵥ icoAxis a.2.1) *
  (icoAxis a.2.1 ⬝ᵥ icoAxis a.2.2) *
  (icoAxis a.2.2 ⬝ᵥ icoAxis a.1)

/-- Reversing one unoriented normal leaves the class sign unchanged. -/
theorem triple_gram_product_reverse_first (a b c : Vector3) :
    ((-a) ⬝ᵥ b) * (b ⬝ᵥ c) * (c ⬝ᵥ (-a)) =
      (a ⬝ᵥ b) * (b ⬝ᵥ c) * (c ⬝ᵥ a) := by
  simp only [neg_dotProduct, dotProduct_neg]
  ring

/-- Exact oriented-axis sign classification for all twenty triples. -/
theorem ico_triple_gram_product (t : Fin 20) :
    icoTripleGramProduct t =
      (if t ∈ icoNegativeTriple then -(Real.sqrt 5 / 25) else Real.sqrt 5 / 25) := by
  have hs := ico_small_sq
  have hl := ico_large_sq
  have hp := ico_small_large_product
  have hd := ico_large_small_sq_difference
  have hr := ico_sqrt_five_sq
  have hreverse : icoLarge * icoSmall = Real.sqrt 5 / 5 := by
    rw [mul_comm, hp]
  have hneg : icoSmall * icoSmall + -(icoLarge * icoLarge) =
      -(Real.sqrt 5 / 5) := by nlinarith [hd]
  have hpos : icoLarge * icoLarge + -(icoSmall * icoSmall) =
      Real.sqrt 5 / 5 := by nlinarith [hd]
  have hcube : (Real.sqrt 5 / 5)^3 = Real.sqrt 5 / 25 := by
    calc
      (Real.sqrt 5 / 5)^3 = (Real.sqrt 5)^2 * Real.sqrt 5 / 125 := by ring
      _ = Real.sqrt 5 / 25 := by rw [hr]; ring
  fin_cases t <;>
    simp [icoTripleGramProduct, icoTripleAxes, icoNegativeTriple,
      icoAxis, dotProduct, Fin.sum_univ_three] <;>
    simp only [hneg, hpos, hp, hreverse] <;>
    nlinarith [hcube]

/-- The source's two exact Gram-determinant values, attached to the actual
normalized triples. The sign convention is unchanged by reversing a normal. -/
theorem ico_triple_gram_determinant (t : Fin 20) :
    (Matrix.gram ℝ
      (fun k : Fin 3 => planeVectorEuclideanEquiv
        (icoAxis (icoTripleAxis t k)))).det =
      2/5 + 2 *
        (if t ∈ icoNegativeTriple then -(Real.sqrt 5 / 25)
          else Real.sqrt 5 / 25) := by
  have h01 : icoTripleAxis t 0 ≠ icoTripleAxis t 1 :=
    (ico_triple_axis_injective t).ne (by decide)
  have h02 : icoTripleAxis t 0 ≠ icoTripleAxis t 2 :=
    (ico_triple_axis_injective t).ne (by decide)
  have h12 : icoTripleAxis t 1 ≠ icoTripleAxis t 2 :=
    (ico_triple_axis_injective t).ne (by decide)
  have hprod := ico_triple_gram_product t
  have ha := ico_distinct_axis_dot_sq _ _ h01
  have hb := ico_distinct_axis_dot_sq _ _ h02
  have hc := ico_distinct_axis_dot_sq _ _ h12
  have horder : icoAxis (icoTripleAxis t 2) ⬝ᵥ
      icoAxis (icoTripleAxis t 0) =
      icoAxis (icoTripleAxis t 0) ⬝ᵥ
      icoAxis (icoTripleAxis t 2) := dotProduct_comm _ _
  have hproduct :
      (icoAxis (icoTripleAxis t 0) ⬝ᵥ icoAxis (icoTripleAxis t 1)) *
      (icoAxis (icoTripleAxis t 1) ⬝ᵥ icoAxis (icoTripleAxis t 2)) *
      (icoAxis (icoTripleAxis t 0) ⬝ᵥ icoAxis (icoTripleAxis t 2)) =
      (if t ∈ icoNegativeTriple then -(Real.sqrt 5 / 25)
        else Real.sqrt 5 / 25) := by
    change
      (icoAxis (icoTripleAxis t 0) ⬝ᵥ icoAxis (icoTripleAxis t 1)) *
      (icoAxis (icoTripleAxis t 1) ⬝ᵥ icoAxis (icoTripleAxis t 2)) *
      (icoAxis (icoTripleAxis t 2) ⬝ᵥ icoAxis (icoTripleAxis t 0)) = _ at hprod
    rw [horder] at hprod
    exact hprod
  simp [Matrix.det_fin_three, Matrix.gram,
    planeVectorEuclideanEquiv, EuclideanSpace.inner_eq_star_dotProduct,
    ico_axis_unit, dotProduct_comm]
  split_ifs at * <;> nlinarith [ha, hb, hc, hproduct]

/-- Equivalent to the supplement's `2/5+s·2/(5√5)` formula, where `s`
is the sign of the oriented dot-product triple. -/
theorem ico_triple_gram_source_formula (t : Fin 20) :
    (Matrix.gram ℝ
      (fun k : Fin 3 => planeVectorEuclideanEquiv
        (icoAxis (icoTripleAxis t k)))).det =
      2/5 +
        (if t ∈ icoNegativeTriple then -(2 / (5 * Real.sqrt 5))
          else 2 / (5 * Real.sqrt 5)) := by
  rw [ico_triple_gram_determinant]
  have hr : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hconvert : 2 * (Real.sqrt 5 / 25) =
      2 / (5 * Real.sqrt 5) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hr)).2
    nlinarith [ico_sqrt_five_sq]
  split_ifs <;> nlinarith [hconvert]

end Continuance.OrbitalQuadrupole
