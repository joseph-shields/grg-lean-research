import Continuance.NumberOcean.FractionMaps
import Mathlib.GroupTheory.Perm.Centralizer

/-! # Affine and graph centralizers of finite residue dynamics

Source: frozen PUB01 lines 241–252. The affine parameter set and the full
graph centralizer are separate finite permutation families. -/

namespace Continuance.NumberOcean

def affineState (modulus : ℕ) (u v : ZMod modulus) (state : ZMod modulus) : ZMod modulus :=
  u * state + v

theorem affine_commutes_iff (modulus base : ℕ) (u v : ZMod modulus) :
    (∀ state : ZMod modulus,
      affineState modulus u v ((base : ZMod modulus) * state) =
        (base : ZMod modulus) * affineState modulus u v state) ↔
      ((base : ZMod modulus) - 1) * v = 0 := by
  constructor
  · intro h
    have hz := h 0
    simp only [affineState, mul_zero, zero_add] at hz
    linear_combination -hz
  · intro h state
    dsimp [affineState]
    linear_combination -h

theorem affine_bijective_iff_unit (modulus : ℕ) (u v : ZMod modulus) :
    Function.Bijective (affineState modulus u v) ↔ IsUnit u := by
  constructor
  · intro h
    have hb := (AddGroup.addRight_bijective (-v)).comp h
    apply IsUnit.isUnit_iff_mulLeft_bijective.mpr
    simpa [Function.comp_def, affineState, add_assoc] using hb
  · intro hu
    have hb := (AddGroup.addRight_bijective v).comp
      (IsUnit.isUnit_iff_mulLeft_bijective.mp hu)
    change Function.Bijective (fun x : ZMod modulus => u * x + v)
    exact hb

noncomputable def affinePerm (modulus : ℕ) (u : (ZMod modulus)ˣ) (v : ZMod modulus) :
    Equiv.Perm (ZMod modulus) :=
  Equiv.ofBijective (affineState modulus u.val v)
    ((affine_bijective_iff_unit modulus u.val v).mpr u.isUnit)

theorem affinePerm_apply (modulus : ℕ) (u : (ZMod modulus)ˣ) (v state : ZMod modulus) :
    affinePerm modulus u v state = u.val * state + v := rfl

theorem affinePerm_parameters_injective (modulus : ℕ) :
    Function.Injective (fun parameters : (ZMod modulus)ˣ × ZMod modulus =>
      affinePerm modulus parameters.1 parameters.2) := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ h
  have hv : v = v' := by
    have hz := congrArg (fun f : Equiv.Perm (ZMod modulus) => f 0) h
    simpa [affinePerm_apply] using hz
  have huval : (u : ZMod modulus) = (u' : ZMod modulus) := by
    have hone := congrArg (fun f : Equiv.Perm (ZMod modulus) => f 1) h
    simp only [affinePerm_apply, mul_one] at hone
    rw [hv] at hone
    exact add_right_cancel hone
  exact Prod.ext (Units.ext huval) hv

def commutingAffineParameters (modulus base : ℕ) :=
  (ZMod modulus)ˣ × (scalarReading ((base : ZMod modulus) - 1)).ker

noncomputable def commutingAffinePermutations (modulus base : ℕ) :
    Set (Equiv.Perm (ZMod modulus)) :=
  Set.range (fun p : commutingAffineParameters modulus base =>
    affinePerm modulus p.1 p.2.val)

private theorem commuting_affine_parameter_injective (modulus base : ℕ) :
    Function.Injective (fun p : commutingAffineParameters modulus base =>
      affinePerm modulus p.1 p.2.val) := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ h
  change affinePerm modulus u v.val = affinePerm modulus u' v'.val at h
  have hp : (u, v.val) = (u', v'.val) :=
    affinePerm_parameters_injective modulus h
  apply Prod.ext
  · exact (congrArg (fun p : (ZMod modulus)ˣ × ZMod modulus => p.1) hp)
  · exact Subtype.ext (congrArg (fun p : (ZMod modulus)ˣ × ZMod modulus => p.2) hp)

theorem commuting_affine_permutation_card (modulus base : ℕ) [NeZero modulus]
    (hbase : 1 ≤ base) :
    Nat.card (commutingAffinePermutations modulus base) =
      Nat.totient modulus * Nat.gcd modulus (base - 1) := by
  unfold commutingAffinePermutations
  rw [Nat.card_range_of_injective (commuting_affine_parameter_injective modulus base)]
  dsimp only [commutingAffineParameters]
  rw [Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    scalar_reading_kernel_card]
  have hcast : ((base : ZMod modulus) - 1).val = (base - 1) % modulus := by
    have heq : ((base - 1 : ℕ) : ZMod modulus) =
        (base : ZMod modulus) - 1 := by
      simpa only [Nat.cast_one] using (Nat.cast_sub hbase :
        ((base - 1 : ℕ) : ZMod modulus) =
          (base : ZMod modulus) - (1 : ℕ))
    rw [← heq, ZMod.val_natCast]

  rw [hcast, Nat.gcd_comm modulus ((base - 1) % modulus),
    ← Nat.gcd_rec modulus (base - 1)]

theorem mod99_commuting_affine_card :
    Nat.card (commutingAffinePermutations 99 10) = 540 := by
  rw [commuting_affine_permutation_card 99 10 (by decide)]
  decide

theorem affine_bijective_iff_gcd (modulus : ℕ) [NeZero modulus]
    (u v : ZMod modulus) :
    Function.Bijective (affineState modulus u v) ↔ Nat.gcd modulus u.val = 1 := by
  rw [affine_bijective_iff_unit, residue_is_unit_iff_gcd]

theorem affinePerm_commutes_iff (modulus base : ℕ) (u : (ZMod modulus)ˣ)
    (v : ZMod modulus) :
    (∀ state : ZMod modulus,
      affinePerm modulus u v ((base : ZMod modulus) * state) =
        (base : ZMod modulus) * affinePerm modulus u v state) ↔
      ((base : ZMod modulus) - 1) * v = 0 := by
  simpa only [affinePerm_apply, affineState] using affine_commutes_iff modulus base u.val v

theorem commuting_affine_set_spec (modulus base : ℕ)
    (f : Equiv.Perm (ZMod modulus)) :
    f ∈ commutingAffinePermutations modulus base ↔
      ∃ (u : (ZMod modulus)ˣ) (v : ZMod modulus),
        f = affinePerm modulus u v ∧
          ((base : ZMod modulus) - 1) * v = 0 := by
  constructor
  · rintro ⟨⟨u, v⟩, rfl⟩
    refine ⟨u, v.val, rfl, ?_⟩
    exact v.property
  · rintro ⟨u, v, rfl, hv⟩
    exact ⟨(u, ⟨v, hv⟩), rfl⟩



theorem graph_centralizer_cycle_product {α : Type*} [Fintype α] [DecidableEq α]
    (update : Equiv.Perm α) :
    Nat.card (Subgroup.centralizer ({update} : Set (Equiv.Perm α))) =
      (Fintype.card α - update.cycleType.sum).factorial *
        (∏ length ∈ update.cycleType.toFinset,
          length ^ update.cycleType.count length *
            (update.cycleType.count length).factorial) := by
  rw [Equiv.Perm.nat_card_centralizer, Finset.prod_multiset_count]
  rw [Finset.prod_mul_distrib]
  ring



private theorem ten_unit : IsUnit (10 : ZMod 99) := by
  exact (ZMod.isUnit_iff_coprime 10 99).mpr (by decide)

private theorem ten_bijective : Function.Bijective (fun state : ZMod 99 => (10 : ZMod 99) * state) :=
  IsUnit.isUnit_iff_mulLeft_bijective.mp ten_unit

noncomputable def mod99UpdatePerm : Equiv.Perm (ZMod 99) :=
  Equiv.ofBijective (fun state => (10 : ZMod 99) * state) ten_bijective

theorem mod99_update_perm_apply (state : ZMod 99) :
    mod99UpdatePerm state = (10 : ZMod 99) * state := rfl

theorem mod99_update_perm_square : mod99UpdatePerm ^ 2 = 1 := by
  ext state
  have hten : (10 : ZMod 99) ^ 2 = 1 := by decide
  change mod99UpdatePerm (mod99UpdatePerm state) = state
  rw [mod99_update_perm_apply, mod99_update_perm_apply]
  calc
    (10 : ZMod 99) * (10 * state) = (10 : ZMod 99) ^ 2 * state := by ring
    _ = state := by rw [hten, one_mul]

private def mod99FixedKerEquiv : (Function.fixedPoints mod99UpdatePerm) ≃
    (scalarReading (9 : ZMod 99)).ker where
  toFun state := ⟨state.val, by
    change (9 : ZMod 99) * state.val = 0
    have h := state.property
    change mod99UpdatePerm state.val = state.val at h
    rw [mod99_update_perm_apply] at h
    linear_combination h⟩
  invFun state := ⟨state.val, by
    change mod99UpdatePerm state.val = state.val
    rw [mod99_update_perm_apply]
    have h := state.property
    change (9 : ZMod 99) * state.val = 0 at h
    linear_combination h⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem mod99_fixed_card : Nat.card (Function.fixedPoints mod99UpdatePerm) = 9 := by
  rw [Nat.card_congr mod99FixedKerEquiv, scalar_reading_kernel_card]
  decide

theorem mod99_cycle_type :
    mod99UpdatePerm.cycleType = Multiset.replicate 45 2 := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hrep := Equiv.Perm.cycleType_of_pow_prime_eq_one
    (σ := mod99UpdatePerm) (p := 2) mod99_update_perm_square
  have hfixed : Fintype.card (Function.fixedPoints mod99UpdatePerm) = 9 := by
    simpa only [Nat.card_eq_fintype_card] using mod99_fixed_card
  have hsum : mod99UpdatePerm.cycleType.sum = 90 := by
    have h := Equiv.Perm.card_fixedPoints mod99UpdatePerm
    have hle := Equiv.Perm.sum_cycleType_le mod99UpdatePerm
    simp only [ZMod.card] at h
    omega
  have hcount : mod99UpdatePerm.cycleType.card = 45 := by
    rw [hrep] at hsum
    simp only [Multiset.sum_replicate, nsmul_eq_mul] at hsum
    simp only [Nat.cast_id] at hsum
    omega
  simpa only [hcount] using hrep

theorem mod99_graph_centralizer_card :
    Nat.card (Subgroup.centralizer ({mod99UpdatePerm} : Set (Equiv.Perm (ZMod 99)))) =
      (9 : ℕ).factorial * 2 ^ 45 * (45 : ℕ).factorial := by
  rw [Equiv.Perm.nat_card_centralizer, mod99_cycle_type]
  simp


theorem mod99_graph_centralizer_strictly_larger :
    Nat.card (commutingAffinePermutations 99 10) <
      Nat.card (Subgroup.centralizer ({mod99UpdatePerm} : Set (Equiv.Perm (ZMod 99)))) := by
  rw [mod99_commuting_affine_card, mod99_graph_centralizer_card]
  norm_num


theorem commuting_affine_subgraph_centralizer :
    commutingAffinePermutations 99 10 ⊆
      (Subgroup.centralizer ({mod99UpdatePerm} : Set (Equiv.Perm (ZMod 99))) :
        Set (Equiv.Perm (ZMod 99))) := by
  intro f hf
  obtain ⟨u, v, rfl, hv⟩ := (commuting_affine_set_spec 99 10 f).mp hf
  change affinePerm 99 u v ∈ Subgroup.centralizer ({mod99UpdatePerm} : Set (Equiv.Perm (ZMod 99)))
  rw [Subgroup.mem_centralizer_singleton_iff]
  apply Equiv.ext
  intro state
  simp only [Equiv.Perm.mul_apply, mod99_update_perm_apply]
  exact (affinePerm_commutes_iff 99 10 u v).mpr hv state

end Continuance.NumberOcean
