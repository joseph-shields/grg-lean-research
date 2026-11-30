import Continuance.NumberOcean.PolynomialStateLaw
import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.Floor.Div

/-!
# Merging and images of modular state trajectories

Source: PUB01, unnumbered cycle/transient paragraph in
`sources/PUB01/source/paper.tex`, lines 199–212.
-/

namespace Continuance.NumberOcean

/-- Product of the complete prime powers of `modulus` whose primes divide
`base`. The paper calls this the transient factor. -/
def transientFactor (modulus base : ℕ) : ℕ :=
  ((modulus.factorization).filter fun p => p ∣ base).prod (· ^ ·)

/-- Product of the remaining complete prime powers of `modulus`. -/
def cyclicFactor (modulus base : ℕ) : ℕ :=
  ((modulus.factorization).filter fun p => ¬p ∣ base).prod (· ^ ·)

/-- The maximum of the prime-power killing times, with empty maximum zero. -/
def transientEntry (modulus base : ℕ) : ℕ :=
  (modulus.factorization.support.filter fun p => p ∣ base).sup fun p =>
    modulus.factorization p ⌈/⌉ base.factorization p

private theorem factorization_filter_le (modulus base : ℕ) :
    (modulus.factorization.filter fun p => p ∣ base) ≤ modulus.factorization := by
  intro p
  simp only [Finsupp.filter_apply]
  split_ifs <;> simp

theorem transient_factorization (modulus base : ℕ) :
    (transientFactor modulus base).factorization =
      modulus.factorization.filter (fun p => p ∣ base) := by
  exact Nat.factorization_prod_pow_eq_self_of_le_factorization
    (factorization_filter_le modulus base)

theorem transient_factor_ne_zero (modulus base : ℕ) (hmod : modulus ≠ 0) :
    transientFactor modulus base ≠ 0 := by
  have hdvd : transientFactor modulus base ∣ modulus :=
    Nat.prod_pow_dvd_of_le_factorization (factorization_filter_le modulus base)
  intro hz
  exact hmod (zero_dvd_iff.mp (hz ▸ hdvd))

/-- The displayed maximum is exactly the least uniform killing threshold. -/
theorem transient_factor_dvd_pow_iff (modulus base steps : ℕ)
    (hmod : modulus ≠ 0) (hbase : base ≠ 0) :
    transientFactor modulus base ∣ base ^ steps ↔
      transientEntry modulus base ≤ steps := by
  rw [← Nat.factorization_le_iff_dvd
    (transient_factor_ne_zero modulus base hmod) (pow_ne_zero _ hbase)]
  rw [transient_factorization, Nat.factorization_pow]
  constructor
  · intro h
    apply Finset.sup_le
    intro p hp
    have hmem := (Finset.mem_filter.mp hp).1
    have hdiv := (Finset.mem_filter.mp hp).2
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hmem)
    have hpos : 0 < base.factorization p :=
      hprime.factorization_pos_of_dvd hbase hdiv
    apply (ceilDiv_le_iff_le_mul hpos).2
    have hp_le := h p
    simpa [Finsupp.filter_apply, hdiv, nsmul_eq_mul, mul_comm] using hp_le
  · intro h p
    by_cases hdiv : p ∣ base
    · by_cases hmem : p ∈ modulus.factorization.support
      · have hprime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hmem)
        have hpos : 0 < base.factorization p :=
          hprime.factorization_pos_of_dvd hbase hdiv
        have hbound : modulus.factorization p ⌈/⌉ base.factorization p ≤ steps :=
          (Finset.le_sup (Finset.mem_filter.mpr ⟨hmem, hdiv⟩)).trans h
        have hmul := (ceilDiv_le_iff_le_mul hpos).1 hbound
        simpa [Finsupp.filter_apply, hdiv, nsmul_eq_mul, mul_comm] using hmul
      · have hz : modulus.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp hmem
        simp [hdiv, hz]
    · simp [hdiv]

/-- This is the printed maximum over primes dividing the gcd, expressed with
Mathlib's natural ceiling division and prime-adic valuations. -/
theorem transient_entry_source_form (modulus base : ℕ) :
    transientEntry modulus base =
      (modulus.primeFactors.filter fun p => p ∣ Nat.gcd modulus base).sup
        (fun p => padicValNat p modulus ⌈/⌉ padicValNat p base) := by
  unfold transientEntry
  have hsets : (modulus.factorization.support.filter fun p => p ∣ base) =
      (modulus.primeFactors.filter fun p => p ∣ Nat.gcd modulus base) := by
    ext p
    simp only [Nat.support_factorization, Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, hpmod, hmod⟩, hpbase⟩
      exact ⟨⟨hp, hpmod, hmod⟩, dvd_gcd hpmod hpbase⟩
    · rintro ⟨⟨hp, hpmod, hmod⟩, hpgcd⟩
      exact ⟨⟨hp, hpmod, hmod⟩, hpgcd.trans (Nat.gcd_dvd_right _ _)⟩
  rw [hsets]
  apply Finset.sup_congr rfl
  intro p hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  simp only [Nat.factorization_def _ hprime]

/-- The source's two factors multiply back to the original nonzero modulus. -/
theorem transient_mul_cyclic (modulus base : ℕ) (hmod : modulus ≠ 0) :
    transientFactor modulus base * cyclicFactor modulus base = modulus := by
  unfold transientFactor cyclicFactor
  rw [Finsupp.prod_filter_mul_prod_filter_not]
  exact Nat.prod_factorization_pow_eq_self hmod

/-- Every prime power placed in the cyclic factor is coprime to the base. -/
theorem cyclic_factor_coprime (modulus base : ℕ) :
    Nat.Coprime (cyclicFactor modulus base) base := by
  unfold cyclicFactor
  rw [Finsupp.prod_filter_index]
  apply (Nat.coprime_prod_left_iff).2
  intro p hp
  have hp' : p ∈ modulus.factorization.support ∧ ¬p ∣ base := by
    simpa [Finsupp.support_filter] using hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp'.1)
  exact (hprime.coprime_pow_of_not_dvd hp'.2).symm

/-- Two states merge after `steps` exactly when their difference is annihilated
by the actual multiplier power. -/
theorem trajectories_merge_iff_dvd (modulus base steps : ℕ) [NeZero modulus]
    (first second : ZMod modulus) :
    (modularSuccessor modulus (base : ℤ))^[steps] first =
        (modularSuccessor modulus (base : ℤ))^[steps] second ↔
      (modulus : ℤ) ∣ (base : ℤ) ^ steps *
        ((first.val : ℤ) - (second.val : ℤ)) := by
  rw [modular_successor_iterate, modular_successor_iterate]
  have hsub : (base : ZMod modulus) ^ steps * first =
        (base : ZMod modulus) ^ steps * second ↔
      (base : ZMod modulus) ^ steps * (first - second) = 0 := by
    constructor
    · intro h
      rw [mul_sub, sub_eq_zero]
      exact h
    · intro h
      rw [mul_sub, sub_eq_zero] at h
      exact h
  simp only [Int.cast_natCast]
  rw [hsub]
  have hcast : (((base : ℤ) ^ steps *
      ((first.val : ℤ) - (second.val : ℤ)) : ℤ) : ZMod modulus) =
      (base : ZMod modulus) ^ steps * (first - second) := by
    simp
  rw [← hcast]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _)

/-- The image of the actual `steps`-fold state update has the source's exact
gcd quotient cardinality. -/
theorem trajectory_image_card (modulus base steps : ℕ) [NeZero modulus] :
    Nat.card (Set.range ((modularSuccessor modulus (base : ℤ))^[steps])) =
      modulus / Nat.gcd modulus (base ^ steps) := by
  let scalar : ZMod modulus := (base : ZMod modulus) ^ steps
  have hfunctions : (modularSuccessor modulus (base : ℤ))^[steps] =
      scalarReading scalar := by
    funext state
    rw [modular_successor_iterate]
    simp [scalar, scalarReading]
  rw [hfunctions]
  have hrange : Set.range (scalarReading scalar) =
      ((scalarReading scalar).range : Set (ZMod modulus)) := by
    rfl
  rw [hrange]
  change Nat.card (scalarReading scalar).range = _
  rw [scalar_reading_image_card]
  have hgcd := polynomial_residue_gcd modulus (base : ℤ) (Polynomial.X ^ steps)
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at hgcd
  simp only [Int.cast_pow, Int.cast_natCast] at hgcd
  change Nat.gcd modulus scalar.val = _ at hgcd
  rw [hgcd]
  rw [← Int.natCast_pow, Int.gcd_natCast_natCast]

/-- Once the transient factor divides a multiplier power, every later image has
the cyclic factor's cardinality. The factorization hypotheses are stated
explicitly here; deriving them from the source's prime-power construction is
a separate obligation. -/
theorem eventual_image_card_of_split (modulus base transient cyclic entry steps : ℕ)
    [NeZero modulus]
    (hfactor : modulus = transient * cyclic)
    (hkill : transient ∣ base ^ entry)
    (hunit : Nat.Coprime cyclic base)
    (hsteps : entry ≤ steps) :
    Nat.card (Set.range ((modularSuccessor modulus (base : ℤ))^[steps])) =
      cyclic := by
  have hkill_later : transient ∣ base ^ steps :=
    hkill.trans (Nat.pow_dvd_pow base hsteps)
  have hcop : Nat.Coprime cyclic (base ^ steps) := hunit.pow_right steps
  have hgcd : Nat.gcd modulus (base ^ steps) = transient := by
    rw [hfactor, mul_comm]
    exact Nat.gcd_mul_of_coprime_of_dvd hcop hkill_later
  rw [trajectory_image_card, hgcd, hfactor]
  have hpos : 0 < transient := by
    by_contra hn
    have hz : transient = 0 := Nat.eq_zero_of_not_pos hn
    simp [hz] at hfactor
    exact (NeZero.ne modulus) hfactor
  exact Nat.mul_div_cancel_left cyclic hpos

/-- Multiplication permutes the part of the modulus coprime to the base. -/
theorem cyclic_component_bijective (cyclic base : ℕ) [NeZero cyclic]
    (hunit : Nat.Coprime cyclic base) :
    Function.Bijective (modularSuccessor cyclic (base : ℤ)) := by
  have h : Function.Bijective ((base : ZMod cyclic) * ·) :=
    IsUnit.isUnit_iff_mulLeft_bijective.mp
      ((ZMod.isUnit_iff_coprime base cyclic).mpr hunit.symm)
  change Function.Bijective
    (fun state : ZMod cyclic => ((base : ℤ) : ZMod cyclic) * state)
  simpa only [Int.cast_natCast] using h

/-- The component supported on base primes vanishes once its full modulus
divides the multiplier power, uniformly over starting states. -/
theorem transient_component_zero (transient base entry steps : ℕ)
    [NeZero transient]
    (hkill : transient ∣ base ^ entry)
    (hsteps : entry ≤ steps)
    (state : ZMod transient) :
    (modularSuccessor transient (base : ℤ))^[steps] state = 0 := by
  rw [modular_successor_iterate]
  have hkill_later : transient ∣ base ^ steps :=
    hkill.trans (Nat.pow_dvd_pow base hsteps)
  have hzero : (base : ZMod transient) ^ steps = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact hkill_later
  simp only [Int.cast_natCast, hzero, zero_mul]

/-- The displayed bound is exact for the entire transient component: every
state has become zero at step `steps` if and only if `steps` reaches the bound.
The state `1` witnesses failure at every earlier step. -/
theorem transient_all_zero_iff (modulus base steps : ℕ)
    (hmod : modulus ≠ 0) (hbase : base ≠ 0) :
    (∀ state : ZMod (transientFactor modulus base),
      (modularSuccessor (transientFactor modulus base) (base : ℤ))^[steps] state = 0) ↔
      transientEntry modulus base ≤ steps := by
  constructor
  · intro hall
    have h1 := hall (1 : ZMod (transientFactor modulus base))
    rw [modular_successor_iterate, mul_one] at h1
    have hcast : ((base ^ steps : ℕ) : ZMod (transientFactor modulus base)) = 0 := by
      simpa only [Int.cast_natCast, Nat.cast_pow] using h1
    exact (transient_factor_dvd_pow_iff modulus base steps hmod hbase).1
      ((ZMod.natCast_eq_zero_iff _ _).1 hcast)
  · intro h state
    exact @transient_component_zero (transientFactor modulus base) base
      (transientEntry modulus base) steps
      ⟨transient_factor_ne_zero modulus base hmod⟩
      ((transient_factor_dvd_pow_iff modulus base
        (transientEntry modulus base) hmod hbase).2 le_rfl)
      h state

/-- The two canonical complete-prime-power factors are coprime. -/
theorem transient_cyclic_coprime (modulus base : ℕ)
    (hmod : modulus ≠ 0) (hbase : base ≠ 0) :
    Nat.Coprime (transientFactor modulus base) (cyclicFactor modulus base) := by
  have hkill : transientFactor modulus base ∣ base ^ transientEntry modulus base :=
    (transient_factor_dvd_pow_iff modulus base
      (transientEntry modulus base) hmod hbase).2 le_rfl
  have hcyc := cyclic_factor_coprime modulus base
  exact (hcyc.pow_right (transientEntry modulus base)).of_dvd_right hkill |>.symm

/-- The full eventual image size, with the source's actual factors and exact
entry threshold, follows from the checked conditional bridge. -/
theorem eventual_image_card (modulus base steps : ℕ)
    [NeZero modulus] (hbase : base ≠ 0)
    (hsteps : transientEntry modulus base ≤ steps) :
    Nat.card (Set.range ((modularSuccessor modulus (base : ℤ))^[steps])) =
      cyclicFactor modulus base := by
  exact eventual_image_card_of_split modulus base
    (transientFactor modulus base) (cyclicFactor modulus base)
    (transientEntry modulus base) steps
    (transient_mul_cyclic modulus base (NeZero.ne modulus)).symm
    ((transient_factor_dvd_pow_iff modulus base
      (transientEntry modulus base) (NeZero.ne modulus) hbase).2 le_rfl)
    (cyclic_factor_coprime modulus base) hsteps

/-- Under the actual complete-prime-power factorization, the Chinese
remainder coordinates evolve by the two component multiplications. -/
theorem chinese_remainder_update (modulus base : ℕ)
    (hmod : modulus ≠ 0) (hbase : base ≠ 0) :
    let transient := transientFactor modulus base
    let cyclic := cyclicFactor modulus base
    let crt := ZMod.chineseRemainder (transient_cyclic_coprime modulus base hmod hbase)
    ∀ state : ZMod (transient * cyclic),
      crt ((base : ZMod (transient * cyclic)) * state) =
        ((base : ZMod transient) * (crt state).1,
         (base : ZMod cyclic) * (crt state).2) := by
  dsimp
  intro state
  rw [map_mul, map_natCast]
  rfl

/-- Every iterate splits into the same two coordinate iterates. -/
theorem chinese_remainder_iterate (modulus base steps : ℕ)
    (hmod : modulus ≠ 0) (hbase : base ≠ 0) :
    let transient := transientFactor modulus base
    let cyclic := cyclicFactor modulus base
    let crt := ZMod.chineseRemainder (transient_cyclic_coprime modulus base hmod hbase)
    ∀ state : ZMod (transient * cyclic),
      crt ((modularSuccessor (transient * cyclic) (base : ℤ))^[steps] state) =
        ((modularSuccessor transient (base : ℤ))^[steps] (crt state).1,
         (modularSuccessor cyclic (base : ℤ))^[steps] (crt state).2) := by
  dsimp
  intro state
  rw [modular_successor_iterate, modular_successor_iterate, modular_successor_iterate]
  rw [map_mul]
  simp only [Int.cast_natCast]
  rw [map_pow, map_natCast]
  rfl

/-- The full image first attains its eventual size exactly at the displayed
maximum of the prime-power killing times. -/
theorem image_card_eq_eventual_iff (modulus base steps : ℕ)
    [NeZero modulus] (hbase : base ≠ 0) :
    Nat.card (Set.range ((modularSuccessor modulus (base : ℤ))^[steps])) =
        cyclicFactor modulus base ↔
      transientEntry modulus base ≤ steps := by
  constructor
  · intro hcard
    have hfactor := transient_mul_cyclic modulus base (NeZero.ne modulus)
    have hcyc : cyclicFactor modulus base ≠ 0 := by
      intro hz
      have hzero : modulus = 0 := by simpa [hz] using hfactor.symm
      exact (NeZero.ne modulus) hzero
    have hgdiv : Nat.gcd modulus (base ^ steps) ∣ modulus := Nat.gcd_dvd_left _ _
    have hprod : Nat.gcd modulus (base ^ steps) * cyclicFactor modulus base =
        transientFactor modulus base * cyclicFactor modulus base := by
      calc
        Nat.gcd modulus (base ^ steps) * cyclicFactor modulus base =
            Nat.gcd modulus (base ^ steps) *
              (modulus / Nat.gcd modulus (base ^ steps)) := by
              rw [trajectory_image_card] at hcard
              rw [hcard]
        _ = modulus := Nat.mul_div_cancel' hgdiv
        _ = _ := hfactor.symm
    have hgcd : Nat.gcd modulus (base ^ steps) = transientFactor modulus base :=
      mul_right_cancel₀ hcyc hprod
    have hkill : transientFactor modulus base ∣ base ^ steps := by
      rw [← hgcd]
      exact Nat.gcd_dvd_right _ _
    exact (transient_factor_dvd_pow_iff modulus base steps
      (NeZero.ne modulus) hbase).1 hkill
  · exact eventual_image_card modulus base steps hbase

/-- The image sets themselves, not just their cardinalities, first stabilize
at the source's uniform entry time. -/
theorem image_stabilizes_iff (modulus base steps : ℕ)
    [NeZero modulus] (hbase : base ≠ 0) :
    Set.range ((modularSuccessor modulus (base : ℤ))^[steps]) =
        Set.range ((modularSuccessor modulus (base : ℤ))^[transientEntry modulus base]) ↔
      transientEntry modulus base ≤ steps := by
  let update := modularSuccessor modulus (base : ℤ)
  constructor
  · intro heq
    apply (image_card_eq_eventual_iff modulus base steps hbase).1
    rw [heq]
    exact eventual_image_card modulus base (transientEntry modulus base) hbase le_rfl
  · intro hsteps
    classical
    have hsub : Set.range (update^[steps]) ⊆
        Set.range (update^[transientEntry modulus base]) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hsteps
      rw [Function.iterate_add]
      exact Set.range_comp_subset_range _ _
    have hcard : Nat.card (Set.range (update^[transientEntry modulus base])) ≤
        Nat.card (Set.range (update^[steps])) := by
      rw [show update = modularSuccessor modulus (base : ℤ) from rfl]
      rw [eventual_image_card modulus base _ hbase le_rfl,
        eventual_image_card modulus base _ hbase hsteps]
    exact Set.eq_of_subset_of_card_le hsub (by simpa only [Nat.card_eq_fintype_card] using hcard)

end Continuance.NumberOcean
