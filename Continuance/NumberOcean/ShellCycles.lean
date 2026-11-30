import Continuance.NumberOcean.CycleTransient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.Totient

-- The finite unit-group instances below are derived from divisor hypotheses.
set_option linter.style.haveILetI false

/-!
# Unit-base shells and cycles

Source: PUB01, `sources/PUB01/source/paper.tex`, lines 211–212.
-/

namespace Continuance.NumberOcean

/-- The manuscript's shell indexed by `modulus / gcd(state, modulus)`. -/
def stateShell (modulus shell : ℕ) [NeZero modulus] : Finset (ZMod modulus) :=
  Finset.univ.filter fun state => modulus / Nat.gcd modulus state.val = shell

theorem state_shell_eq_add_order_filter (modulus shell : ℕ) [NeZero modulus] :
    stateShell modulus shell =
      Finset.univ.filter (fun state : ZMod modulus => addOrderOf state = shell) := by
  classical
  ext state
  simp only [stateShell, Finset.mem_filter, Finset.mem_univ, true_and]
  have hord : addOrderOf state = modulus / Nat.gcd modulus state.val := by
    simpa only [ZMod.natCast_zmod_val] using
      ZMod.addOrderOf_coe state.val (NeZero.ne modulus)
  rw [hord]

/-- A divisor shell has exactly Euler's totient number of states. -/
theorem state_shell_card (modulus shell : ℕ) [NeZero modulus]
    (hshell : shell ∣ modulus) :
    (stateShell modulus shell).card = Nat.totient shell := by
  classical
  rw [state_shell_eq_add_order_filter]
  simpa only [ZMod.card] using
    (IsAddCyclic.card_addOrderOf_eq_totient
      (α := ZMod modulus) (d := shell) (by simpa [ZMod.card] using hshell))

/-- The source's concrete writing `r=(q/m)u`, with a unit `u` modulo `m`. -/
theorem shell_state_representation (modulus shell : ℕ) [NeZero modulus]
    (state : ZMod modulus) (hstate : state ∈ stateShell modulus shell) :
    ∃ u : ℕ, Nat.Coprime u shell ∧
      state = (((modulus / shell) * u : ℕ) : ZMod modulus) := by
  let g := Nat.gcd modulus state.val
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (NeZero.pos modulus)
  have hshell : modulus / g = shell := (Finset.mem_filter.mp hstate).2
  have hcop : Nat.Coprime (state.val / g) (modulus / g) := by
    simpa only [g, Nat.gcd_comm] using
      (Nat.coprime_div_gcd_div_gcd (m := state.val) (n := modulus) (by
        simpa only [Nat.gcd_comm] using hgpos))
  refine ⟨state.val / g, hshell ▸ hcop, ?_⟩
  have hq : modulus = g * shell := by
    rw [← hshell]
    exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left modulus state.val)).symm
  have hshellpos : 0 < shell := by
    by_contra hn
    have hz : shell = 0 := Nat.eq_zero_of_not_pos hn
    simp [hz] at hq
    exact (NeZero.ne modulus) hq
  have hgm : modulus / shell = g := by
    rw [hq, mul_comm, Nat.mul_div_cancel_left g hshellpos]
  rw [hgm]
  have hval : state.val = g * (state.val / g) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right modulus state.val)).symm
  rw [← hval]
  exact (ZMod.natCast_zmod_val state).symm

/-- Return of a state is determined by its additive order. -/
theorem state_return_iff_order_dvd (modulus base steps : ℕ) [NeZero modulus]
    (hbase : base ≠ 0) (state : ZMod modulus) :
    (modularSuccessor modulus (base : ℤ))^[steps] state = state ↔
      addOrderOf state ∣ base ^ steps - 1 := by
  rw [modular_successor_iterate]
  have hpow : 1 ≤ base ^ steps := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hbase)
  have hcoeff : ((base ^ steps - 1 : ℕ) : ZMod modulus) =
      (base : ZMod modulus) ^ steps - 1 := by
    rw [Nat.cast_sub hpow]
    simp
  have hreturn : (base : ZMod modulus) ^ steps * state = state ↔
      ((base ^ steps - 1 : ℕ) : ZMod modulus) * state = 0 := by
    rw [hcoeff, sub_mul, one_mul, sub_eq_zero]
  simp only [Int.cast_natCast]
  rw [hreturn]
  have horder : addOrderOf state ∣ base ^ steps - 1 ↔
      (base ^ steps - 1) • state = 0 := addOrderOf_dvd_iff_nsmul_eq_zero
  simpa only [nsmul_eq_mul] using horder.symm

/-- On one shell, return is precisely the source's scalar congruence modulo
the shell index. -/
theorem shell_return_iff_pow_one (modulus base shell steps : ℕ) [NeZero modulus]
    (hbase : base ≠ 0) (state : ZMod modulus)
    (hstate : state ∈ stateShell modulus shell) :
    (modularSuccessor modulus (base : ℤ))^[steps] state = state ↔
      (base : ZMod shell) ^ steps = 1 := by
  rw [state_shell_eq_add_order_filter] at hstate
  have hord : addOrderOf state = shell := (Finset.mem_filter.mp hstate).2
  rw [state_return_iff_order_dvd modulus base steps hbase state, hord]
  have hpow : 1 ≤ base ^ steps := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hbase)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpow]
  simp only [Nat.cast_pow, Nat.cast_one, sub_eq_zero]

/-- Return on a unit-base shell occurs at precisely the multiples of the
ordinary multiplicative order of the base modulo the shell index. -/
theorem shell_return_iff_order_dvd (modulus base shell steps : ℕ)
    [NeZero modulus]
    (hbase : base ≠ 0) (hunit : Nat.Coprime base modulus)
    (hshell : shell ∣ modulus)
    (state : ZMod modulus) (hstate : state ∈ stateShell modulus shell) :
    (modularSuccessor modulus (base : ℤ))^[steps] state = state ↔
      orderOf (ZMod.unitOfCoprime base (hunit.coprime_dvd_right hshell)) ∣ steps := by
  rw [shell_return_iff_pow_one modulus base shell steps hbase state hstate]
  let unit : (ZMod shell)ˣ := ZMod.unitOfCoprime base (hunit.coprime_dvd_right hshell)
  rw [orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h
    apply Units.ext
    simpa [unit, ZMod.coe_unitOfCoprime] using h
  · intro h
    have hv := congrArg (fun u : (ZMod shell)ˣ => (u : ZMod shell)) h
    simpa [unit, ZMod.coe_unitOfCoprime] using hv

/-- Every state in the shell has the same least positive return period. -/
theorem shell_minimal_period (modulus base shell : ℕ)
    [NeZero modulus]
    (hbase : base ≠ 0) (hunit : Nat.Coprime base modulus)
    (hshell : shell ∣ modulus)
    (state : ZMod modulus) (hstate : state ∈ stateShell modulus shell) :
    Function.minimalPeriod (modularSuccessor modulus (base : ℤ)) state =
      orderOf (ZMod.unitOfCoprime base (hunit.coprime_dvd_right hshell)) := by
  let update := modularSuccessor modulus (base : ℤ)
  let order := orderOf (ZMod.unitOfCoprime base (hunit.coprime_dvd_right hshell))
  have hdiv (steps : ℕ) :
      Function.minimalPeriod update state ∣ steps ↔ order ∣ steps := by
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
    exact shell_return_iff_order_dvd modulus base shell steps hbase hunit hshell state hstate
  exact dvd_antisymm ((hdiv order).2 dvd_rfl)
    ((hdiv (Function.minimalPeriod update state)).1 dvd_rfl)

/-- The order used in the source cycle quotient divides the shell size. -/
theorem shell_order_dvd_totient (modulus base shell : ℕ)
    [NeZero modulus]
    (hunit : Nat.Coprime base modulus) (hshell : shell ∣ modulus) :
    orderOf (ZMod.unitOfCoprime base (hunit.coprime_dvd_right hshell)) ∣
      Nat.totient shell := by
  have hshell0 : shell ≠ 0 := by
    intro hz
    exact (NeZero.ne modulus) (zero_dvd_iff.mp (hz ▸ hshell))
  letI : NeZero shell := ⟨hshell0⟩
  have horder : orderOf (ZMod.unitOfCoprime base (hunit.coprime_dvd_right hshell)) ∣
      Fintype.card ((ZMod shell)ˣ) := orderOf_dvd_card
  simpa only [ZMod.card_units_eq_totient] using horder

/-- The index-one shell contains only a fixed state and has period one. -/
theorem shell_one_minimal_period (modulus base : ℕ)
    [NeZero modulus]
    (hbase : base ≠ 0) (hunit : Nat.Coprime base modulus)
    (state : ZMod modulus) (hstate : state ∈ stateShell modulus 1) :
    Function.minimalPeriod (modularSuccessor modulus (base : ℤ)) state = 1 := by
  rw [shell_minimal_period modulus base 1 hbase hunit (one_dvd modulus) state hstate]
  have hunitone : ZMod.unitOfCoprime base (hunit.coprime_dvd_right (one_dvd modulus)) =
      (1 : (ZMod 1)ˣ) := by
    apply Units.ext
    exact Subsingleton.elim _ _
  simp [hunitone]

/-- Unit multiplication preserves the additive order that indexes a shell. -/
theorem successor_add_order_eq (modulus base : ℕ) [NeZero modulus]
    (hunit : Nat.Coprime base modulus) (state : ZMod modulus) :
    addOrderOf (modularSuccessor modulus (base : ℤ) state) = addOrderOf state := by
  let hom := scalarReading (base : ZMod modulus)
  have hinj : Function.Injective hom := by
    intro a b hab
    apply (cyclic_component_bijective modulus base hunit.symm).1
    simpa [hom, scalarReading, modularSuccessor] using hab
  have hzero (n : ℕ) : n • hom state = 0 ↔ n • state = 0 := by
    rw [← map_nsmul]
    simpa only [map_zero] using
      (hinj.eq_iff : hom (n • state) = hom 0 ↔ n • state = 0)
  have hdiv (n : ℕ) : addOrderOf (hom state) ∣ n ↔ addOrderOf state ∣ n := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, addOrderOf_dvd_iff_nsmul_eq_zero]
    exact hzero n
  simp only [modularSuccessor, Int.cast_natCast]
  change addOrderOf (hom state) = addOrderOf state
  exact dvd_antisymm ((hdiv (addOrderOf state)).2 dvd_rfl)
    ((hdiv (addOrderOf (hom state))).1 dvd_rfl)

theorem successor_preserves_shell (modulus base shell : ℕ) [NeZero modulus]
    (hunit : Nat.Coprime base modulus) (state : ZMod modulus)
    (hstate : state ∈ stateShell modulus shell) :
    modularSuccessor modulus (base : ℤ) state ∈ stateShell modulus shell := by
  rw [state_shell_eq_add_order_filter] at hstate ⊢
  simpa [successor_add_order_eq modulus base hunit state] using hstate

/-- The actual state update restricted to one invariant divisor shell. -/
def shellUpdate (modulus base shell : ℕ) [NeZero modulus]
    (hunit : Nat.Coprime base modulus) :
    {state : ZMod modulus // state ∈ stateShell modulus shell} →
      {state : ZMod modulus // state ∈ stateShell modulus shell} :=
  fun state => ⟨modularSuccessor modulus (base : ℤ) state.val,
    successor_preserves_shell modulus base shell hunit state.val state.property⟩

theorem shell_update_iterate (modulus base shell steps : ℕ) [NeZero modulus]
    (hunit : Nat.Coprime base modulus)
    (state : {state : ZMod modulus // state ∈ stateShell modulus shell}) :
    ((shellUpdate modulus base shell hunit)^[steps] state).val =
      (modularSuccessor modulus (base : ℤ))^[steps] state.val := by
  induction steps with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change modularSuccessor modulus (base : ℤ)
          (((shellUpdate modulus base shell hunit)^[n] state).val) = _
      rw [ih]

theorem shell_update_minimal_period (modulus base shell : ℕ) [NeZero modulus]
    (hbase : base ≠ 0) (hunit : Nat.Coprime base modulus)
    (hshell : shell ∣ modulus)
    (state : {state : ZMod modulus // state ∈ stateShell modulus shell}) :
    Function.minimalPeriod (shellUpdate modulus base shell hunit) state =
      orderOf (ZMod.unitOfCoprime base (hunit.coprime_dvd_right hshell)) := by
  let update := shellUpdate modulus base shell hunit
  let order := orderOf (ZMod.unitOfCoprime base (hunit.coprime_dvd_right hshell))
  have hdiv (steps : ℕ) : Function.minimalPeriod update state ∣ steps ↔
      order ∣ steps := by
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
    change update^[steps] state = state ↔ order ∣ steps
    rw [← Subtype.val_inj, shell_update_iterate]
    exact shell_return_iff_order_dvd modulus base shell steps hbase hunit hshell
      state.val state.property
  exact dvd_antisymm ((hdiv order).2 dvd_rfl)
    ((hdiv (Function.minimalPeriod update state)).1 dvd_rfl)

/-- Equivalence of points lying on one forward cycle when every point has
the same positive period. -/
private def constantPeriodOrbitRel {α : Type*} (f : α → α) (period : ℕ)
    (hpos : 0 < period) (hperiod : ∀ x, Function.minimalPeriod f x = period) : Setoid α where
  r x y := ∃ n : ℕ, f^[n] x = y
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact ⟨0, rfl⟩
    · intro x y hxy
      obtain ⟨n, rfl⟩ := hxy
      let rem := n % period
      have hrem : rem < period := Nat.mod_lt _ hpos
      have hreduced : f^[rem] x = f^[n] x := by
        simpa [rem, hperiod x] using
          (Function.iterate_mod_minimalPeriod_eq (f := f) (x := x) (n := n))
      refine ⟨period - rem, ?_⟩
      rw [← hreduced, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hrem.le]
      have hper := Function.isPeriodicPt_minimalPeriod f x
      rw [hperiod x] at hper
      exact hper
    · intro x y z hxy hyz
      obtain ⟨n, hn⟩ := hxy
      obtain ⟨m, hm⟩ := hyz
      refine ⟨m + n, ?_⟩
      rw [Function.iterate_add_apply, hn, hm]

/-- One equivalence class has exactly `period` points, represented by its
first `period` iterates. -/
private noncomputable def constantPeriodOrbitEquiv {α : Type*} (f : α → α)
    (period : ℕ) (hpos : 0 < period)
    (hperiod : ∀ x, Function.minimalPeriod f x = period) (x : α) :
    Fin period ≃ {y : α // (constantPeriodOrbitRel f period hpos hperiod).r x y} := by
  classical
  let forward : Fin period →
      {y : α // (constantPeriodOrbitRel f period hpos hperiod).r x y} :=
    fun i => ⟨f^[i.val] x, ⟨i.val, rfl⟩⟩
  apply Equiv.ofBijective forward
  constructor
  · intro i j hij
    apply Fin.ext
    have hi : i.val < Function.minimalPeriod f x := by rw [hperiod x]; exact i.isLt
    have hj : j.val < Function.minimalPeriod f x := by rw [hperiod x]; exact j.isLt
    exact Function.iterate_injOn_Iio_minimalPeriod hi hj (congrArg Subtype.val hij)
  · rintro ⟨y, ⟨n, hn⟩⟩
    refine ⟨⟨n % period, Nat.mod_lt _ hpos⟩, ?_⟩
    apply Subtype.ext
    have hred : f^[n % period] x = f^[n] x := by
      simpa [hperiod x] using
        (Function.iterate_mod_minimalPeriod_eq (f := f) (x := x) (n := n))
    exact hred.trans hn

/-- A finite dynamics with one common positive period partitions into
`cardinality / period` distinct cycles, including period-one fixed cycles. -/
private theorem constantPeriodCycleCount {α : Type*} [Fintype α] (f : α → α)
    (period : ℕ) (hpos : 0 < period)
    (hperiod : ∀ x, Function.minimalPeriod f x = period) :
    Nat.card (Quotient (constantPeriodOrbitRel f period hpos hperiod)) =
      Fintype.card α / period := by
  classical
  let R := constantPeriodOrbitRel f period hpos hperiod
  let Q := Quotient R
  haveI : Fintype Q := Fintype.ofFinite Q
  change Nat.card Q = Fintype.card α / period
  rw [Nat.card_eq_fintype_card]
  have hclass (c : Q) :
      Fintype.card {y : α // (⟦y⟧ : Q) = c} = period := by
    let x : α := Quotient.out c
    have hx : (⟦x⟧ : Q) = c := Quotient.out_eq c
    have hpred (y : α) : (⟦y⟧ : Q) = c ↔ R.r x y := by
      constructor
      · intro hy
        have hrel : R.r y x := Quotient.exact (hy.trans hx.symm)
        exact R.iseqv.symm hrel
      · intro hy
        exact (Quotient.sound (R.iseqv.symm hy)).trans hx
    let e : {y : α // (⟦y⟧ : Q) = c} ≃ {y : α // R.r x y} :=
      Equiv.subtypeEquivRight hpred
    calc
      Fintype.card {y : α // (⟦y⟧ : Q) = c} =
          Fintype.card {y : α // R.r x y} := Fintype.card_congr e
      _ = Fintype.card (Fin period) :=
        Fintype.card_congr (constantPeriodOrbitEquiv f period hpos hperiod x).symm
      _ = period := Fintype.card_fin period
  have hsum : Fintype.card α =
      ∑ c : Q, Fintype.card {y : α // (⟦y⟧ : Q) = c} := by
    calc
      Fintype.card α = Fintype.card (Σ c : Q, {y : α // (⟦y⟧ : Q) = c}) :=
        Fintype.card_congr (Equiv.sigmaFiberEquiv fun y : α => (⟦y⟧ : Q)).symm
      _ = _ := Fintype.card_sigma
  simp only [hclass, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id] at hsum
  rw [hsum, Nat.mul_comm, Nat.mul_div_cancel_left _ hpos]

/-- Two shell states are equivalent exactly when one is an iterate of the
other; quotient classes are the actual cycles of the restricted update. -/
noncomputable def shellCycleRel (modulus base shell : ℕ) [NeZero modulus]
    (hbase : base ≠ 0) (hunit : Nat.Coprime base modulus)
    (hshell : shell ∣ modulus) :
    Setoid {state : ZMod modulus // state ∈ stateShell modulus shell} := by
  have hshell0 : shell ≠ 0 := by
    intro hz
    exact (NeZero.ne modulus) (zero_dvd_iff.mp (hz ▸ hshell))
  letI : NeZero shell := ⟨hshell0⟩
  let order := orderOf (ZMod.unitOfCoprime base (hunit.coprime_dvd_right hshell))
  exact constantPeriodOrbitRel (shellUpdate modulus base shell hunit) order
    (orderOf_pos _) (shell_update_minimal_period modulus base shell hbase hunit hshell)

theorem shell_cycle_rel_iff (modulus base shell : ℕ) [NeZero modulus]
    (hbase : base ≠ 0) (hunit : Nat.Coprime base modulus)
    (hshell : shell ∣ modulus)
    (first second : {state : ZMod modulus // state ∈ stateShell modulus shell}) :
    (shellCycleRel modulus base shell hbase hunit hshell).r first second ↔
      ∃ steps : ℕ, (shellUpdate modulus base shell hunit)^[steps] first = second := by
  rfl

/-- The source's exact cycle inventory, including the period-one shell. -/
theorem shell_cycle_count (modulus base shell : ℕ) [NeZero modulus]
    (hbase : base ≠ 0) (hunit : Nat.Coprime base modulus)
    (hshell : shell ∣ modulus) :
    Nat.card (Quotient (shellCycleRel modulus base shell hbase hunit hshell)) =
      Nat.totient shell /
        orderOf (ZMod.unitOfCoprime base (hunit.coprime_dvd_right hshell)) := by
  have hshell0 : shell ≠ 0 := by
    intro hz
    exact (NeZero.ne modulus) (zero_dvd_iff.mp (hz ▸ hshell))
  letI : NeZero shell := ⟨hshell0⟩
  let order := orderOf (ZMod.unitOfCoprime base (hunit.coprime_dvd_right hshell))
  let update := shellUpdate modulus base shell hunit
  have hperiod : ∀ state, Function.minimalPeriod update state = order :=
    shell_update_minimal_period modulus base shell hbase hunit hshell
  have hcard : Fintype.card {state : ZMod modulus // state ∈ stateShell modulus shell} =
      Nat.totient shell := by
    simpa [stateShell, Fintype.card_subtype] using
      state_shell_card modulus shell hshell
  have hcount := constantPeriodCycleCount update order (orderOf_pos _) hperiod
  change Nat.card (Quotient (constantPeriodOrbitRel update order
    (orderOf_pos _) hperiod)) = _
  rw [hcount, hcard]

theorem shell_one_cycle_count (modulus base : ℕ) [NeZero modulus]
    (hbase : base ≠ 0) (hunit : Nat.Coprime base modulus) :
    Nat.card (Quotient (shellCycleRel modulus base 1 hbase hunit (one_dvd modulus))) =
      1 := by
  rw [shell_cycle_count modulus base 1 hbase hunit (one_dvd modulus)]
  have hunitone : ZMod.unitOfCoprime base (hunit.coprime_dvd_right (one_dvd modulus)) =
      (1 : (ZMod 1)ˣ) := by
    apply Units.ext
    exact Subsingleton.elim _ _
  simp [hunitone]

end Continuance.NumberOcean
