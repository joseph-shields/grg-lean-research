import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-!
# Component mirror synchronization

Source: PUB01, Theorem 4. These generic cyclic-group lemmas formalize the
local half-period statement. The source-specific theorems below assemble
coprime components and the optional factor two into the global mirror.
-/

namespace Continuance.NumberOcean

variable {G : Type*} [Group G]

/-- An element of order `2h` reaches its half-period target exactly at `h` modulo `2h`. -/
theorem half_period_target_times (x : G) (h : ℕ)
    (horder : orderOf x = 2 * h) (hpositive : 0 < h) (steps : ℕ) :
    x ^ steps = x ^ h ↔ steps % (2 * h) = h := by
  rw [← horder, pow_inj_mod, horder]
  have hlt : h < 2 * h := by omega
  rw [Nat.mod_eq_of_lt hlt]

/-- If a specified mirror is the half-period target, these are all and only its times. -/
theorem local_mirror_times (x target : G) (h : ℕ)
    (horder : orderOf x = 2 * h) (hpositive : 0 < h)
    (hm : x ^ h = target) (steps : ℕ) :
    x ^ steps = target ↔ steps % (2 * h) = h := by
  rw [← hm]
  exact half_period_target_times x h horder hpositive steps

/-- The half-period target is an involution and is different from the identity. -/
theorem half_period_target_nontrivial (x : G) (h : ℕ)
    (horder : orderOf x = 2 * h) (hpositive : 0 < h) :
    (x ^ h) ^ 2 = 1 ∧ x ^ h ≠ 1 := by
  constructor
  · rw [← pow_mul, mul_comm, ← horder, pow_orderOf_eq_one]
  · intro heq
    have hdiv := (orderOf_dvd_iff_pow_eq_one).mpr heq
    rw [horder] at hdiv
    have hlt : h < 2 * h := by omega
    exact (Nat.not_dvd_of_pos_of_lt hpositive hlt) hdiv

/-- The local time rule applied to the actual unit group modulo one component. -/
theorem zmod_unit_mirror_times (modulus : ℕ) [NeZero modulus]
    (base : (ZMod modulus)ˣ) (half : ℕ)
    (horder : orderOf base = 2 * half) (hpositive : 0 < half)
    (hhalf : base ^ half = -1) (steps : ℕ) :
    base ^ steps = -1 ↔ steps % (2 * half) = half :=
  local_mirror_times base (-1) half horder hpositive hhalf steps

/-- The manuscript's modulo-eight warning: order two does not force the mirror. -/
theorem modulo_eight_three_square : (3 : ZMod 8) ^ 2 = 1 := by decide

theorem modulo_eight_three_not_mirror : (3 : ZMod 8) ≠ -1 := by decide

/-- A reachable nonidentity involution in a finite cyclic subgroup is its half-period target. -/
theorem reachable_involution_is_half_period {H : Type*} [Group H] [Finite H]
    (x target : H) (htarget : target ^ 2 = 1) (hne : target ≠ 1)
    (steps : ℕ) (hreach : x ^ steps = target) :
    ∃ half : ℕ, 0 < half ∧ orderOf x = 2 * half ∧ x ^ half = target := by
  let period := orderOf x
  have hperiod : 0 < period := orderOf_pos x
  have htwice : period ∣ 2 * steps := by
    apply (orderOf_dvd_iff_pow_eq_one).mpr
    rw [mul_comm, pow_mul, hreach]
    exact htarget
  let residue := steps % period
  have hreslt : residue < period := Nat.mod_lt _ hperiod
  have hrespos : 0 < residue := by
    by_contra hz
    have hzero : residue = 0 := Nat.eq_zero_of_not_pos hz
    have hd : period ∣ steps := Nat.dvd_of_mod_eq_zero hzero
    have hone : x ^ steps = 1 := (orderOf_dvd_iff_pow_eq_one).mp hd
    exact hne (hreach.symm.trans hone)
  have hresdiv : period ∣ 2 * residue := by
    apply Nat.dvd_of_mod_eq_zero
    have hm : (2 * residue) % period = (2 * steps) % period := by
      simp only [residue, Nat.mul_mod, Nat.mod_mod]
    rw [hm, Nat.mod_eq_zero_of_dvd htwice]
  obtain ⟨k, hk⟩ := hresdiv
  have hkpos : 0 < k := by
    by_contra hz
    have hzero : k = 0 := Nat.eq_zero_of_not_pos hz
    simp [hzero] at hk
    omega
  have hklt : k < 2 := by
    have hlt : period * k < period * 2 := by
      rw [← hk]
      omega
    exact (Nat.mul_lt_mul_left hperiod).mp hlt
  have hkone : k = 1 := by omega
  have hdouble : 2 * residue = period := by simpa [hkone] using hk
  refine ⟨residue, hrespos, hdouble.symm, ?_⟩
  have hmod : steps % orderOf x = residue % orderOf x := by
    simp [residue, period]
  have hpow : x ^ steps = x ^ residue := (pow_inj_mod).mpr hmod
  exact hpow.symm.trans hreach

/-- Local reachability itself forces the half-power mirror for every modulus above two. -/
theorem zmod_reachable_mirror_is_half_period (modulus : ℕ) [NeZero modulus]
    (hmodulus : 2 < modulus) (base : (ZMod modulus)ˣ) (steps : ℕ)
    (hreach : base ^ steps = -1) :
    ∃ half : ℕ, 0 < half ∧ orderOf base = 2 * half ∧ base ^ half = -1 := by
  have hne : (-1 : (ZMod modulus)ˣ) ≠ 1 := by
    intro h
    have hv : (-1 : ZMod modulus) = 1 := by
      simpa using congrArg (fun unit : (ZMod modulus)ˣ => (unit : ZMod modulus)) h
    rcases ZMod.neg_one_eq_one_iff.mp hv with h | h <;> omega
  exact reachable_involution_is_half_period base (-1) (by simp) hne steps hreach

/-- A local half-period time has exactly the same power of two as the half-period. -/
theorem half_period_time_two_valuation (half steps : ℕ)
    (hpositive : 0 < half) (htime : steps % (2 * half) = half) :
    steps.factorization 2 = half.factorization 2 := by
  let oddFactor := 2 * (steps / (2 * half)) + 1
  have hrepresentation : steps = half * oddFactor := by
    have hdivision := Nat.mod_add_div steps (2 * half)
    rw [htime] at hdivision
    calc
      steps = half + (2 * half) * (steps / (2 * half)) := hdivision.symm
      _ = half * oddFactor := by dsimp [oddFactor]; ring
  have hodd : ¬ 2 ∣ oddFactor := by
    dsimp [oddFactor]
    omega
  rw [hrepresentation, Nat.factorization_mul hpositive.ne' (by omega),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hodd]
  omega

/-- A common mirror time fixes the same two-adic valuation in every local full period. -/
theorem half_period_full_two_valuation (half steps : ℕ)
    (hpositive : 0 < half) (htime : steps % (2 * half) = half) :
    (2 * half).factorization 2 = steps.factorization 2 + 1 := by
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpositive.ne',
    Finsupp.add_apply, Nat.Prime.factorization Nat.prime_two,
    Finsupp.single_eq_same, half_period_time_two_valuation half steps hpositive htime]
  omega

/-- Any two components mirrored at one time have equal positive two-adic period valuations. -/
theorem common_mirror_time_forces_two_alignment (firstHalf secondHalf steps : ℕ)
    (hfirst : 0 < firstHalf) (hsecond : 0 < secondHalf)
    (hfirstTime : steps % (2 * firstHalf) = firstHalf)
    (hsecondTime : steps % (2 * secondHalf) = secondHalf) :
    (2 * firstHalf).factorization 2 = (2 * secondHalf).factorization 2 ∧
      0 < (2 * firstHalf).factorization 2 := by
  have hf := half_period_full_two_valuation firstHalf steps hfirst hfirstTime
  have hs := half_period_full_two_valuation secondHalf steps hsecond hsecondTime
  constructor <;> omega

/-- Equal two-adic valuations leave an odd quotient of positive divisors. -/
theorem odd_quotient_of_equal_two_valuation (divisor multiple : ℕ)
    (hdivisor : 0 < divisor) (hmultiple : 0 < multiple)
    (hdiv : divisor ∣ multiple)
    (hvaluation : divisor.factorization 2 = multiple.factorization 2) :
    Odd (multiple / divisor) := by
  have hquotient : 0 < multiple / divisor :=
    Nat.div_pos (Nat.le_of_dvd hmultiple hdiv) hdivisor
  have hz : (multiple / divisor).factorization 2 = 0 := by
    rw [Nat.factorization_div hdiv, Finsupp.tsub_apply, ← hvaluation]
    simp
  have hnotdiv : ¬ 2 ∣ multiple / divisor := by
    have hcases := (Nat.factorization_eq_zero_iff _ _).mp hz
    simpa [Nat.prime_two, hquotient.ne'] using hcases
  exact Nat.not_even_iff_odd.mp (by simpa [even_iff_two_dvd] using hnotdiv)

/-- An odd multiple of a local half-period lands at the same mirror time. -/
theorem odd_multiple_half_period_time (half factor : ℕ)
    (hpositive : 0 < half) (hodd : Odd factor) :
    (half * factor) % (2 * half) = half := by
  obtain ⟨k, hk⟩ := hodd
  have hlt : half < 2 * half := by omega
  calc
    (half * factor) % (2 * half) = ((2 * half) * k + half) % (2 * half) := by
      rw [hk]
      congr 1
      ring
    _ = half := by simp [Nat.add_mod, Nat.mod_eq_of_lt hlt]

/-- If a full period divides `L` with odd quotient, `L/2` is a mirror time. -/
theorem half_multiple_is_local_mirror_time (half total : ℕ)
    (hpositive : 0 < half) (hdiv : 2 * half ∣ total)
    (hodd : Odd (total / (2 * half))) :
    (total / 2) % (2 * half) = half := by
  have hrepr : total = 2 * (half * (total / (2 * half))) := by
    calc
      total = (2 * half) * (total / (2 * half)) :=
        (Nat.mul_div_cancel' hdiv).symm
      _ = 2 * (half * (total / (2 * half))) := by ring
  have hhalf : total / 2 = half * (total / (2 * half)) := by
    conv_lhs => rw [hrepr]
    exact Nat.mul_div_cancel_left _ (by decide : 0 < 2)
  rw [hhalf]
  exact odd_multiple_half_period_time half _ hpositive hodd

/-- Equal two-adic valuations synchronize two local mirrors at half their lcm. -/
theorem pair_mirror_time_at_half_lcm (firstHalf secondHalf : ℕ)
    (hfirst : 0 < firstHalf) (hsecond : 0 < secondHalf)
    (halign : (2 * firstHalf).factorization 2 =
      (2 * secondHalf).factorization 2) :
    let total := Nat.lcm (2 * firstHalf) (2 * secondHalf)
    (total / 2) % (2 * firstHalf) = firstHalf ∧
      (total / 2) % (2 * secondHalf) = secondHalf := by
  dsimp
  let first := 2 * firstHalf
  let second := 2 * secondHalf
  let total := Nat.lcm first second
  have hfpos : 0 < first := by dsimp [first]; omega
  have hspos : 0 < second := by dsimp [second]; omega
  have htpos : 0 < total := Nat.lcm_pos hfpos hspos
  have hfdiv : first ∣ total := Nat.dvd_lcm_left first second
  have hsdiv : second ∣ total := Nat.dvd_lcm_right first second
  have hvalFirst : first.factorization 2 = total.factorization 2 := by
    dsimp [total]
    rw [Nat.factorization_lcm hfpos.ne' hspos.ne', Finsupp.sup_apply]
    simp [first, second, ← halign]
  have hvalSecond : second.factorization 2 = total.factorization 2 := by
    exact (show second.factorization 2 = first.factorization 2 from halign.symm).trans
      hvalFirst
  have hoddFirst := odd_quotient_of_equal_two_valuation first total
    hfpos htpos hfdiv hvalFirst
  have hoddSecond := odd_quotient_of_equal_two_valuation second total
    hspos htpos hsdiv hvalSecond
  exact ⟨half_multiple_is_local_mirror_time firstHalf total hfirst hfdiv hoddFirst,
    half_multiple_is_local_mirror_time secondHalf total hsecond hsdiv hoddSecond⟩

/-- The same half-time works for every member of a finite family once total has the common valuation. -/
theorem family_mirror_time_at_half_common_multiple {ι : Type*}
    (components : Finset ι) (half : ι → ℕ) (total : ℕ)
    (htotal : 0 < total)
    (hpositive : ∀ i ∈ components, 0 < half i)
    (hdiv : ∀ i ∈ components, 2 * half i ∣ total)
    (hvaluation : ∀ i ∈ components,
      (2 * half i).factorization 2 = total.factorization 2) :
    ∀ i ∈ components, (total / 2) % (2 * half i) = half i := by
  intro i hi
  have hlocal : 0 < 2 * half i := by have := hpositive i hi; omega
  have hodd := odd_quotient_of_equal_two_valuation (2 * half i) total
    hlocal htotal (hdiv i hi) (hvaluation i hi)
  exact half_multiple_is_local_mirror_time (half i) total
    (hpositive i hi) (hdiv i hi) hodd

/-- The lcm of a nonempty family with one common two-adic valuation has that valuation. -/
theorem finset_lcm_common_two_valuation {ι : Type*} (components : Finset ι)
    (period : ι → ℕ) (valuation : ℕ) :
    (∀ i ∈ components, 0 < period i) →
    (∀ i ∈ components, (period i).factorization 2 = valuation) →
    components.Nonempty →
    ((components.lcm period).factorization 2 = valuation) := by
  classical
  induction components using Finset.induction_on with
  | empty =>
      intro _ _ hnonempty
      obtain ⟨a, ha⟩ := hnonempty
      simp at ha
  | @insert a rest ha ih =>
      intro hpositive hvaluation _
      by_cases hrest : rest.Nonempty
      · have hrestpositive : ∀ i ∈ rest, 0 < period i := by
          intro i hi
          exact hpositive i (Finset.mem_insert_of_mem hi)
        have hrestvaluation : ∀ i ∈ rest,
            (period i).factorization 2 = valuation := by
          intro i hi
          exact hvaluation i (Finset.mem_insert_of_mem hi)
        have hrestval := ih hrestpositive hrestvaluation hrest
        have hrestne : rest.lcm period ≠ 0 := by
          intro hz
          obtain ⟨i, hi, hzero⟩ := (Finset.lcm_eq_zero_iff).mp hz
          exact (Nat.ne_of_gt (hrestpositive i hi)) hzero
        rw [Finset.lcm_insert]
        change (Nat.lcm (period a) (rest.lcm period)).factorization 2 = valuation
        rw [Nat.factorization_lcm
          (Nat.ne_of_gt (hpositive a (Finset.mem_insert_self a rest))) hrestne,
          Finsupp.sup_apply,
          hvaluation a (Finset.mem_insert_self a rest), hrestval]
        simp
      · have hempty : rest = ∅ := Finset.not_nonempty_iff_eq_empty.mp hrest
        subst rest
        simpa using hvaluation a (Finset.mem_insert_self a ∅)

/-- Equal positive two-adic period valuations synchronize every component at `L/2`. -/
theorem family_mirror_time_at_half_lcm {ι : Type*} (components : Finset ι)
    (half : ι → ℕ) (valuation : ℕ)
    (hnonempty : components.Nonempty)
    (hpositive : ∀ i ∈ components, 0 < half i)
    (halign : ∀ i ∈ components,
      (2 * half i).factorization 2 = valuation) :
    let total := components.lcm (fun i => 2 * half i)
    ∀ i ∈ components, (total / 2) % (2 * half i) = half i := by
  dsimp
  let period := fun i => 2 * half i
  let total := components.lcm period
  have hperiod : ∀ i ∈ components, 0 < period i := by
    intro i hi
    have := hpositive i hi
    dsimp [period]
    omega
  have htotal : 0 < total := by
    apply Nat.pos_of_ne_zero
    intro hz
    obtain ⟨i, hi, hzero⟩ := (Finset.lcm_eq_zero_iff).mp hz
    exact (Nat.ne_of_gt (hperiod i hi)) hzero
  have htotalVal : total.factorization 2 = valuation :=
    finset_lcm_common_two_valuation components period valuation
      hperiod halign hnonempty
  apply family_mirror_time_at_half_common_multiple components half total htotal
    hpositive
  · intro i hi
    exact Finset.dvd_lcm hi
  · intro i hi
    exact (halign i hi).trans htotalVal.symm

/-- A modular mirror equation is equivalent to divisibility of `base^steps+1`. -/
theorem modular_mirror_iff_dvd (modulus base steps : ℕ) :
    (base : ZMod modulus) ^ steps = -1 ↔ modulus ∣ base ^ steps + 1 := by
  have h := ZMod.natCast_eq_zero_iff (base ^ steps + 1) modulus
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, eq_neg_iff_add_eq_zero] using h

/-- Pairwise-coprime components mirror simultaneously exactly when their product mirrors. -/
theorem product_modulus_mirror_iff_components {ι : Type*}
    (components : Finset ι) (moduli : ι → ℕ)
    (hcoprime : Set.Pairwise (↑components) (Nat.Coprime.onFun moduli))
    (base steps : ℕ) :
    let modulus := ∏ i ∈ components, moduli i
    (base : ZMod modulus) ^ steps = -1 ↔
      ∀ i ∈ components, (base : ZMod (moduli i)) ^ steps = -1 := by
  dsimp
  simp_rw [modular_mirror_iff_dvd]
  rw [← Finset.lcm_eq_prod hcoprime, Finset.lcm_dvd_iff]

/-- The manuscript's local-reachability assumption yields the exact half-order data. -/
theorem source_local_mirror_half_data (modulus base : ℕ) [NeZero modulus]
    (hmodulus : 2 < modulus) (hcoprime : Nat.Coprime base modulus)
    (hreach : ∃ steps : ℕ, (base : ZMod modulus) ^ steps = -1) :
    let unit := ZMod.unitOfCoprime base hcoprime
    let half := orderOf unit / 2
    0 < half ∧ orderOf unit = 2 * half ∧
      (base : ZMod modulus) ^ half = -1 := by
  dsimp
  let unit := ZMod.unitOfCoprime base hcoprime
  obtain ⟨steps, hreach⟩ := hreach
  have hunit : unit ^ steps = -1 := by
    apply Units.ext
    simpa [unit, ZMod.coe_unitOfCoprime] using hreach
  obtain ⟨half, hpositive, horder, hhalf⟩ :=
    zmod_reachable_mirror_is_half_period modulus hmodulus unit steps hunit
  have hquotient : orderOf unit / 2 = half := by
    rw [horder]
    exact Nat.mul_div_cancel_left half (by decide : 0 < 2)
  rw [hquotient]
  refine ⟨hpositive, horder, ?_⟩
  have hval := congrArg (fun u : (ZMod modulus)ˣ => (u : ZMod modulus)) hhalf
  simpa [unit, ZMod.coe_unitOfCoprime] using hval

/-- Source-matched sufficiency for a finite family of nontrivial coprime components. -/
theorem source_family_mirror_at_half_lcm {ι : Type*} [Fintype ι] [Nonempty ι]
    (moduli : ι → ℕ) (base : ℕ)
    (hmoduli : ∀ i, 2 < moduli i)
    (hpairwise : Set.Pairwise (↑(Finset.univ : Finset ι))
      (Nat.Coprime.onFun moduli))
    (hbase : ∀ i, Nat.Coprime base (moduli i))
    (hreach : ∀ i, ∃ steps : ℕ, (base : ZMod (moduli i)) ^ steps = -1)
    (valuation : ℕ)
    (halign : ∀ i,
      (orderOf (ZMod.unitOfCoprime base (hbase i))).factorization 2 = valuation) :
    let orderLCM := (Finset.univ : Finset ι).lcm
      (fun i => orderOf (ZMod.unitOfCoprime base (hbase i)))
    (base : ZMod (∏ i : ι, moduli i)) ^ (orderLCM / 2) = -1 := by
  classical
  dsimp
  let unit (i : ι) := ZMod.unitOfCoprime base (hbase i)
  let half (i : ι) := orderOf (unit i) / 2
  have hdata (i : ι) :
      0 < half i ∧ orderOf (unit i) = 2 * half i ∧
        (base : ZMod (moduli i)) ^ (half i) = -1 := by
    haveI : NeZero (moduli i) := ⟨by have hh := hmoduli i; omega⟩
    exact source_local_mirror_half_data (moduli i) base
      (hmoduli i) (hbase i) (hreach i)
  have hpositive : ∀ i ∈ (Finset.univ : Finset ι), 0 < half i := by
    intro i _
    exact (hdata i).1
  have hvaluations : ∀ i ∈ (Finset.univ : Finset ι),
      (2 * half i).factorization 2 = valuation := by
    intro i _
    rw [← (hdata i).2.1]
    exact halign i
  let total := (Finset.univ : Finset ι).lcm (fun i => 2 * half i)
  have htimes := family_mirror_time_at_half_lcm
    (Finset.univ : Finset ι) half valuation
    Finset.univ_nonempty hpositive hvaluations
  have htotal : total = (Finset.univ : Finset ι).lcm
      (fun i => orderOf (unit i)) := by
    have hfun : (fun i => 2 * half i) = (fun i => orderOf (unit i)) := by
      funext i
      exact (hdata i).2.1.symm
    exact congrArg (fun f : ι → ℕ => (Finset.univ : Finset ι).lcm f) hfun
  rw [← htotal]
  apply (product_modulus_mirror_iff_components
    (Finset.univ : Finset ι) moduli hpairwise base (total / 2)).mpr
  intro i _
  have hunitHalf : (unit i) ^ (half i) = -1 := by
    apply Units.ext
    simpa [unit, ZMod.coe_unitOfCoprime] using (hdata i).2.2
  haveI : NeZero (moduli i) := ⟨by have hh := hmoduli i; omega⟩
  have hunitTime : (unit i) ^ (total / 2) = -1 :=
    (zmod_unit_mirror_times (moduli i) (unit i) (half i)
      (hdata i).2.1 (hdata i).1 hunitHalf (total / 2)).mpr
      (htimes i (Finset.mem_univ i))
  have hval := congrArg (fun u : (ZMod (moduli i))ˣ => (u : ZMod (moduli i)))
    hunitTime
  simpa [unit, ZMod.coe_unitOfCoprime] using hval

/-- Global mirror reachability is equivalent to matching positive two-adic local periods. -/
theorem source_family_mirror_criterion {ι : Type*} [Fintype ι] [Nonempty ι]
    (moduli : ι → ℕ) (base : ℕ)
    (hmoduli : ∀ i, 2 < moduli i)
    (hpairwise : Set.Pairwise (↑(Finset.univ : Finset ι))
      (Nat.Coprime.onFun moduli))
    (hbase : ∀ i, Nat.Coprime base (moduli i))
    (hreach : ∀ i, ∃ steps : ℕ, (base : ZMod (moduli i)) ^ steps = -1) :
    (∃ steps : ℕ,
      (base : ZMod (∏ i : ι, moduli i)) ^ steps = -1) ↔
      ∃ valuation : ℕ, 0 < valuation ∧
        ∀ i, (orderOf (ZMod.unitOfCoprime base (hbase i))).factorization 2 =
          valuation := by
  classical
  constructor
  · rintro ⟨steps, hglobal⟩
    refine ⟨steps.factorization 2 + 1, by omega, ?_⟩
    intro i
    have hlocal := (product_modulus_mirror_iff_components
      (Finset.univ : Finset ι) moduli hpairwise base steps).mp hglobal
      i (Finset.mem_univ i)
    haveI : NeZero (moduli i) := ⟨by have hh := hmoduli i; omega⟩
    let unit := ZMod.unitOfCoprime base (hbase i)
    let half := orderOf unit / 2
    have hdata := source_local_mirror_half_data (moduli i) base
      (hmoduli i) (hbase i) (hreach i)
    have hunitHalf : unit ^ half = -1 := by
      apply Units.ext
      simpa [unit, ZMod.coe_unitOfCoprime] using hdata.2.2
    have hunitTime : unit ^ steps = -1 := by
      apply Units.ext
      simpa [unit, ZMod.coe_unitOfCoprime] using hlocal
    have htime := (zmod_unit_mirror_times (moduli i) unit half
      hdata.2.1 hdata.1 hunitHalf steps).mp hunitTime
    have hvalue := half_period_full_two_valuation half steps hdata.1 htime
    rw [← hdata.2.1] at hvalue
    exact hvalue
  · rintro ⟨valuation, _, halign⟩
    let orderLCM := (Finset.univ : Finset ι).lcm
      (fun i => orderOf (ZMod.unitOfCoprime base (hbase i)))
    exact ⟨orderLCM / 2,
      source_family_mirror_at_half_lcm moduli base hmoduli hpairwise hbase hreach
        valuation halign⟩

/-- A coprime factor two imposes no extra mirror condition for an odd base. -/
theorem optional_two_mirror_iff (remaining base steps : ℕ)
    (hcoprime : Nat.Coprime 2 remaining) (hbaseOdd : Odd base) :
    (base : ZMod (2 * remaining)) ^ steps = -1 ↔
      (base : ZMod remaining) ^ steps = -1 := by
  rw [modular_mirror_iff_dvd, modular_mirror_iff_dvd,
    ← hcoprime.lcm_eq_mul]
  change (GCDMonoid.lcm (2 : ℕ) remaining ∣ base ^ steps + 1) ↔
    remaining ∣ base ^ steps + 1
  rw [lcm_dvd_iff]
  have htwo : 2 ∣ base ^ steps + 1 := by
    have hpow : Odd (base ^ steps) := hbaseOdd.pow
    obtain ⟨k, hk⟩ := hpow
    refine ⟨k + 1, ?_⟩
    omega
  simp [htwo]

/-- Source criterion when the prime-power factorization also contains one factor two. -/
theorem source_family_mirror_criterion_with_two {ι : Type*} [Fintype ι] [Nonempty ι]
    (moduli : ι → ℕ) (base : ℕ)
    (hmoduli : ∀ i, 2 < moduli i)
    (hpairwise : Set.Pairwise (↑(Finset.univ : Finset ι))
      (Nat.Coprime.onFun moduli))
    (hbase : ∀ i, Nat.Coprime base (moduli i))
    (hreach : ∀ i, ∃ steps : ℕ, (base : ZMod (moduli i)) ^ steps = -1)
    (htwo : Nat.Coprime 2 (∏ i : ι, moduli i)) (hbaseOdd : Odd base) :
    (∃ steps : ℕ,
      (base : ZMod (2 * ∏ i : ι, moduli i)) ^ steps = -1) ↔
      ∃ valuation : ℕ, 0 < valuation ∧
        ∀ i, (orderOf (ZMod.unitOfCoprime base (hbase i))).factorization 2 =
          valuation := by
  have hcore := source_family_mirror_criterion moduli base hmoduli
    hpairwise hbase hreach
  constructor
  · rintro ⟨steps, hglobal⟩
    exact hcore.mp ⟨steps,
      (optional_two_mirror_iff _ base steps htwo hbaseOdd).mp hglobal⟩
  · intro halign
    obtain ⟨steps, hmirror⟩ := hcore.mpr halign
    exact ⟨steps, (optional_two_mirror_iff _ base steps htwo hbaseOdd).mpr hmirror⟩

/-- With an ignored factor two, the printed `L/2` still gives the global mirror. -/
theorem source_family_mirror_at_half_lcm_with_two {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (moduli : ι → ℕ) (base : ℕ)
    (hmoduli : ∀ i, 2 < moduli i)
    (hpairwise : Set.Pairwise (↑(Finset.univ : Finset ι))
      (Nat.Coprime.onFun moduli))
    (hbase : ∀ i, Nat.Coprime base (moduli i))
    (hreach : ∀ i, ∃ steps : ℕ, (base : ZMod (moduli i)) ^ steps = -1)
    (htwo : Nat.Coprime 2 (∏ i : ι, moduli i)) (hbaseOdd : Odd base)
    (valuation : ℕ)
    (halign : ∀ i,
      (orderOf (ZMod.unitOfCoprime base (hbase i))).factorization 2 = valuation) :
    let orderLCM := (Finset.univ : Finset ι).lcm
      (fun i => orderOf (ZMod.unitOfCoprime base (hbase i)))
    (base : ZMod (2 * ∏ i : ι, moduli i)) ^ (orderLCM / 2) = -1 := by
  dsimp
  exact (optional_two_mirror_iff _ base _ htwo hbaseOdd).mpr
    (source_family_mirror_at_half_lcm moduli base hmoduli hpairwise
      hbase hreach valuation halign)

/-- The source's single unit condition supplies each local unit condition. -/
theorem global_coprime_gives_local_units {ι : Type*} [Fintype ι]
    (moduli : ι → ℕ) (base : ℕ)
    (hglobal : Nat.Coprime base (∏ i : ι, moduli i)) :
    ∀ i, Nat.Coprime base (moduli i) := by
  intro i
  exact Nat.Coprime.of_dvd_right
    (Finset.dvd_prod_of_mem moduli (Finset.mem_univ i)) hglobal

/-- A global unit base is odd when the factorization has an ignored factor two. -/
theorem global_coprime_with_two_gives_odd {ι : Type*} [Fintype ι]
    (moduli : ι → ℕ) (base : ℕ)
    (hglobal : Nat.Coprime base (2 * ∏ i : ι, moduli i)) :
    Odd base := by
  have htwo : Nat.Coprime base 2 :=
    Nat.Coprime.of_dvd_right (dvd_mul_right 2 _) hglobal
  exact Nat.coprime_two_right.mp htwo

/-- The exact source unit hypothesis, for a factorization without a lone factor two. -/
theorem source_mirror_criterion_of_global_unit {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (moduli : ι → ℕ) (base : ℕ)
    (hmoduli : ∀ i, 2 < moduli i)
    (hpairwise : Set.Pairwise (↑(Finset.univ : Finset ι))
      (Nat.Coprime.onFun moduli))
    (hglobal : Nat.Coprime base (∏ i : ι, moduli i))
    (hreach : ∀ i, ∃ steps : ℕ, (base : ZMod (moduli i)) ^ steps = -1) :
    let localUnit i := ZMod.unitOfCoprime base
      (global_coprime_gives_local_units moduli base hglobal i)
    (∃ steps : ℕ,
      (base : ZMod (∏ i : ι, moduli i)) ^ steps = -1) ↔
      ∃ valuation : ℕ, 0 < valuation ∧
        ∀ i, (orderOf (localUnit i)).factorization 2 = valuation := by
  dsimp
  exact source_family_mirror_criterion moduli base hmoduli hpairwise
    (global_coprime_gives_local_units moduli base hglobal) hreach

/-- The exact source unit hypothesis, when the factorization has a lone factor two. -/
theorem source_mirror_criterion_of_global_unit_with_two {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (moduli : ι → ℕ) (base : ℕ)
    (hmoduli : ∀ i, 2 < moduli i)
    (hpairwise : Set.Pairwise (↑(Finset.univ : Finset ι))
      (Nat.Coprime.onFun moduli))
    (htwo : Nat.Coprime 2 (∏ i : ι, moduli i))
    (hglobal : Nat.Coprime base (2 * ∏ i : ι, moduli i))
    (hreach : ∀ i, ∃ steps : ℕ, (base : ZMod (moduli i)) ^ steps = -1) :
    let localUnit i := ZMod.unitOfCoprime base
      (global_coprime_gives_local_units moduli base
        (Nat.Coprime.of_dvd_right (dvd_mul_left _ 2) hglobal) i)
    (∃ steps : ℕ,
      (base : ZMod (2 * ∏ i : ι, moduli i)) ^ steps = -1) ↔
      ∃ valuation : ℕ, 0 < valuation ∧
        ∀ i, (orderOf (localUnit i)).factorization 2 = valuation := by
  dsimp
  let hrest : Nat.Coprime base (∏ i : ι, moduli i) :=
    Nat.Coprime.of_dvd_right (dvd_mul_left _ 2) hglobal
  exact source_family_mirror_criterion_with_two moduli base hmoduli hpairwise
    (global_coprime_gives_local_units moduli base hrest) hreach htwo
    (global_coprime_with_two_gives_odd moduli base hglobal)

/-- Under the source unit hypothesis, the synchronized mirror occurs at `L/2`. -/
theorem source_mirror_at_half_lcm_of_global_unit {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (moduli : ι → ℕ) (base : ℕ)
    (hmoduli : ∀ i, 2 < moduli i)
    (hpairwise : Set.Pairwise (↑(Finset.univ : Finset ι))
      (Nat.Coprime.onFun moduli))
    (hglobal : Nat.Coprime base (∏ i : ι, moduli i))
    (hreach : ∀ i, ∃ steps : ℕ, (base : ZMod (moduli i)) ^ steps = -1)
    (valuation : ℕ)
    (halign : ∀ i,
      (orderOf (ZMod.unitOfCoprime base
        (global_coprime_gives_local_units moduli base hglobal i))).factorization 2 =
          valuation) :
    let orderLCM := (Finset.univ : Finset ι).lcm
      (fun i => orderOf (ZMod.unitOfCoprime base
        (global_coprime_gives_local_units moduli base hglobal i)))
    (base : ZMod (∏ i : ι, moduli i)) ^ (orderLCM / 2) = -1 := by
  exact source_family_mirror_at_half_lcm moduli base hmoduli hpairwise
    (global_coprime_gives_local_units moduli base hglobal) hreach valuation halign

/-- The same `L/2` conclusion with the ignored factor two in the modulus. -/
theorem source_mirror_at_half_lcm_of_global_unit_with_two {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (moduli : ι → ℕ) (base : ℕ)
    (hmoduli : ∀ i, 2 < moduli i)
    (hpairwise : Set.Pairwise (↑(Finset.univ : Finset ι))
      (Nat.Coprime.onFun moduli))
    (htwo : Nat.Coprime 2 (∏ i : ι, moduli i))
    (hglobal : Nat.Coprime base (2 * ∏ i : ι, moduli i))
    (hreach : ∀ i, ∃ steps : ℕ, (base : ZMod (moduli i)) ^ steps = -1)
    (valuation : ℕ)
    (halign : ∀ i,
      (orderOf (ZMod.unitOfCoprime base
        (global_coprime_gives_local_units moduli base
          (Nat.Coprime.of_dvd_right (dvd_mul_left _ 2) hglobal) i))).factorization 2 =
            valuation) :
    let orderLCM := (Finset.univ : Finset ι).lcm
      (fun i => orderOf (ZMod.unitOfCoprime base
        (global_coprime_gives_local_units moduli base
          (Nat.Coprime.of_dvd_right (dvd_mul_left _ 2) hglobal) i)))
    (base : ZMod (2 * ∏ i : ι, moduli i)) ^ (orderLCM / 2) = -1 := by
  exact source_family_mirror_at_half_lcm_with_two moduli base hmoduli hpairwise
    (global_coprime_gives_local_units moduli base
      (Nat.Coprime.of_dvd_right (dvd_mul_left _ 2) hglobal)) hreach htwo
    (global_coprime_with_two_gives_odd moduli base hglobal) valuation halign

end Continuance.NumberOcean
