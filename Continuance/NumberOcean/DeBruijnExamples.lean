import Continuance.NumberOcean.EventuallyPeriodicSeries
import Continuance.NumberOcean.DirectedEuler
import Mathlib.Tactic
import Mathlib.Data.Nat.Digits.Lemmas

/-! PUB01 lines 455–467: de Bruijn graph arithmetic and printed binary cycles. -/

namespace Continuance.NumberOcean

def binaryOrderThreeState (index : ZMod 8) : Fin 255 :=
  ⟨(23 * 2 ^ index.val) % 255, Nat.mod_lt _ (by decide)⟩

theorem binary_order_three_cycle : IsDigitCycle 2 binaryOrderThreeState := by
  intro index
  fin_cases index <;> decide

theorem binary_order_three_printed_word :
    wordValue 255 2 8 (binaryOrderThreeState 0) = 23 := by decide

theorem binary_order_three_states_nodup :
    ((List.range 8).map (fun n => (binaryOrderThreeState (n : ZMod 8)).val)).Nodup := by decide

theorem binary_order_three_digits :
    (List.range 8).map (fun n => wordValue 255 2 1 (binaryOrderThreeState (n : ZMod 8))) =
      [0,0,0,1,0,1,1,1] := by decide

theorem binary_order_three_windows :
    (List.range 8).map (fun n => wordValue 255 2 3 (binaryOrderThreeState (n : ZMod 8))) =
      [0,1,2,5,3,7,6,4] := by decide

theorem binary_order_three_windows_complete :
    (((List.range 8).map (fun n => wordValue 255 2 3 (binaryOrderThreeState (n : ZMod 8)))).toFinset) =
      Finset.range 8 := by decide

def binaryOrderFourState (index : ZMod 16) : Fin 65535 :=
  ⟨(2479 * 2 ^ index.val) % 65535, Nat.mod_lt _ (by decide)⟩

theorem binary_order_four_cycle : IsDigitCycle 2 binaryOrderFourState := by
  intro index
  fin_cases index <;> decide

theorem binary_order_four_printed_word :
    wordValue 65535 2 16 (binaryOrderFourState 0) = 2479 := by decide

theorem binary_order_four_states_nodup :
    ((List.range 16).map (fun n => (binaryOrderFourState (n : ZMod 16)).val)).Nodup := by decide

theorem binary_order_four_digits :
    (List.range 16).map (fun n => wordValue 65535 2 1 (binaryOrderFourState (n : ZMod 16))) =
      [0,0,0,0,1,0,0,1,1,0,1,0,1,1,1,1] := by decide

theorem binary_order_four_windows :
    (List.range 16).map (fun n => wordValue 65535 2 4 (binaryOrderFourState (n : ZMod 16))) =
      [0,1,2,4,9,3,6,13,10,5,11,7,15,14,12,8] := by decide

theorem binary_order_four_windows_complete :
    (((List.range 16).map (fun n => wordValue 65535 2 4 (binaryOrderFourState (n : ZMod 16)))).toFinset) =
      Finset.range 16 := by decide


section Graph

variable (base width : ℕ) (hbase : 1 < base)

def debruijnPrefix (edge : Fin (base ^ (width + 1))) : Fin (base ^ width) :=
  ⟨edge.val / base, by
    have hb : 0 < base := by omega
    have hpow : base ^ (width + 1) = base ^ width * base := by ring
    have hlt : edge.val < base ^ width * base := by
      simpa only [← hpow] using edge.isLt
    exact (Nat.div_lt_iff_lt_mul hb).2 (by simpa [Nat.mul_comm] using hlt)⟩

def debruijnSuffix (edge : Fin (base ^ (width + 1))) : Fin (base ^ width) :=
  ⟨edge.val % base ^ width, Nat.mod_lt _ (pow_pos (by omega) _)⟩

def debruijnOutgoing (vertex : Fin (base ^ width)) (digit : Fin base) :
    Fin (base ^ (width + 1)) :=
  ⟨base * vertex.val + digit.val, by
    have hpow : base ^ (width + 1) = base * base ^ width := by ring
    rw [hpow]
    have hv := vertex.isLt
    have hd := digit.isLt
    nlinarith⟩

def debruijnIncoming (digit : Fin base) (vertex : Fin (base ^ width)) :
    Fin (base ^ (width + 1)) :=
  ⟨digit.val * base ^ width + vertex.val, by
    have hpow : base ^ (width + 1) = base * base ^ width := by ring
    rw [hpow]
    have hv := vertex.isLt
    have hd := digit.isLt
    have hpositive : 0 < base ^ width := pow_pos (by omega) _
    nlinarith⟩

theorem debruijn_outgoing_prefix (vertex : Fin (base ^ width)) (digit : Fin base) :
    debruijnPrefix base width hbase (debruijnOutgoing base width vertex digit) = vertex := by
  apply Fin.ext
  simp only [debruijnPrefix, debruijnOutgoing]
  simp [Nat.mul_add_div (by omega : 0 < base), Nat.div_eq_of_lt digit.isLt]

theorem debruijn_incoming_suffix (digit : Fin base) (vertex : Fin (base ^ width)) :
    debruijnSuffix base width hbase (debruijnIncoming base width hbase digit vertex) = vertex := by
  apply Fin.ext
  simp only [debruijnSuffix, debruijnIncoming]
  simp [Nat.add_mod, Nat.mod_eq_of_lt vertex.isLt]


def debruijnOutgoingEquiv (vertex : Fin (base ^ width)) :
    Fin base ≃ {edge : Fin (base ^ (width + 1)) // debruijnPrefix base width hbase edge = vertex} where
  toFun digit := ⟨debruijnOutgoing base width vertex digit,
    debruijn_outgoing_prefix base width hbase vertex digit⟩
  invFun edge := ⟨edge.val.val % base, Nat.mod_lt _ (by omega)⟩
  left_inv digit := by
    apply Fin.ext
    simp [debruijnOutgoing, Nat.add_mod, Nat.mod_eq_of_lt digit.isLt]
  right_inv edge := by
    apply Subtype.ext
    apply Fin.ext
    have hhead : edge.val.val / base = vertex.val := by
      simpa [debruijnPrefix] using congrArg Fin.val edge.property
    have hdiv := Nat.mod_add_div edge.val.val base
    rw [hhead] at hdiv
    simp only [debruijnOutgoing]
    omega

theorem debruijn_outdegree (vertex : Fin (base ^ width)) :
    Fintype.card {edge : Fin (base ^ (width + 1)) //
      debruijnPrefix base width hbase edge = vertex} = base := by
  simpa using Fintype.card_congr (debruijnOutgoingEquiv base width hbase vertex).symm


def debruijnIncomingEquiv (vertex : Fin (base ^ width)) :
    Fin base ≃ {edge : Fin (base ^ (width + 1)) // debruijnSuffix base width hbase edge = vertex} where
  toFun digit := ⟨debruijnIncoming base width hbase digit vertex,
    debruijn_incoming_suffix base width hbase digit vertex⟩
  invFun edge := ⟨edge.val.val / base ^ width, by
    have hp : 0 < base ^ width := pow_pos (by omega) _
    have hlt : edge.val.val < base * base ^ width := by
      simpa only [pow_succ, Nat.mul_comm] using edge.val.isLt
    exact (Nat.div_lt_iff_lt_mul hp).2 hlt⟩
  left_inv digit := by
    apply Fin.ext
    have hp : 0 < base ^ width := pow_pos (by omega) _
    change (digit.val * base ^ width + vertex.val) / base ^ width = digit.val
    rw [Nat.mul_comm digit.val (base ^ width), Nat.mul_add_div hp,
      Nat.div_eq_of_lt vertex.isLt, Nat.add_zero]
  right_inv edge := by
    apply Subtype.ext
    apply Fin.ext
    have htail : edge.val.val % base ^ width = vertex.val := by
      simpa [debruijnSuffix] using congrArg Fin.val edge.property
    have hdiv := Nat.mod_add_div edge.val.val (base ^ width)
    rw [htail] at hdiv
    simp only [debruijnIncoming]
    nlinarith

theorem debruijn_indegree (vertex : Fin (base ^ width)) :
    Fintype.card {edge : Fin (base ^ (width + 1)) //
      debruijnSuffix base width hbase edge = vertex} = base := by
  simpa using Fintype.card_congr (debruijnIncomingEquiv base width hbase vertex).symm


/-- Any nonmaximal padded word has itself as a period under its standard denominator. -/
theorem rational_word_realization (base length word : ℕ)
    (hbase : 1 < base) (hlength : 0 < length)
    (hword : word < base ^ length - 1) :
    wordSuccessor (base ^ length - 1) base length
      ⟨word, hword⟩ = ⟨word, hword⟩ ∧
    wordValue (base ^ length - 1) base length
      ⟨word, hword⟩ = word := by
  have hpow : 1 < base ^ length := one_lt_pow' hbase (by omega)
  let q := base ^ length - 1
  have hq : 0 < q := by dsimp [q]; omega
  have hpowEq : base ^ length = q + 1 := by dsimp [q]; omega
  have hwq : word < q := hword
  constructor
  · apply Fin.ext
    change (base ^ length * word) % q = word
    rw [hpowEq, add_mul, Nat.add_mod, Nat.mul_mod_right]
    simp [Nat.mod_eq_of_lt hwq]
  · change (base ^ length * word) / q = word
    rw [hpowEq, add_mul, one_mul, Nat.add_comm (q * word), Nat.mul_comm q word,
      Nat.add_mul_div_right word word hq]
    simp [Nat.div_eq_of_lt hwq]


/-- A bijection from cyclic positions to all length-m words fixes the cycle size. -/
theorem complete_windows_length {cycleLength base order : ℕ} [NeZero cycleLength]
    (windows : ZMod cycleLength → Fin (base ^ order))
    (hcomplete : Function.Bijective windows) :
    cycleLength = base ^ order := by
  have hcard := Fintype.card_congr (Equiv.ofBijective windows hcomplete)
  simpa using hcard

/-- No nonzero circular shift preserves every window of a de Bruijn cycle. -/
theorem complete_windows_no_short_shift {cycleLength words : ℕ} [NeZero cycleLength]
    (windows : ZMod cycleLength → Fin words) (hinjective : Function.Injective windows)
    (shift : ZMod cycleLength) (hshift : ∀ position, windows (position + shift) = windows position) :
    shift = 0 := by
  have h := hinjective (hshift 0)
  simpa using h


/-- Read the circular block of actual symbols beginning at a position. -/
def cyclicWindowDigits {cycleLength base : ℕ}
    (digits : ZMod cycleLength → Fin base) (order : ℕ)
    (position : ZMod cycleLength) : List (Fin base) :=
  (List.range order).map (fun offset => digits (position + (offset : ZMod cycleLength)))

/-- Distinct cyclic windows rule out a shorter period of the underlying symbols. -/
theorem cyclic_windows_forbid_digit_shift {cycleLength base : ℕ} [NeZero cycleLength]
    (digits : ZMod cycleLength → Fin base) (order : ℕ)
    (hinjective : Function.Injective (cyclicWindowDigits digits order))
    (shift : ZMod cycleLength)
    (hperiod : ∀ position, digits (position + shift) = digits position) :
    shift = 0 := by
  have hwindow : ∀ position,
      cyclicWindowDigits digits order (position + shift) =
        cyclicWindowDigits digits order position := by
    intro position
    unfold cyclicWindowDigits
    apply List.map_congr_left
    intro offset hoffset
    simpa only [add_assoc, add_comm, add_left_comm] using
      hperiod (position + (offset : ZMod cycleLength))
  have hzero := hinjective (hwindow 0)
  simpa using hzero


end Graph

/-- The numeric state after appending each digit and retaining a fixed window. -/
def appendDigitsNat (base modulus : ℕ) (start : ℕ) (digits : List ℕ) : ℕ :=
  digits.foldl (fun state digit => (base * state + digit) % modulus) start

theorem appendDigitsNat_formula (base modulus start : ℕ) (hmodulus : 0 < modulus)
    (hstart : start < modulus) (digits : List ℕ) :
    appendDigitsNat base modulus start digits =
      (base ^ digits.length * start + Nat.ofDigits base digits.reverse) % modulus := by
  induction digits generalizing start with
  | nil =>
      simp [appendDigitsNat, Nat.mod_eq_of_lt hstart]
  | cons digit rest ih =>
      rw [appendDigitsNat, List.foldl_cons]
      change appendDigitsNat base modulus ((base * start + digit) % modulus) rest = _
      rw [ih _ (Nat.mod_lt _ hmodulus)]
      rw [Nat.ofDigits_reverse_cons]
      simp only [List.length_cons, pow_succ]
      -- both sides differ only by moving a modulo through multiplication
      calc
        (base ^ rest.length * ((base * start + digit) % modulus) +
            Nat.ofDigits base rest.reverse) % modulus =
          (base ^ rest.length * (base * start + digit) +
            Nat.ofDigits base rest.reverse) % modulus := by
              simp [Nat.add_mod, Nat.mul_mod]
        _ = (base ^ (rest.length + 1) * start +
              (Nat.ofDigits base rest.reverse + base ^ rest.length * digit)) % modulus := by
              congr 1
              ring


theorem append_target_digits_reaches (base width : ℕ) (hbase : 1 < base)
    (start target : Fin (base ^ width)) :
    appendDigitsNat base (base ^ width) start.val
      (Nat.digitsAppend base width target.val).reverse = target.val := by
  have hmodulus : 0 < base ^ width := pow_pos (by omega) _
  rw [appendDigitsNat_formula base (base ^ width) start.val hmodulus start.isLt]
  rw [List.length_reverse, Nat.length_digitsAppend hbase width target.isLt,
    List.reverse_reverse]
  have hdigit : Nat.ofDigits base (Nat.digitsAppend base width target.val) = target.val := by
    simp [Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  rw [hdigit]
  simp [Nat.add_mod, Nat.mod_eq_of_lt target.isLt]


def debruijnStep (base width : ℕ) (hbase : 1 < base)
    (vertex : Fin (base ^ width)) (digit : Fin base) : Fin (base ^ width) :=
  debruijnSuffix base width hbase (debruijnOutgoing base width vertex digit)

theorem debruijnStep_val (base width : ℕ) (hbase : 1 < base)
    (vertex : Fin (base ^ width)) (digit : Fin base) :
    (debruijnStep base width hbase vertex digit).val =
      (base * vertex.val + digit.val) % base ^ width := rfl

/-- Walk using a concrete outgoing edge for each symbol. -/
def debruijnPath (base width : ℕ) (hbase : 1 < base)
    (start : Fin (base ^ width)) (digits : List ℕ) : Fin (base ^ width) :=
  digits.foldl (fun vertex digit =>
    debruijnStep base width hbase vertex ⟨digit % base, Nat.mod_lt _ (by omega)⟩) start

theorem debruijnPath_val (base width : ℕ) (hbase : 1 < base)
    (start : Fin (base ^ width)) (digits : List ℕ)
    (hdigits : ∀ digit ∈ digits, digit < base) :
    (debruijnPath base width hbase start digits).val =
      appendDigitsNat base (base ^ width) start.val digits := by
  induction digits generalizing start with
  | nil => simp [debruijnPath, appendDigitsNat]
  | cons digit rest ih =>
      have hdigit : digit < base := hdigits digit (by simp)
      have hrest : ∀ d ∈ rest, d < base := by
        intro d hd
        exact hdigits d (by simp [hd])
      simp only [debruijnPath, List.foldl_cons, appendDigitsNat]
      change (debruijnPath base width hbase
        (debruijnStep base width hbase start ⟨digit % base, Nat.mod_lt _ (by omega)⟩)
        rest).val =
        appendDigitsNat base (base ^ width) ((base * start.val + digit) % base ^ width) rest
      rw [ih _ hrest]
      congr 1
      rw [debruijnStep_val]
      simp [Nat.mod_eq_of_lt hdigit]

theorem debruijn_target_route (base width : ℕ) (hbase : 1 < base)
    (start target : Fin (base ^ width)) :
    debruijnPath base width hbase start
      (Nat.digitsAppend base width target.val).reverse = target := by
  apply Fin.ext
  rw [debruijnPath_val base width hbase start _]
  · exact append_target_digits_reaches base width hbase start target
  · intro digit hdigit
    exact Nat.lt_of_mem_digitsAppend hbase width digit
      (List.mem_reverse.mp hdigit)

/-- Each symbol-appending calculation is an actual walk through graph edges. -/
theorem debruijn_path_has_walk (base width : ℕ) (hbase : 1 < base)
    (start : Fin (base ^ width)) (digits : List ℕ) :
    ∃ route : List (Fin (base ^ (width + 1))),
      DirectedWalk (debruijnPrefix base width hbase)
        (debruijnSuffix base width hbase) start route
        (debruijnPath base width hbase start digits) := by
  induction digits generalizing start with
  | nil =>
      exact ⟨[], by simpa [debruijnPath] using
        (DirectedWalk.nil start : DirectedWalk
          (debruijnPrefix base width hbase) (debruijnSuffix base width hbase)
          start [] start)⟩
  | cons digit rest ih =>
      let symbol : Fin base := ⟨digit % base, Nat.mod_lt _ (by omega)⟩
      let edge := debruijnOutgoing base width start symbol
      obtain ⟨route, hroute⟩ := ih (debruijnStep base width hbase start symbol)
      refine ⟨edge :: route, ?_⟩
      simpa only [debruijnPath, List.foldl_cons] using
        (DirectedWalk.cons edge route
          (debruijn_outgoing_prefix base width hbase start symbol) hroute)

/-- The padded-word graph has a closed trail containing every order-m word once. -/
theorem debruijn_euler_circuit (base width : ℕ) (hbase : 1 < base)
    (start : Fin (base ^ width)) :
    ∃ circuit : List (Fin (base ^ (width + 1))), circuit.Nodup ∧
      DirectedWalk (debruijnPrefix base width hbase)
        (debruijnSuffix base width hbase) start circuit start ∧
      ∀ edge : Fin (base ^ (width + 1)), edge ∈ circuit := by
  apply finite_directed_euler_circuit
    (debruijnPrefix base width hbase) (debruijnSuffix base width hbase) start
  · intro vertex
    have hout :
        (Finset.univ.filter fun edge : Fin (base ^ (width + 1)) =>
          debruijnPrefix base width hbase edge = vertex).card = base := by
      simpa only [Fintype.card_subtype] using
        debruijn_outdegree base width hbase vertex
    have hin :
        (Finset.univ.filter fun edge : Fin (base ^ (width + 1)) =>
          debruijnSuffix base width hbase edge = vertex).card = base := by
      simpa only [Fintype.card_subtype] using
        debruijn_indegree base width hbase vertex
    omega
  · intro vertex
    obtain ⟨route, hroute⟩ := debruijn_path_has_walk base width hbase start
      (Nat.digitsAppend base width vertex.val).reverse
    rw [debruijn_target_route base width hbase start vertex] at hroute
    exact ⟨route, hroute⟩



theorem debruijn_edge_step (base width : ℕ) (hbase : 1 < base)
    (earlier later : Fin (base ^ (width + 1)))
    (hadj : debruijnSuffix base width hbase earlier =
      debruijnPrefix base width hbase later) :
    (base * earlier.val + later.val % base) % base ^ (width + 1) = later.val := by
  have hprefix : later.val / base = earlier.val % base ^ width := by
    simpa [debruijnSuffix, debruijnPrefix] using (congrArg Fin.val hadj).symm
  have hdiv := Nat.mod_add_div later.val base
  have hpow : base ^ (width + 1) = base * base ^ width := by ring
  have hmod : (base * earlier.val + later.val % base) % (base * base ^ width) =
      (base * (earlier.val % base ^ width) + later.val % base) % (base * base ^ width) := by
    simp only [Nat.add_mod, Nat.mul_mod_mul_left, Nat.mod_mod]
  have hval : base * (later.val / base) + later.val % base = later.val := by omega
  have htarget : (base * earlier.val + later.val % base) % (base * base ^ width) = later.val := by
    rw [hmod, ← hprefix, hval]
    exact Nat.mod_eq_of_lt (by simpa only [hpow] using later.isLt)
  simpa only [hpow] using htarget


/-- The last edge of a nonempty graph walk is the value read by its digit scan. -/
theorem debruijn_walk_scan_final (base width : ℕ) (hbase : 1 < base)
    {start finish : Fin (base ^ width)}
    {edges : List (Fin (base ^ (width + 1)))}
    (hwalk : DirectedWalk (debruijnPrefix base width hbase)
      (debruijnSuffix base width hbase) start edges finish) :
    ∀ prior : Fin (base ^ (width + 1)),
      debruijnSuffix base width hbase prior = start →
      edges ≠ [] →
      ∃ before : List (Fin (base ^ (width + 1))),
        ∃ last : Fin (base ^ (width + 1)), edges = before ++ [last] ∧
        debruijnSuffix base width hbase last = finish ∧
        appendDigitsNat base (base ^ (width + 1)) prior.val
          (edges.map fun edge => edge.val % base) = last.val := by
  induction hwalk with
  | nil vertex =>
      intro prior hprior hne
      exact False.elim (hne rfl)
  | cons first rest hsource hrest ih =>
      intro prior hprior _
      have hadj : debruijnSuffix base width hbase prior =
          debruijnPrefix base width hbase first := hprior.trans hsource.symm
      have hstep := debruijn_edge_step base width hbase prior first hadj
      cases rest with
      | nil =>
          cases hrest with
          | nil _ =>
              refine ⟨[], first, rfl, rfl, ?_⟩
              simp only [List.map_cons, List.map_nil, appendDigitsNat, List.foldl_cons,
                List.foldl_nil]
              exact hstep
      | cons second tail =>
          obtain ⟨before, last, heq, hfinish, hfinal⟩ := ih first rfl (by simp)
          refine ⟨first :: before, last, by simp [heq], hfinish, ?_⟩
          simp only [List.map_cons, appendDigitsNat, List.foldl_cons] at hfinal ⊢
          rw [hstep]
          exact hfinal

/-- Reading any width-plus-one consecutive graph edges gives their last edge label. -/
theorem debruijn_walk_window_value (base width : ℕ) (hbase : 1 < base)
    {start finish : Fin (base ^ width)}
    {edges : List (Fin (base ^ (width + 1)))}
    (hwalk : DirectedWalk (debruijnPrefix base width hbase)
      (debruijnSuffix base width hbase) start edges finish)
    (hlength : edges.length = width + 1) :
    ∃ before : List (Fin (base ^ (width + 1))),
      ∃ last : Fin (base ^ (width + 1)), edges = before ++ [last] ∧
        Nat.ofDigits base ((edges.map fun edge => edge.val % base).reverse) = last.val := by
  let digits := edges.map fun edge => edge.val % base
  let prior := debruijnIncoming base width hbase ⟨0, by omega⟩ start
  have hprior : debruijnSuffix base width hbase prior = start :=
    debruijn_incoming_suffix base width hbase ⟨0, by omega⟩ start
  have hne : edges ≠ [] := by
    intro he
    simp [he] at hlength
  obtain ⟨before, last, heq, _, hscan⟩ :=
    debruijn_walk_scan_final base width hbase hwalk prior hprior hne
  have hdigits : ∀ digit ∈ digits, digit < base := by
    intro digit hdigit
    obtain ⟨edge, _, rfl⟩ := List.mem_map.mp hdigit
    exact Nat.mod_lt _ (by omega)
  have hlen : digits.length = width + 1 := by simpa [digits] using hlength
  have hword : Nat.ofDigits base digits.reverse < base ^ (width + 1) := by
    have h := Nat.ofDigits_lt_base_pow_length hbase
      (l := digits.reverse) (by
        intro digit hdigit
        exact hdigits digit (List.mem_reverse.mp hdigit))
    simpa [List.length_reverse, hlen] using h
  have hformula := appendDigitsNat_formula base (base ^ (width + 1)) prior.val
    (pow_pos (by omega) _) prior.isLt digits
  have hpow : base ^ digits.length = base ^ (width + 1) := by rw [hlen]
  rw [hpow] at hformula
  have hmod : (base ^ (width + 1) * prior.val + Nat.ofDigits base digits.reverse) %
      base ^ (width + 1) = Nat.ofDigits base digits.reverse := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt hword]
  rw [hmod] at hformula
  refine ⟨before, last, heq, ?_⟩
  exact hformula.symm.trans hscan

theorem debruijn_walk_window_getElem (base width : ℕ) (hbase : 1 < base)
    {start finish : Fin (base ^ width)}
    {edges : List (Fin (base ^ (width + 1)))}
    (hwalk : DirectedWalk (debruijnPrefix base width hbase)
      (debruijnSuffix base width hbase) start edges finish)
    (hlength : edges.length = width + 1) :
    Nat.ofDigits base ((edges.map fun edge => edge.val % base).reverse) =
      (edges[width]'(by omega)).val := by
  obtain ⟨before, last, heq, hword⟩ :=
    debruijn_walk_window_value base width hbase hwalk hlength
  have hbefore : before.length = width := by
    rw [heq] at hlength
    simp at hlength
    omega
  rw [hword]
  have hget : edges[width]'(by omega) = last := by
    subst edges
    simp [← hbefore]
  exact congrArg Fin.val hget.symm


/-- Numeric value of a circular digit window, with the first listed digit most significant. -/
def cyclicDigitWindowValue (base width : ℕ)
    (digits : List (Fin base)) (shift : ℕ) : ℕ :=
  Nat.ofDigits base (((digits.rotate shift).take (width + 1)).map Fin.val).reverse

theorem debruijn_circuit_window_eq_rotated_edge
    (base width : ℕ) (hbase : 1 < base)
    (start : Fin (base ^ width))
    (circuit : List (Fin (base ^ (width + 1))))
    (hwalk : DirectedWalk (debruijnPrefix base width hbase)
      (debruijnSuffix base width hbase) start circuit start)
    (hwidth : width + 1 ≤ circuit.length)
    (shift : ℕ) (hshift : shift < circuit.length) :
    cyclicDigitWindowValue base width
      (circuit.map fun edge => (⟨edge.val % base, Nat.mod_lt _ (by omega)⟩ : Fin base))
      shift =
      ((circuit.rotate shift)[width]'(by simp [List.length_rotate]; omega)).val := by
  obtain ⟨middle, hrot⟩ := directedWalk_rotate_closed
    (debruijnPrefix base width hbase) (debruijnSuffix base width hbase)
    hwalk shift hshift.le
  obtain ⟨finish, hprefix, _⟩ := directedWalk_take_drop
    (debruijnPrefix base width hbase) (debruijnSuffix base width hbase)
    hrot (width + 1) (by simpa only [List.length_rotate] using hwidth)
  have hlength : ((circuit.rotate shift).take (width + 1)).length = width + 1 := by
    simp [List.length_rotate, hwidth]
  have hvalue := debruijn_walk_window_getElem base width hbase hprefix hlength
  have hidx : width < (circuit.rotate shift).length := by
    simpa only [List.length_rotate] using (by omega : width < circuit.length)
  have htake := List.getElem_take' (xs := circuit.rotate shift)
    (i := width) (j := width + 1) hidx (by omega)
  rw [← htake] at hvalue
  unfold cyclicDigitWindowValue
  rw [← List.map_rotate, ← List.map_take]
  simpa only [List.map_map, Function.comp_def] using hvalue

theorem debruijn_circuit_window_eq_shifted_edge
    (base width : ℕ) (hbase : 1 < base)
    (start : Fin (base ^ width))
    (circuit : List (Fin (base ^ (width + 1))))
    (hwalk : DirectedWalk (debruijnPrefix base width hbase)
      (debruijnSuffix base width hbase) start circuit start)
    (hwidth : width + 1 ≤ circuit.length)
    (shift : Fin circuit.length) :
    cyclicDigitWindowValue base width
      (circuit.map fun edge => (⟨edge.val % base, Nat.mod_lt _ (by omega)⟩ : Fin base))
      shift.val =
      ((circuit.rotate width)[shift.val]'(by simpa only [List.length_rotate] using shift.isLt)).val := by
  rw [debruijn_circuit_window_eq_rotated_edge base width hbase start circuit hwalk
    hwidth shift.val shift.isLt]
  rw [List.getElem_rotate, List.getElem_rotate]
  simp only [Nat.add_comm]

theorem debruijn_complete_circuit_length (base width : ℕ)
    (circuit : List (Fin (base ^ (width + 1))))
    (hnodup : circuit.Nodup)
    (hall : ∀ edge : Fin (base ^ (width + 1)), edge ∈ circuit) :
    circuit.length = base ^ (width + 1) := by
  have huniv : circuit.toFinset = Finset.univ := by
    ext edge
    simpa using (hall edge)
  have hcard := List.toFinset_card_of_nodup hnodup
  rw [huniv] at hcard
  simpa using hcard.symm

theorem debruijn_order_le_cycle_length (base width : ℕ) (hbase : 1 < base) :
    width + 1 ≤ base ^ (width + 1) := by
  have hfirst : width + 1 ≤ 2 ^ (width + 1) :=
    (Nat.lt_two_pow_self (n := width + 1)).le
  exact hfirst.trans (Nat.pow_le_pow_left (by omega : 2 ≤ base) _)

theorem debruijn_circuit_windows_injective
    (base width : ℕ) (hbase : 1 < base)
    (start : Fin (base ^ width))
    (circuit : List (Fin (base ^ (width + 1))))
    (hnodup : circuit.Nodup)
    (hwalk : DirectedWalk (debruijnPrefix base width hbase)
      (debruijnSuffix base width hbase) start circuit start)
    (hwidth : width + 1 ≤ circuit.length) :
    Function.Injective (fun shift : Fin circuit.length =>
      cyclicDigitWindowValue base width
        (circuit.map fun edge => (⟨edge.val % base, Nat.mod_lt _ (by omega)⟩ : Fin base))
        shift.val) := by
  intro first second heq
  change cyclicDigitWindowValue base width
      (circuit.map fun edge => (⟨edge.val % base, Nat.mod_lt _ (by omega)⟩ : Fin base))
      first.val =
    cyclicDigitWindowValue base width
      (circuit.map fun edge => (⟨edge.val % base, Nat.mod_lt _ (by omega)⟩ : Fin base))
      second.val at heq
  rw [debruijn_circuit_window_eq_shifted_edge base width hbase start circuit hwalk
        hwidth first,
      debruijn_circuit_window_eq_shifted_edge base width hbase start circuit hwalk
        hwidth second] at heq
  have hedge :
      (circuit.rotate width)[first.val]'(by simpa only [List.length_rotate] using first.isLt) =
      (circuit.rotate width)[second.val]'(by simpa only [List.length_rotate] using second.isLt) :=
    Fin.ext heq
  have hget :
      (⟨first.val, by simpa only [List.length_rotate] using first.isLt⟩ :
        Fin (circuit.rotate width).length) =
      (⟨second.val, by simpa only [List.length_rotate] using second.isLt⟩ :
        Fin (circuit.rotate width).length) :=
    (List.nodup_rotate.mpr hnodup).injective_get hedge
  apply Fin.ext
  exact congrArg (fun x : Fin (circuit.rotate width).length => x.val) hget

theorem debruijn_circuit_windows_complete
    (base width : ℕ) (hbase : 1 < base)
    (start : Fin (base ^ width))
    (circuit : List (Fin (base ^ (width + 1))))
    (hwalk : DirectedWalk (debruijnPrefix base width hbase)
      (debruijnSuffix base width hbase) start circuit start)
    (hwidth : width + 1 ≤ circuit.length)
    (hall : ∀ edge : Fin (base ^ (width + 1)), edge ∈ circuit) :
    ∀ word : Fin (base ^ (width + 1)),
      ∃ shift : Fin circuit.length,
        cyclicDigitWindowValue base width
          (circuit.map fun edge => (⟨edge.val % base, Nat.mod_lt _ (by omega)⟩ : Fin base))
          shift.val = word.val := by
  intro word
  have hmem : word ∈ circuit.rotate width :=
    List.mem_rotate.mpr (hall word)
  obtain ⟨position, hposition⟩ := List.mem_iff_get.mp hmem
  let shift : Fin circuit.length :=
    ⟨position.val, by simpa only [List.length_rotate] using position.isLt⟩
  refine ⟨shift, ?_⟩
  rw [debruijn_circuit_window_eq_shifted_edge base width hbase start circuit hwalk
    hwidth shift]
  simpa only [shift, List.get_eq_getElem] using congrArg Fin.val hposition

/-- A cyclic base-b digit list whose order-m circular windows are exactly all m-words. -/
theorem debruijn_digit_cycle (base width : ℕ) (hbase : 1 < base)
    (start : Fin (base ^ width)) :
    ∃ digits : List (Fin base), digits.length = base ^ (width + 1) ∧
      Function.Injective (fun shift : Fin digits.length =>
        cyclicDigitWindowValue base width digits shift.val) ∧
      ∀ word : Fin (base ^ (width + 1)),
        ∃ shift : Fin digits.length,
          cyclicDigitWindowValue base width digits shift.val = word.val := by
  obtain ⟨circuit, hnodup, hwalk, hall⟩ :=
    debruijn_euler_circuit base width hbase start
  have hlength := debruijn_complete_circuit_length base width circuit hnodup hall
  have hwidth : width + 1 ≤ circuit.length := by
    rw [hlength]
    exact debruijn_order_le_cycle_length base width hbase
  let digits : List (Fin base) :=
    circuit.map fun edge => ⟨edge.val % base, Nat.mod_lt _ (by omega)⟩
  refine ⟨digits, by simpa [digits] using hlength, ?_, ?_⟩
  · have hlenDigits : digits.length = circuit.length := by simp [digits]
    rw [hlenDigits]
    exact debruijn_circuit_windows_injective base width hbase start circuit
      hnodup hwalk hwidth
  · intro word
    obtain ⟨shift, hshift⟩ :=
      debruijn_circuit_windows_complete base width hbase start circuit
        hwalk hwidth hall word
    refine ⟨⟨shift.val, by simpa only [digits, List.length_map] using shift.isLt⟩, ?_⟩
    simpa only [digits] using hshift


/-- If all circular windows are distinct, a digit list has no nonzero rotation period. -/
theorem cyclic_digit_window_no_short_shift (base width : ℕ)
    (digits : List (Fin base)) (hpositive : 0 < digits.length)
    (hinjective : Function.Injective (fun shift : Fin digits.length =>
      cyclicDigitWindowValue base width digits shift.val))
    (shift : Fin digits.length)
    (hperiod : digits.rotate shift.val = digits) : shift.val = 0 := by
  let zero : Fin digits.length := ⟨0, hpositive⟩
  have hwindow : cyclicDigitWindowValue base width digits shift.val =
      cyclicDigitWindowValue base width digits zero.val := by
    simp [cyclicDigitWindowValue, zero, hperiod]
  have hshift : shift = zero := hinjective hwindow
  exact congrArg Fin.val hshift

/-- The constructed de Bruijn digit cycle has no shorter positive rotation period. -/
theorem debruijn_digit_cycle_no_short_period
    (base width : ℕ) (hbase : 1 < base) (start : Fin (base ^ width)) :
    ∃ digits : List (Fin base), digits.length = base ^ (width + 1) ∧
      (∀ word : Fin (base ^ (width + 1)),
        ∃ shift : Fin digits.length,
          cyclicDigitWindowValue base width digits shift.val = word.val) ∧
      ∀ shift : ℕ, 0 < shift → shift < digits.length → digits.rotate shift ≠ digits := by
  obtain ⟨digits, hlength, hinjective, hcomplete⟩ :=
    debruijn_digit_cycle base width hbase start
  refine ⟨digits, hlength, hcomplete, ?_⟩
  intro shift hpositive hlt hperiod
  have hlenpositive : 0 < digits.length := by
    rw [hlength]
    exact pow_pos (by omega) _
  have hzero := cyclic_digit_window_no_short_shift base width digits hlenpositive
    hinjective ⟨shift, hlt⟩ hperiod
  change shift = 0 at hzero
  omega


theorem ofDigits_replicate_max (base length : ℕ) (hbase : 1 < base) :
    Nat.ofDigits base (List.replicate length (base - 1)) = base ^ length - 1 := by
  induction length with
  | zero => simp
  | succ length ih =>
      rw [List.replicate_succ, Nat.ofDigits_cons, ih, pow_succ]
      have hb : 1 ≤ base := by omega
      have hp0 : 0 < base ^ length := pow_pos (by omega) _
      have hp : 1 ≤ base ^ length := by omega
      have hb' : base - 1 + 1 = base := Nat.sub_add_cancel hb
      have hp' : base ^ length - 1 + 1 = base ^ length := Nat.sub_add_cancel hp
      have hpow : 1 ≤ base ^ length * base := by nlinarith
      have hpow' : base ^ length * base - 1 + 1 = base ^ length * base :=
        Nat.sub_add_cancel hpow
      nlinarith

/-- A nonconstant cyclic digit word cannot be the all-maximal expansion of one. -/
theorem cyclic_digit_word_lt_standard_denominator
    (base : ℕ) (hbase : 1 < base) (digits : List (Fin base))
    (hrotate : digits.rotate 1 ≠ digits) :
    Nat.ofDigits base ((digits.map Fin.val).reverse) < base ^ digits.length - 1 := by
  let word := Nat.ofDigits base ((digits.map Fin.val).reverse)
  have hdigit : ∀ d ∈ (digits.map Fin.val).reverse, d < base := by
    intro d hd
    obtain ⟨digit, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hd)
    exact digit.isLt
  have hbound : word < base ^ digits.length := by
    have h := Nat.ofDigits_lt_base_pow_length hbase hdigit
    simpa [word] using h
  have hpowpos : 0 < base ^ digits.length := pow_pos (by omega) _
  by_contra hnot
  have heq : word = base ^ digits.length - 1 := by omega
  have hmax : (digits.map Fin.val).reverse =
      List.replicate digits.length (base - 1) := by
    apply Nat.ofDigits_inj_of_len_eq hbase
    · simp
    · exact hdigit
    · intro d hd
      have : d = base - 1 := List.eq_of_mem_replicate hd
      omega
    · simpa [word, ofDigits_replicate_max base digits.length hbase] using heq
  have hmap : digits.map Fin.val = List.replicate digits.length (base - 1) := by
    have h := congrArg List.reverse hmax
    simpa using h
  let maxDigit : Fin base := ⟨base - 1, by omega⟩
  have hconst : digits = List.replicate digits.length maxDigit := by
    apply (List.map_injective_iff.mpr Fin.val_injective)
    simpa [maxDigit] using hmap
  apply hrotate
  rw [hconst, List.rotate_replicate]

/-- The constructed complete-window word is a genuine canonical rational cycle. -/
theorem debruijn_digit_cycle_rational_realization
    (base width : ℕ) (hbase : 1 < base) (start : Fin (base ^ width)) :
    ∃ digits : List (Fin base),
      ∃ state : Fin (base ^ digits.length - 1),
        digits.length = base ^ (width + 1) ∧
        (∀ word : Fin (base ^ (width + 1)),
          ∃ shift : Fin digits.length,
            cyclicDigitWindowValue base width digits shift.val = word.val) ∧
        state.val = Nat.ofDigits base ((digits.map Fin.val).reverse) ∧
        wordSuccessor (base ^ digits.length - 1) base digits.length state = state ∧
        wordValue (base ^ digits.length - 1) base digits.length state = state.val := by
  obtain ⟨digits, hlength, hcomplete, haperiodic⟩ :=
    debruijn_digit_cycle_no_short_period base width hbase start
  have hlarge : 1 < digits.length := by
    rw [hlength]
    exact lt_of_lt_of_le hbase (Nat.le_pow (a := base) (b := width + 1) (by omega))
  have hrotate : digits.rotate 1 ≠ digits :=
    haperiodic 1 (by omega) hlarge
  have hword := cyclic_digit_word_lt_standard_denominator base hbase digits hrotate
  let word := Nat.ofDigits base ((digits.map Fin.val).reverse)
  let state : Fin (base ^ digits.length - 1) := ⟨word, hword⟩
  obtain ⟨hperiod, hvalue⟩ :=
    rational_word_realization base digits.length word hbase (by omega) hword
  exact ⟨digits, state, hlength, hcomplete, rfl, hperiod, hvalue⟩

end Continuance.NumberOcean
