import Continuance.NumberOcean.Mod1553Language

/-!
# Finite word-history lifting

Source: PUB01, the unnumbered recurrence `eq:lift` and its realization claim,
source paper.tex lines 313–322. The update is the actual k-step remainder map.
-/

namespace Continuance.NumberOcean

/-- Advance one candidate set and retain successors printing the requested word. -/
def wordHistoryStep (modulus base width : ℕ)
    (current : Finset (Fin modulus)) (word : ℕ) : Finset (Fin modulus) :=
  (current.image (wordSuccessor modulus base width)).filter
    (fun state => wordValue modulus base width state = word)

/-- The exact source recurrence for a nonempty requested word list. -/
def wordHistoryCandidates (modulus base width : ℕ)
    (allowed : Finset (Fin modulus)) : List ℕ → Finset (Fin modulus)
  | [] => allowed
  | first :: rest =>
      rest.foldl (wordHistoryStep modulus base width)
        (allowed.filter (fun state => wordValue modulus base width state = first))

/-- A single starting state produces the requested successive words and final state. -/
def compatibleWordTail (modulus base width : ℕ) :
    List ℕ → Fin modulus → Fin modulus → Prop
  | [], start, finish => start = finish
  | word :: rest, start, finish =>
      wordValue modulus base width (wordSuccessor modulus base width start) = word ∧
        compatibleWordTail modulus base width rest
          (wordSuccessor modulus base width start) finish

/-- A requested nonempty history has one compatible starting state in S. -/
def wordHistoryRealizable (modulus base width : ℕ)
    (allowed : Finset (Fin modulus)) (first : ℕ) (rest : List ℕ) : Prop :=
  ∃ start ∈ allowed,
    wordValue modulus base width start = first ∧
      ∃ finish, compatibleWordTail modulus base width rest start finish

/-- The source condition `T^k(S) ⊆ S`, using the checked k-step successor. -/
def wordHistoryInvariant (modulus base width : ℕ)
    (allowed : Finset (Fin modulus)) : Prop :=
  ∀ state ∈ allowed, wordSuccessor modulus base width state ∈ allowed

/-- The first source set S₀ is exactly the initial word filter. -/
theorem word_history_initial_candidates (modulus base width first : ℕ)
    (allowed : Finset (Fin modulus)) :
    wordHistoryCandidates modulus base width allowed [first] =
      allowed.filter (fun state => wordValue modulus base width state = first) := by
  rfl

/-- The next source set is the image-filter recurrence Sⱼ₊₁. -/
theorem word_history_next_candidates (modulus base width first : ℕ)
    (allowed : Finset (Fin modulus)) (rest : List ℕ) (next : ℕ) :
    wordHistoryCandidates modulus base width allowed (first :: (rest ++ [next])) =
      wordHistoryStep modulus base width
        (wordHistoryCandidates modulus base width allowed (first :: rest)) next := by
  simp [wordHistoryCandidates, List.foldl_append]

/-- An invariant allowed set contains every retained successor. -/
theorem word_history_step_subset_allowed (modulus base width word : ℕ)
    (allowed current : Finset (Fin modulus))
    (hinvariant : wordHistoryInvariant modulus base width allowed)
    (hcurrent : current ⊆ allowed) :
    wordHistoryStep modulus base width current word ⊆ allowed := by
  intro state hstate
  obtain ⟨himage, _⟩ := Finset.mem_filter.mp hstate
  obtain ⟨previous, hprevious, hupdate⟩ := Finset.mem_image.mp himage
  rw [← hupdate]
  exact hinvariant previous (hcurrent hprevious)

private theorem word_history_foldl_subset_allowed (modulus base width : ℕ)
    (allowed : Finset (Fin modulus))
    (hinvariant : wordHistoryInvariant modulus base width allowed)
    (rest : List ℕ) (current : Finset (Fin modulus))
    (hcurrent : current ⊆ allowed) :
    rest.foldl (wordHistoryStep modulus base width) current ⊆ allowed := by
  induction rest generalizing current with
  | nil => simpa using hcurrent
  | cons word rest ih =>
      change rest.foldl (wordHistoryStep modulus base width)
        (wordHistoryStep modulus base width current word) ⊆ allowed
      exact ih _ (word_history_step_subset_allowed modulus base width word
        allowed current hinvariant hcurrent)

/-- All candidate sets remain inside S under the source invariance premise. -/
theorem word_history_candidates_subset_allowed (modulus base width : ℕ)
    (allowed : Finset (Fin modulus))
    (hinvariant : wordHistoryInvariant modulus base width allowed)
    (blocks : List ℕ) :
    wordHistoryCandidates modulus base width allowed blocks ⊆ allowed := by
  cases blocks with
  | nil => exact Finset.Subset.rfl
  | cons first rest =>
      change rest.foldl (wordHistoryStep modulus base width)
        (allowed.filter (fun state => wordValue modulus base width state = first)) ⊆ allowed
      apply word_history_foldl_subset_allowed modulus base width allowed hinvariant
      intro state hstate
      exact (Finset.mem_filter.mp hstate).1

/-- A compatible history starting in invariant S ends in S. -/
theorem compatible_word_tail_finish_allowed (modulus base width : ℕ)
    (allowed : Finset (Fin modulus))
    (hinvariant : wordHistoryInvariant modulus base width allowed)
    (rest : List ℕ) (start finish : Fin modulus)
    (hstart : start ∈ allowed)
    (htail : compatibleWordTail modulus base width rest start finish) :
    finish ∈ allowed := by
  induction rest generalizing start with
  | nil =>
      change start = finish at htail
      rwa [← htail]
  | cons word rest ih =>
      change wordValue modulus base width (wordSuccessor modulus base width start) = word ∧
        compatibleWordTail modulus base width rest
          (wordSuccessor modulus base width start) finish at htail
      exact ih _ (hinvariant start hstart) htail.2

/-- Membership in a successor set has one predecessor with the requested word. -/
theorem word_history_step_mem_iff (modulus base width word : ℕ)
    (current : Finset (Fin modulus)) (state : Fin modulus) :
    state ∈ wordHistoryStep modulus base width current word ↔
      ∃ previous ∈ current,
        wordSuccessor modulus base width previous = state ∧
          wordValue modulus base width state = word := by
  simp only [wordHistoryStep, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨previous, hprevious, heq⟩, hword⟩
    exact ⟨previous, hprevious, heq, hword⟩
  · rintro ⟨previous, hprevious, heq, hword⟩
    exact ⟨⟨previous, hprevious, heq⟩, hword⟩

private theorem word_history_foldl_mem_iff (modulus base width : ℕ)
    (rest : List ℕ) (current : Finset (Fin modulus)) (finish : Fin modulus) :
    finish ∈ rest.foldl (wordHistoryStep modulus base width) current ↔
      ∃ start ∈ current, compatibleWordTail modulus base width rest start finish := by
  induction rest generalizing current with
  | nil =>
      simp [compatibleWordTail]
  | cons word rest ih =>
      change finish ∈ rest.foldl (wordHistoryStep modulus base width)
        (wordHistoryStep modulus base width current word) ↔ _
      rw [ih]
      constructor
      · rintro ⟨middle, hmiddle, htail⟩
        obtain ⟨start, hstart, hupdate, hword⟩ :=
          (word_history_step_mem_iff modulus base width word current middle).mp hmiddle
        refine ⟨start, hstart, ?_⟩
        change wordValue modulus base width (wordSuccessor modulus base width start) = word ∧
          compatibleWordTail modulus base width rest
            (wordSuccessor modulus base width start) finish
        exact ⟨hupdate ▸ hword, hupdate ▸ htail⟩
      · rintro ⟨start, hstart, htail⟩
        change wordValue modulus base width (wordSuccessor modulus base width start) = word ∧
          compatibleWordTail modulus base width rest
            (wordSuccessor modulus base width start) finish at htail
        refine ⟨wordSuccessor modulus base width start, ?_, htail.2⟩
        exact (word_history_step_mem_iff modulus base width word current _).mpr
          ⟨start, hstart, rfl, htail.1⟩

/-- Every surviving final state has a full compatible predecessor chain. -/
theorem word_history_candidates_mem_iff (modulus base width first : ℕ)
    (allowed : Finset (Fin modulus)) (rest : List ℕ) (finish : Fin modulus) :
    finish ∈ wordHistoryCandidates modulus base width allowed (first :: rest) ↔
      ∃ start ∈ allowed,
        wordValue modulus base width start = first ∧
          compatibleWordTail modulus base width rest start finish := by
  change finish ∈ rest.foldl (wordHistoryStep modulus base width)
      (allowed.filter (fun state => wordValue modulus base width state = first)) ↔ _
  rw [word_history_foldl_mem_iff]
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨start, ⟨hallowed, hword⟩, htail⟩
    exact ⟨start, hallowed, hword, htail⟩
  · rintro ⟨start, hallowed, hword, htail⟩
    exact ⟨start, ⟨hallowed, hword⟩, htail⟩

/-- The source nonempty test exactly characterizes realizable histories. -/
theorem word_history_nonempty_iff_realizable (modulus base width first : ℕ)
    (allowed : Finset (Fin modulus)) (rest : List ℕ) :
    (wordHistoryCandidates modulus base width allowed (first :: rest)).Nonempty ↔
      wordHistoryRealizable modulus base width allowed first rest := by
  simp only [Finset.nonempty_iff_ne_empty, wordHistoryRealizable]
  constructor
  · intro hnon
    obtain ⟨finish, hfinish⟩ := Finset.nonempty_iff_ne_empty.mpr hnon
    obtain ⟨start, hallowed, hword, htail⟩ :=
      (word_history_candidates_mem_iff modulus base width first allowed rest finish).mp hfinish
    exact ⟨start, hallowed, hword, finish, htail⟩
  · rintro ⟨start, hallowed, hword, finish, htail⟩
    apply Finset.nonempty_iff_ne_empty.mp
    exact ⟨finish,
      (word_history_candidates_mem_iff modulus base width first allowed rest finish).mpr
        ⟨start, hallowed, hword, htail⟩⟩

/-- The complete source claim with its invariant-set condition. -/
theorem word_history_lift_exact (modulus base width first : ℕ)
    (allowed : Finset (Fin modulus)) (rest : List ℕ)
    (hinvariant : wordHistoryInvariant modulus base width allowed) :
    ((wordHistoryCandidates modulus base width allowed (first :: rest)).Nonempty ↔
      wordHistoryRealizable modulus base width allowed first rest) ∧
      wordHistoryCandidates modulus base width allowed (first :: rest) ⊆ allowed := by
  exact ⟨word_history_nonempty_iff_realizable modulus base width first allowed rest,
    word_history_candidates_subset_allowed modulus base width allowed hinvariant _⟩

/-- The actual positive canonical states modulo 1553. -/
def mod1553NonzeroStates : Finset (Fin 1553) :=
  Finset.univ.filter (fun state => 0 < state.val)

/-- The nonzero carrier is invariant under the actual one-digit update. -/
theorem mod1553_nonzero_states_invariant :
    wordHistoryInvariant 1553 10 1 mod1553NonzeroStates := by
  intro state hstate
  have hpos : 0 < state.val := (Finset.mem_filter.mp hstate).2
  have hprime : Nat.Prime 1553 := by norm_num
  have hnext : 0 < (10 * state.val) % 1553 := by
    by_contra hn
    have hzero : (10 * state.val) % 1553 = 0 := by omega
    have hdiv : 1553 ∣ 10 * state.val := Nat.dvd_of_mod_eq_zero hzero
    rcases (hprime.dvd_mul).mp hdiv with hten | hstate_dvd
    · have : 1553 ≤ 10 := Nat.le_of_dvd (by decide) hten
      omega
    · have : 1553 ≤ state.val := Nat.le_of_dvd hpos hstate_dvd
      omega
  simp only [mod1553NonzeroStates, Finset.mem_filter, Finset.mem_univ, true_and]
  change 0 < (wordSuccessor 1553 10 1 state).val
  simpa [wordSuccessor, successor] using hnext

/-- The source four-zero proposed history has no compatible nonzero-state lift. -/
theorem mod1553_four_zero_lift_empty :
    wordHistoryCandidates 1553 10 1 mod1553NonzeroStates [0, 0, 0, 0] = ∅ := by
  ext finish
  constructor
  · intro hfinish
    obtain ⟨start, hstart, hzero, htail⟩ :=
      (word_history_candidates_mem_iff 1553 10 1 0
        mod1553NonzeroStates [0, 0, 0] finish).mp hfinish
    have hpos : 0 < start.val := (Finset.mem_filter.mp hstart).2
    change wordValue 1553 10 1 (wordSuccessor 1553 10 1 start) = 0 ∧
        compatibleWordTail 1553 10 1 [0, 0]
          (wordSuccessor 1553 10 1 start) finish at htail
    obtain ⟨hsecond, htail⟩ := htail
    change wordValue 1553 10 1
          (wordSuccessor 1553 10 1 (wordSuccessor 1553 10 1 start)) = 0 ∧
        compatibleWordTail 1553 10 1 [0]
          (wordSuccessor 1553 10 1 (wordSuccessor 1553 10 1 start)) finish at htail
    obtain ⟨hthird, htail⟩ := htail
    change wordValue 1553 10 1
          (wordSuccessor 1553 10 1
            (wordSuccessor 1553 10 1 (wordSuccessor 1553 10 1 start))) = 0 ∧
        compatibleWordTail 1553 10 1 []
          (wordSuccessor 1553 10 1
            (wordSuccessor 1553 10 1 (wordSuccessor 1553 10 1 start))) finish at htail
    have hfirst_nat : emittedQuotient 1553 10 start.val = 0 := by
      simpa [wordValue] using hzero
    have hsecond_nat : emittedQuotient 1553 10 (successor 1553 10 start.val) = 0 := by
      simpa [wordValue, wordSuccessor] using hsecond
    have hthird_nat : emittedQuotient 1553 10
        (successor 1553 10 (successor 1553 10 start.val)) = 0 := by
      simpa [wordValue, wordSuccessor] using hthird
    have hfourth_nat : emittedQuotient 1553 10
        (successor 1553 10 (successor 1553 10
          (successor 1553 10 start.val))) = 0 := by
      simpa [wordValue, wordSuccessor] using htail.1
    exact False.elim (mod1553_no_four_zero_digits start.val hpos
        hfirst_nat hsecond_nat hthird_nat hfourth_nat)
  · intro hempty
    simp at hempty

/-- The source three-zero proposed history has a compatible nonzero-state lift. -/
theorem mod1553_three_zero_lift_nonempty :
    (wordHistoryCandidates 1553 10 1 mod1553NonzeroStates [0, 0, 0]).Nonempty := by
  refine ⟨⟨100, by decide⟩, ?_⟩
  apply (word_history_candidates_mem_iff 1553 10 1 0
    mod1553NonzeroStates [0, 0] _).mpr
  refine ⟨⟨1, by decide⟩, ?_, ?_, ?_⟩
  · simp [mod1553NonzeroStates]
  · decide
  · simp [compatibleWordTail, wordValue, wordSuccessor, successor]
    decide

end Continuance.NumberOcean
