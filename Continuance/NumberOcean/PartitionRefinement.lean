import Continuance.NumberOcean.FutureState
import Mathlib.Data.Fintype.EquivFin

/-!
# Finite refinement of present readout classes

Source: PUB01, unnumbered paragraph immediately after Theorem 6 in
`sources/PUB01/source/paper.tex`, line 312.
-/

namespace Continuance.NumberOcean

variable {State Action Observer Value : Type*}

/-- States initially share a class exactly when all current readouts agree. -/
def presentSetoid (read : Observer → State → Value) : Setoid State where
  r first second := ∀ observer, read observer first = read observer second
  iseqv := {
    refl := fun _ _ => rfl
    symm := fun h observer => (h observer).symm
    trans := fun h₁ h₂ observer => (h₁ observer).trans (h₂ observer)
  }

/-- One simultaneous partition-refinement round: keep a pair together only
when its present classes and all one-step successor classes agree. -/
def refineSetoid (update : Action → State → State) (s : Setoid State) : Setoid State where
  r first second := s first second ∧ ∀ action, s (update action first) (update action second)
  iseqv := {
    refl := fun x => ⟨s.refl x, fun _action => s.refl _⟩
    symm := fun h => ⟨s.symm h.1, fun action => s.symm (h.2 action)⟩
    trans := fun h₁ h₂ =>
      ⟨s.trans h₁.1 h₂.1, fun action => s.trans (h₁.2 action) (h₂.2 action)⟩
  }

/-- The partition after `rounds` simultaneous rounds. -/
def refinement (update : Action → State → State)
    (read : Observer → State → Value) : ℕ → Setoid State
  | 0 => presentSetoid read
  | n + 1 => refineSetoid update (refinement update read n)

theorem refinement_next_implies_previous
    (update : Action → State → State) (read : Observer → State → Value)
    (n : ℕ) {first second : State}
    (h : refinement update read (n + 1) first second) :
    refinement update read n first second := h.1

theorem refinement_implies_present
    (update : Action → State → State) (read : Observer → State → Value)
    (n : ℕ) {first second : State}
    (h : refinement update read n first second) :
    presentSetoid read first second := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1

/-- Once a refinement round changes no class, it remains stable. -/
theorem refinement_stable_next
    (update : Action → State → State) (read : Observer → State → Value)
    (n : ℕ) (hstable : refinement update read (n + 1) = refinement update read n) :
    refinement update read (n + 2) = refinement update read (n + 1) := by
  simp only [refinement]
  exact congrArg (refineSetoid update) hstable

/-- A stable partition preserves its classes under every single update. -/
theorem stable_refinement_preserved_by_update
    (update : Action → State → State) (read : Observer → State → Value)
    (n : ℕ) (hstable : refinement update read (n + 1) = refinement update read n)
    {first second : State} (h : refinement update read n first second)
    (action : Action) :
    refinement update read n (update action first) (update action second) := by
  have hnext : refinement update read (n + 1) first second := hstable.symm ▸ h
  exact hnext.2 action

/-- Future-equivalent states are never separated by finite refinement. -/
theorem future_equivalence_implies_refinement
    (update : Action → State → State) (read : Observer → State → Value)
    (n : ℕ) {first second : State}
    (h : FutureEquivalent update read first second) :
    refinement update read n first second := by
  induction n generalizing first second with
  | zero => exact fun observer => h observer []
  | succ n ih =>
      exact ⟨ih h, fun action =>
        ih (future_equivalence_preserved_by_update update read h action)⟩

/-- At a stable partition, every finite action word preserves every readout. -/
theorem stable_refinement_iff_future_equivalence
    (update : Action → State → State) (read : Observer → State → Value)
    (n : ℕ) (hstable : refinement update read (n + 1) = refinement update read n)
    (first second : State) :
    refinement update read n first second ↔
      FutureEquivalent update read first second := by
  constructor
  · intro h observer actions
    induction actions generalizing first second with
    | nil => exact refinement_implies_present update read n h observer
    | cons action rest ih =>
        exact ih _ _ (stable_refinement_preserved_by_update update read n hstable h action)
  · exact future_equivalence_implies_refinement update read n

/-- The number of distinct equivalence classes in a finite state space. -/
noncomputable def classCount [Fintype State] (s : Setoid State) : ℕ := by
  classical
  exact Fintype.card (Quotient s)

/-- Forget the finer class labels while retaining the coarser class. -/
def quotientForget (fine coarse : Setoid State)
    (h : ∀ first second, fine first second → coarse first second) :
    Quotient fine → Quotient coarse :=
  Quotient.map id (fun _ _ related => h _ _ related)

theorem quotientForget_surjective (fine coarse : Setoid State)
    (h : ∀ first second, fine first second → coarse first second) :
    Function.Surjective (quotientForget fine coarse h) := by
  intro q
  induction q using Quotient.ind with
  | _ state => exact ⟨Quotient.mk fine state, rfl⟩

/-- A genuine split creates strictly more quotient classes. -/
theorem strict_refinement_increases_classes [Fintype State]
    (fine coarse : Setoid State)
    (h : ∀ first second, fine first second → coarse first second)
    (first second : State) (hcoarse : coarse first second)
    (hfine : ¬fine first second) :
    classCount coarse < classCount fine := by
  classical
  unfold classCount
  let f := quotientForget fine coarse h
  have hnot : ¬Function.Injective f := by
    intro hinj
    have heq : (Quotient.mk fine first : Quotient fine) = Quotient.mk fine second :=
      hinj (Quotient.sound hcoarse)
    exact hfine (Quotient.eq.mp heq)
  exact Fintype.card_lt_of_surjective_not_injective f
    (quotientForget_surjective fine coarse h) hnot

/-- No partition of a finite state space has more classes than states. -/
theorem classCount_le_card [Fintype State] (s : Setoid State) :
    classCount s ≤ Fintype.card State := by
  classical
  unfold classCount
  exact Fintype.card_quotient_le s

/-- A round that changes the partition strictly raises its class count. -/
theorem strict_round_increases_classes [Fintype State]
    (update : Action → State → State) (read : Observer → State → Value)
    (n : ℕ) (hchange : refinement update read (n + 1) ≠ refinement update read n) :
    classCount (refinement update read n) <
      classCount (refinement update read (n + 1)) := by
  classical
  let fine := refinement update read (n + 1)
  let coarse := refinement update read n
  have hsubset : ∀ first second, fine first second → coarse first second := by
    intro first second h
    exact h.1
  have hwitness : ∃ first second, coarse first second ∧ ¬fine first second := by
    by_contra hnone
    have hreverse : ∀ first second, coarse first second → fine first second := by
      intro first second hc
      by_contra hf
      exact hnone ⟨first, second, hc, hf⟩
    apply hchange
    apply Setoid.ext
    intro first second
    exact ⟨hsubset first second, hreverse first second⟩
  obtain ⟨first, second, hc, hf⟩ := hwitness
  exact strict_refinement_increases_classes fine coarse hsubset first second hc hf

/-- Within `|X| - C` strict rounds, refinement reaches a stable partition,
where `C` is the number of initial present-readout classes. -/
theorem finite_refinement_stabilizes_within_bound [Fintype State]
    (update : Action → State → State) (read : Observer → State → Value) :
    ∃ rounds ≤ Fintype.card State - classCount (presentSetoid read),
      refinement update read (rounds + 1) = refinement update read rounds := by
  classical
  let C := classCount (presentSetoid read)
  let budget := Fintype.card State - C
  by_contra hnone
  have hchange : ∀ n ≤ budget,
      refinement update read (n + 1) ≠ refinement update read n := by
    intro n hn hstable
    exact hnone ⟨n, hn, hstable⟩
  have hgrowth : ∀ n ≤ budget + 1,
      C + n ≤ classCount (refinement update read n) := by
    intro n hn
    induction n with
    | zero => simp [C, refinement]
    | succ n ih =>
        have hnle : n ≤ budget := by omega
        have hbefore := ih (by omega)
        have hstrict := strict_round_increases_classes update read n (hchange n hnle)
        omega
  have htop := hgrowth (budget + 1) (by omega)
  have hcap := classCount_le_card (refinement update read (budget + 1))
  have hinitial := classCount_le_card (presentSetoid read)
  have hbudget : C + budget = Fintype.card State := by
    dsimp [budget]
    omega
  omega

/-- The bounded stable partition is precisely the future-equivalence relation. -/
theorem finite_refinement_recovers_future [Fintype State]
    (update : Action → State → State) (read : Observer → State → Value) :
    ∃ rounds ≤ Fintype.card State - classCount (presentSetoid read),
      ∀ first second, refinement update read rounds first second ↔
        FutureEquivalent update read first second := by
  obtain ⟨rounds, hbound, hstable⟩ :=
    finite_refinement_stabilizes_within_bound update read
  exact ⟨rounds, hbound,
    stable_refinement_iff_future_equivalence update read rounds hstable⟩

end Continuance.NumberOcean
