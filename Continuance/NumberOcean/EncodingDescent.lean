import Continuance.NumberOcean.FutureState
import Mathlib.Data.Set.Operations

/-!
# Descent through a fixed state encoding

Source: PUB01, unnumbered paragraph after equation `eq:lift`, source paper.tex
lines 322–326. The induced maps are defined on attained encoded states.
-/

namespace Continuance.NumberOcean

variable {State Encoded Action Observer Value : Type*}

/-- The attained image of a fixed state encoding. -/
abbrev EncodingImage (encode : State → Encoded) := Set.range encode

/-- A state regarded as its attained encoded value. -/
def imageState (encode : State → Encoded) (state : State) : EncodingImage encode :=
  ⟨encode state, ⟨state, rfl⟩⟩

/-- Equal encodings must give equal encoded successors for every action. -/
def UpdateFibreCondition (encode : State → Encoded)
    (update : Action → State → State) : Prop :=
  ∀ action first second, encode first = encode second →
    encode (update action first) = encode (update action second)

/-- An update exists on the attained encoded state space and commutes with encoding. -/
def ExactImageUpdate (encode : State → Encoded)
    (update : Action → State → State) : Prop :=
  ∃ induced : Action → EncodingImage encode → EncodingImage encode,
    ∀ action state,
      induced action (imageState encode state) = imageState encode (update action state)

/-- Choose any representative of an attained encoded state and update it. -/
noncomputable def inducedImageUpdate (encode : State → Encoded)
    (update : Action → State → State)
    (_hconstant : UpdateFibreCondition encode update) :
    Action → EncodingImage encode → EncodingImage encode :=
  fun action point =>
    let representative := Classical.choose point.property
    imageState encode (update action representative)

/-- The constructed image update is independent of the chosen representative. -/
theorem induced_image_update_spec (encode : State → Encoded)
    (update : Action → State → State)
    (hconstant : UpdateFibreCondition encode update)
    (action : Action) (state : State) :
    inducedImageUpdate encode update hconstant action (imageState encode state) =
      imageState encode (update action state) := by
  apply Subtype.ext
  change encode (update action (Classical.choose (imageState encode state).property)) =
    encode (update action state)
  apply hconstant action
  exact Classical.choose_spec (imageState encode state).property

/-- The source necessary-and-sufficient condition for updates to descend. -/
theorem exact_image_update_iff_fibre_condition (encode : State → Encoded)
    (update : Action → State → State) :
    ExactImageUpdate encode update ↔ UpdateFibreCondition encode update := by
  constructor
  · rintro ⟨induced, hspec⟩ action first second heq
    have hpoints : imageState encode first = imageState encode second :=
      Subtype.ext heq
    have houtputs := congrArg (fun point => induced action point) hpoints
    rw [hspec, hspec] at houtputs
    exact congrArg Subtype.val houtputs
  · intro hconstant
    exact ⟨inducedImageUpdate encode update hconstant,
      induced_image_update_spec encode update hconstant⟩

/-- A readout is constant on each fibre of the encoding. -/
def ReadoutFibreCondition (encode : State → Encoded)
    (read : Observer → State → Value) : Prop :=
  ∀ observer first second, encode first = encode second →
    read observer first = read observer second

/-- A readout exists on the attained encoded state space. -/
def ExactImageReadout (encode : State → Encoded)
    (read : Observer → State → Value) : Prop :=
  ∃ induced : Observer → EncodingImage encode → Value,
    ∀ observer state, induced observer (imageState encode state) = read observer state

/-- Read any representative of an attained encoded state. -/
noncomputable def inducedImageReadout (encode : State → Encoded)
    (read : Observer → State → Value)
    (_hconstant : ReadoutFibreCondition encode read) :
    Observer → EncodingImage encode → Value :=
  fun observer point => read observer (Classical.choose point.property)

/-- The constructed image readout agrees with the original one. -/
theorem induced_image_readout_spec (encode : State → Encoded)
    (read : Observer → State → Value)
    (hconstant : ReadoutFibreCondition encode read)
    (observer : Observer) (state : State) :
    inducedImageReadout encode read hconstant observer (imageState encode state) =
      read observer state := by
  change read observer (Classical.choose (imageState encode state).property) =
    read observer state
  apply hconstant observer
  exact Classical.choose_spec (imageState encode state).property

/-- The analogous necessary-and-sufficient readout criterion. -/
theorem exact_image_readout_iff_fibre_condition (encode : State → Encoded)
    (read : Observer → State → Value) :
    ExactImageReadout encode read ↔ ReadoutFibreCondition encode read := by
  constructor
  · rintro ⟨induced, hspec⟩ observer first second heq
    have hpoints : imageState encode first = imageState encode second :=
      Subtype.ext heq
    have houtputs := congrArg (fun point => induced observer point) hpoints
    rw [hspec, hspec] at houtputs
    exact houtputs
  · intro hconstant
    exact ⟨inducedImageReadout encode read hconstant,
      induced_image_readout_spec encode read hconstant⟩

/-- Per-generator descent commutes with every finite action sequence. -/
theorem induced_image_updates_preserve_sequences (encode : State → Encoded)
    (update : Action → State → State)
    (hconstant : UpdateFibreCondition encode update)
    (actions : List Action) (state : State) :
    imageState encode (run update actions state) =
      run (inducedImageUpdate encode update hconstant) actions (imageState encode state) := by
  exact encoding_preserves_sequences update
    (inducedImageUpdate encode update hconstant) (imageState encode)
    (fun action state =>
      (induced_image_update_spec encode update hconstant action state).symm)
    actions state

/-- An optional update has the same encoded optional output on each fibre. -/
def PartialUpdateFibreCondition (encode : State → Encoded)
    (update : State → Option State) : Prop :=
  ∀ first second, encode first = encode second →
    (update first).map encode = (update second).map encode

/-- An optional update is well-defined on the attained encoded image. -/
def ExactImagePartialUpdate (encode : State → Encoded)
    (update : State → Option State) : Prop :=
  ∃ induced : EncodingImage encode → Option (EncodingImage encode),
    ∀ state, induced (imageState encode state) =
      (update state).map (imageState encode)

/-- Construct a partial image update from any representative. -/
noncomputable def inducedImagePartialUpdate (encode : State → Encoded)
    (update : State → Option State)
    (_hconstant : PartialUpdateFibreCondition encode update) :
    EncodingImage encode → Option (EncodingImage encode) :=
  fun point => (update (Classical.choose point.property)).map (imageState encode)

/-- The optional image update agrees on every encoded state. -/
theorem induced_image_partial_update_spec (encode : State → Encoded)
    (update : State → Option State)
    (hconstant : PartialUpdateFibreCondition encode update) (state : State) :
    inducedImagePartialUpdate encode update hconstant (imageState encode state) =
      (update state).map (imageState encode) := by
  let representative := Classical.choose (imageState encode state).property
  have hrep : encode representative = encode state :=
    Classical.choose_spec (imageState encode state).property
  have houtputs := hconstant representative state hrep
  change (update representative).map (imageState encode) =
    (update state).map (imageState encode)
  cases hfirst : update representative with
  | none =>
      cases hsecond : update state with
      | none => simp
      | some next => simp [hfirst, hsecond] at houtputs
  | some firstNext =>
      cases hsecond : update state with
      | none => simp [hfirst, hsecond] at houtputs
      | some secondNext =>
          have hencoded : encode firstNext = encode secondNext := by
            simpa [hfirst, hsecond] using houtputs
          simp only [Option.map_some]
          exact congrArg some (Subtype.ext hencoded)

/-- Exact descent criterion for optional updates. -/
theorem exact_image_partial_update_iff_fibre_condition (encode : State → Encoded)
    (update : State → Option State) :
    ExactImagePartialUpdate encode update ↔
      PartialUpdateFibreCondition encode update := by
  constructor
  · rintro ⟨induced, hspec⟩ first second heq
    have hpoints : imageState encode first = imageState encode second :=
      Subtype.ext heq
    have houtputs := congrArg induced hpoints
    rw [hspec, hspec] at houtputs
    have hvalues := congrArg (Option.map Subtype.val) houtputs
    simpa [Option.map_map, Function.comp_def, imageState] using hvalues
  · intro hconstant
    exact ⟨inducedImagePartialUpdate encode update hconstant,
      induced_image_partial_update_spec encode update hconstant⟩

/-- Equivalent states agree on whether the partial update is available. -/
theorem partial_update_fibre_preserves_admissibility (encode : State → Encoded)
    (update : State → Option State)
    (hconstant : PartialUpdateFibreCondition encode update)
    (first second : State) (heq : encode first = encode second) :
    (update first).isSome ↔ (update second).isSome := by
  have houtputs := hconstant first second heq
  cases hfirst : update first with
  | none =>
      cases hsecond : update second with
      | none => simp
      | some next => simp [hfirst, hsecond] at houtputs
  | some firstNext =>
      cases hsecond : update second with
      | none => simp [hfirst, hsecond] at houtputs
      | some secondNext => simp

/-- A partial update descends precisely when its domain and encoded outputs agree on fibres. -/
theorem partial_update_fibre_condition_iff_domain_and_output
    (encode : State → Encoded) (update : State → Option State) :
    PartialUpdateFibreCondition encode update ↔
      (∀ first second, encode first = encode second →
        ((update first).isSome ↔ (update second).isSome)) ∧
      (∀ first second firstNext secondNext,
        encode first = encode second →
        update first = some firstNext → update second = some secondNext →
        encode firstNext = encode secondNext) := by
  constructor
  · intro hconstant
    constructor
    · exact fun first second heq =>
        partial_update_fibre_preserves_admissibility encode update
          hconstant first second heq
    · intro first second firstNext secondNext heq hfirst hsecond
      have houtputs := hconstant first second heq
      simpa [hfirst, hsecond] using houtputs
  · rintro ⟨hdomain, houtput⟩ first second heq
    cases hfirst : update first with
    | none =>
        cases hsecond : update second with
        | none => simp
        | some next =>
            have h := hdomain first second heq
            simp [hfirst, hsecond] at h
    | some firstNext =>
        cases hsecond : update second with
        | none =>
            have h := hdomain first second heq
            simp [hfirst, hsecond] at h
        | some secondNext =>
            simp only [Option.map_some]
            exact congrArg some (houtput first second firstNext secondNext
              heq hfirst hsecond)

end Continuance.NumberOcean
