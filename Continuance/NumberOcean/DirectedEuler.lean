import Mathlib.Data.Fintype.List
import Mathlib.Data.List.Rotate
import Mathlib.Tactic

namespace Continuance.NumberOcean

inductive DirectedWalk {Vertex Edge : Type*} (source target : Edge → Vertex) :
    Vertex → List Edge → Vertex → Prop where
  | nil (vertex : Vertex) : DirectedWalk source target vertex [] vertex
  | cons {start finish : Vertex} (edge : Edge) (rest : List Edge)
      (hsource : source edge = start)
      (hrest : DirectedWalk source target (target edge) rest finish) :
      DirectedWalk source target start (edge :: rest) finish

/-- Signed net outgoing flow of a finite directed edge list at one vertex. -/
def directedFlow {Vertex Edge : Type*} [DecidableEq Vertex]
    (source target : Edge → Vertex) (vertex : Vertex) (edges : List Edge) : ℤ :=
  (edges.map fun edge =>
    (if source edge = vertex then (1 : ℤ) else 0) -
      (if target edge = vertex then (1 : ℤ) else 0)).sum

theorem directedWalk_flow {Vertex Edge : Type*} [DecidableEq Vertex]
    (source target : Edge → Vertex) {start finish : Vertex} {edges : List Edge}
    (hwalk : DirectedWalk source target start edges finish) (vertex : Vertex) :
    directedFlow source target vertex edges =
      (if start = vertex then (1 : ℤ) else 0) -
        (if finish = vertex then (1 : ℤ) else 0) := by
  induction hwalk with
  | nil position => simp [directedFlow]
  | cons edge rest hsource hrest ih =>
      simp only [directedFlow, List.map_cons, List.sum_cons] at ih ⊢
      rw [hsource]
      rw [ih]
      ring


theorem directedWalk_append {Vertex Edge : Type*}
    (source target : Edge → Vertex) {start middle finish : Vertex}
    {first second : List Edge}
    (hfirst : DirectedWalk source target start first middle)
    (hsecond : DirectedWalk source target middle second finish) :
    DirectedWalk source target start (first ++ second) finish := by
  induction hfirst with
  | nil vertex => simpa using hsecond
  | cons edge rest hsource hrest ih =>
      simpa only [List.cons_append] using
        DirectedWalk.cons edge (rest ++ second) hsource (ih hsecond)

theorem directedWalk_snoc {Vertex Edge : Type*}
    (source target : Edge → Vertex) {start middle : Vertex}
    {edges : List Edge} (edge : Edge)
    (hwalk : DirectedWalk source target start edges middle)
    (hsource : source edge = middle) :
    DirectedWalk source target start (edges ++ [edge]) (target edge) := by
  exact directedWalk_append source target hwalk
    (DirectedWalk.cons edge [] hsource (DirectedWalk.nil (target edge)))

theorem exists_longest_directed_trail {Vertex Edge : Type*}
    [Fintype Edge] [DecidableEq Edge] (source target : Edge → Vertex)
    (start : Vertex) :
    ∃ edges : List Edge, ∃ finish : Vertex,
      edges.Nodup ∧ DirectedWalk source target start edges finish ∧
        ∀ other : List Edge, ∀ otherFinish : Vertex,
          other.Nodup → DirectedWalk source target start other otherFinish →
            other.length ≤ edges.length := by
  classical
  let candidates : Finset {edges : List Edge // edges.Nodup} :=
    Finset.univ.filter (fun item => ∃ finish, DirectedWalk source target start item.val finish)
  have hnonempty : candidates.Nonempty := by
    refine ⟨⟨[], List.nodup_nil⟩, ?_⟩
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨start, DirectedWalk.nil start⟩
  obtain ⟨selected, hselected, hmax⟩ :=
    Finset.exists_max_image candidates (fun item => item.val.length) hnonempty
  obtain ⟨finish, hwalk⟩ : ∃ finish, DirectedWalk source target start selected.val finish := by
    simpa [candidates] using hselected
  refine ⟨selected.val, finish, selected.property, hwalk, ?_⟩
  intro other otherFinish hnodup hother
  exact hmax ⟨other, hnodup⟩ (by
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨otherFinish, hother⟩)


theorem directedFlow_eq_filter_lengths {Vertex Edge : Type*} [DecidableEq Vertex]
    (source target : Edge → Vertex) (vertex : Vertex) (edges : List Edge) :
    directedFlow source target vertex edges =
      ((edges.filter fun edge => source edge = vertex).length : ℤ) -
        ((edges.filter fun edge => target edge = vertex).length : ℤ) := by
  induction edges with
  | nil => simp [directedFlow]
  | cons edge rest ih =>
      simp only [directedFlow, List.map_cons, List.sum_cons, List.filter_cons]
      have ih' := ih
      dsimp only [directedFlow] at ih'
      rw [ih']
      split_ifs <;> simp_all <;> omega


theorem used_edge_count_le_total {Vertex Edge : Type*}
    [Fintype Edge] [DecidableEq Edge] [DecidableEq Vertex]
    (edgeVertex : Edge → Vertex) (vertex : Vertex)
    (edges : List Edge) (hnodup : edges.Nodup) :
    edges.countP (fun edge => decide (edgeVertex edge = vertex)) ≤
      (Finset.univ.filter fun edge => edgeVertex edge = vertex).card := by
  classical
  rw [← hnodup.card_eq_countP]
  apply Finset.card_le_card
  intro edge hmem
  simp_all

theorem used_edge_count_eq_total_of_all_used {Vertex Edge : Type*}
    [Fintype Edge] [DecidableEq Edge] [DecidableEq Vertex]
    (edgeVertex : Edge → Vertex) (vertex : Vertex)
    (edges : List Edge) (hnodup : edges.Nodup)
    (hall : ∀ edge, edgeVertex edge = vertex → edge ∈ edges) :
    edges.countP (fun edge => decide (edgeVertex edge = vertex)) =
      (Finset.univ.filter fun edge => edgeVertex edge = vertex).card := by
  classical
  rw [← hnodup.card_eq_countP]
  congr 1
  ext edge
  simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨hall edge h, h⟩

/-- A longest trail cannot stop away from its start in a balanced directed graph. -/
theorem longest_trail_closes {Vertex Edge : Type*}
    [Fintype Edge] [DecidableEq Edge] [DecidableEq Vertex]
    (source target : Edge → Vertex) (start : Vertex)
    (hbalanced : ∀ vertex,
      (Finset.univ.filter fun edge => source edge = vertex).card =
        (Finset.univ.filter fun edge => target edge = vertex).card) :
    ∃ edges : List Edge, edges.Nodup ∧
      DirectedWalk source target start edges start ∧
      ∀ other : List Edge, ∀ otherFinish : Vertex,
        other.Nodup → DirectedWalk source target start other otherFinish →
          other.length ≤ edges.length := by
  obtain ⟨edges, finish, hnodup, hwalk, hmax⟩ :=
    exists_longest_directed_trail source target start
  by_cases hfinish : finish = start
  · subst finish
    exact ⟨edges, hnodup, hwalk, hmax⟩
  · have hno_unused : ∀ edge, source edge = finish → edge ∈ edges := by
      intro edge hsource
      by_contra hnot
      have hnew : (edges ++ [edge]).Nodup := by
        apply List.nodup_append.mpr
        refine ⟨hnodup, by simp, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst b
        exact fun hab => hnot (hab ▸ ha)
      have hnewwalk := directedWalk_snoc source target edge hwalk hsource
      have hle := hmax (edges ++ [edge]) (target edge) hnew hnewwalk
      simp at hle
    have hout := used_edge_count_eq_total_of_all_used source finish edges hnodup hno_unused
    have hin := used_edge_count_le_total target finish edges hnodup
    have hflow := directedWalk_flow source target hwalk finish
    rw [directedFlow_eq_filter_lengths] at hflow
    have hstart : start ≠ finish := Ne.symm hfinish
    simp [hstart] at hflow
    have hlenout : (edges.filter fun edge => source edge = finish).length =
        edges.countP (fun edge => decide (source edge = finish)) := by
      simp [List.countP_eq_length_filter]
    have hlenin : (edges.filter fun edge => target edge = finish).length =
        edges.countP (fun edge => decide (target edge = finish)) := by
      simp [List.countP_eq_length_filter]
    rw [hlenout, hlenin] at hflow
    have hbalance := hbalanced finish
    omega


theorem closed_walk_residual_balanced {Vertex Edge : Type*}
    [Fintype Edge] [DecidableEq Edge] [DecidableEq Vertex]
    (source target : Edge → Vertex) (start : Vertex)
    (edges : List Edge) (hnodup : edges.Nodup)
    (hwalk : DirectedWalk source target start edges start)
    (hbalanced : ∀ vertex,
      (Finset.univ.filter fun edge => source edge = vertex).card =
        (Finset.univ.filter fun edge => target edge = vertex).card)
    (vertex : Vertex) :
    (Finset.univ.filter fun edge : Edge => edge ∉ edges ∧ source edge = vertex).card =
      (Finset.univ.filter fun edge : Edge => edge ∉ edges ∧ target edge = vertex).card := by
  classical
  have split (f : Edge → Vertex) :
      (Finset.univ.filter fun edge => f edge = vertex).card =
      (edges.toFinset.filter fun edge => f edge = vertex).card +
      (Finset.univ.filter fun edge => edge ∉ edges ∧ f edge = vertex).card := by
    have hi : (Finset.univ.filter fun edge => f edge = vertex) ∩ edges.toFinset =
        edges.toFinset.filter (fun edge => f edge = vertex) := by
      ext edge; simp [and_comm]
    have hd : (Finset.univ.filter fun edge => f edge = vertex) \ edges.toFinset =
        Finset.univ.filter (fun edge => edge ∉ edges ∧ f edge = vertex) := by
      ext edge; simp [and_comm]
    rw [← hi, ← hd]
    exact (Finset.card_inter_add_card_sdiff _ _).symm
  have used_eq : (edges.toFinset.filter fun edge => source edge = vertex).card =
      (edges.toFinset.filter fun edge => target edge = vertex).card := by
    have hf := directedWalk_flow source target hwalk vertex
    rw [directedFlow_eq_filter_lengths] at hf
    simp only [sub_self] at hf
    have hs := hnodup.card_eq_countP (P := fun edge => source edge = vertex)
    have ht := hnodup.card_eq_countP (P := fun edge => target edge = vertex)
    simp only [List.countP_eq_length_filter] at hs ht
    omega
  have hs := split source
  have ht := split target
  have hb := hbalanced vertex
  omega


theorem residual_degree_card {Vertex Edge : Type*}
    [Fintype Edge] [DecidableEq Edge] [DecidableEq Vertex]
    (edgeVertex : Edge → Vertex) (edges : List Edge) (vertex : Vertex) :
    (Finset.univ.filter fun edge : {e : Edge // e ∉ edges} =>
      edgeVertex edge.val = vertex).card =
      (Finset.univ.filter fun edge : Edge =>
        edge ∉ edges ∧ edgeVertex edge = vertex).card := by
  classical
  apply Finset.card_bij (fun edge _ => edge.val)
  · intro edge h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact ⟨edge.property, h⟩
  · intro a ha b hb hab
    exact Subtype.ext hab
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨⟨b, hb.1⟩, ?_, rfl⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hb.2

theorem residual_longest_trail_closes {Vertex Edge : Type*}
    [Fintype Edge] [DecidableEq Edge] [DecidableEq Vertex]
    (source target : Edge → Vertex) (start : Vertex)
    (edges : List Edge) (hnodup : edges.Nodup)
    (hwalk : DirectedWalk source target start edges start)
    (hbalanced : ∀ vertex,
      (Finset.univ.filter fun edge => source edge = vertex).card =
        (Finset.univ.filter fun edge => target edge = vertex).card)
    (vertex : Vertex) :
    ∃ extra : List {e : Edge // e ∉ edges}, extra.Nodup ∧
      DirectedWalk (fun e => source e.val) (fun e => target e.val)
        vertex extra vertex := by
  classical
  have hresbal (v : Vertex) :
      (Finset.univ.filter fun e : {e : Edge // e ∉ edges} => source e.val = v).card =
      (Finset.univ.filter fun e : {e : Edge // e ∉ edges} => target e.val = v).card := by
    rw [residual_degree_card, residual_degree_card]
    exact closed_walk_residual_balanced source target start edges hnodup hwalk hbalanced v
  obtain ⟨extra, hn, hw, _⟩ := longest_trail_closes
    (fun e : {e : Edge // e ∉ edges} => source e.val)
    (fun e : {e : Edge // e ∉ edges} => target e.val) vertex hresbal
  exact ⟨extra, hn, hw⟩


theorem directedWalk_split_at_source {Vertex Edge : Type*}
    (source target : Edge → Vertex) {start finish : Vertex}
    {edges : List Edge} (hwalk : DirectedWalk source target start edges finish)
    (edge : Edge) (hmem : edge ∈ edges) :
    ∃ before after : List Edge, edges = before ++ edge :: after ∧
      DirectedWalk source target start before (source edge) ∧
      DirectedWalk source target (target edge) after finish := by
  induction hwalk with
  | nil vertex => simp at hmem
  | cons first rest hsource hrest ih =>
      simp only [List.mem_cons] at hmem
      rcases hmem with heq | hmem
      · subst edge
        refine ⟨[], rest, rfl, ?_, hrest⟩
        rw [hsource]
        exact DirectedWalk.nil _
      · obtain ⟨before, after, heq, hbefore, hafter⟩ := ih hmem
        subst rest
        refine ⟨first :: before, after, rfl, ?_, hafter⟩
        exact DirectedWalk.cons first before hsource hbefore

theorem directedWalk_subtype_coe {Vertex Edge : Type*}
    (source target : Edge → Vertex) (used : List Edge)
    {start finish : Vertex} {edges : List {e : Edge // e ∉ used}}
    (hwalk : DirectedWalk (fun e => source e.val) (fun e => target e.val)
      start edges finish) :
    DirectedWalk source target start (edges.map Subtype.val) finish := by
  induction hwalk with
  | nil vertex => exact DirectedWalk.nil vertex
  | cons edge rest hsource hrest ih =>
      exact DirectedWalk.cons edge.val (rest.map Subtype.val) hsource ih


theorem splice_residual_closed_walk {Vertex Edge : Type*}
    (source target : Edge → Vertex) (start : Vertex)
    (used : List Edge) (hused : used.Nodup)
    (hwalk : DirectedWalk source target start used start)
    (edge : Edge) (hedge : edge ∈ used)
    (extra : List {e : Edge // e ∉ used}) (hextra : extra.Nodup)
    (hextrawalk : DirectedWalk (fun e => source e.val) (fun e => target e.val)
      (source edge) extra (source edge)) (hne : extra ≠ []) :
    ∃ extended : List Edge, extended.Nodup ∧
      DirectedWalk source target start extended start ∧
      used.length < extended.length := by
  obtain ⟨before, after, heq, hbefore, hafter⟩ :=
    directedWalk_split_at_source source target hwalk edge hedge
  let mapped := extra.map Subtype.val
  have hmapped : mapped.Nodup := hextra.map Subtype.val_injective
  have hdisjoint : List.Disjoint used mapped := by
    intro a ha hb
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hb
    exact b.property ha
  have hcombined : (used ++ mapped).Nodup := hused.append hmapped hdisjoint
  have hnewnodup : (before ++ mapped ++ edge :: after).Nodup := by
    rw [heq] at hcombined
    have hp : (before ++ mapped ++ edge :: after).Perm
        ((before ++ edge :: after) ++ mapped) := by
      simpa only [List.append_assoc] using
        (List.perm_append_comm.append_left before)
    exact hp.nodup_iff.mpr hcombined
  have hnewwalk : DirectedWalk source target start
      (before ++ mapped ++ edge :: after) start := by
    have hmapwalk := directedWalk_subtype_coe source target used hextrawalk
    have hfirst := directedWalk_append source target hbefore hmapwalk
    have htail : DirectedWalk source target (source edge) (edge :: after) start :=
      DirectedWalk.cons edge after rfl hafter
    simpa only [List.append_assoc] using directedWalk_append source target hfirst htail
  refine ⟨before ++ mapped ++ edge :: after, hnewnodup, hnewwalk, ?_⟩
  rw [heq]
  simp only [List.length_append, List.length_cons, mapped, List.length_map]
  cases extra with
  | nil => exact False.elim (hne rfl)
  | cons a rest => simp


theorem longest_closed_trail_uses_outgoing_at_visited_source {Vertex Edge : Type*}
    [Fintype Edge] [DecidableEq Edge] [DecidableEq Vertex]
    (source target : Edge → Vertex) (start : Vertex)
    (used : List Edge) (hused : used.Nodup)
    (hwalk : DirectedWalk source target start used start)
    (hmax : ∀ other : List Edge, ∀ otherFinish : Vertex,
      other.Nodup → DirectedWalk source target start other otherFinish →
        other.length ≤ used.length)
    (hbalanced : ∀ vertex,
      (Finset.univ.filter fun edge => source edge = vertex).card =
        (Finset.univ.filter fun edge => target edge = vertex).card)
    (visited : Edge) (hvisited : visited ∈ used)
    (candidate : Edge) (hsame : source candidate = source visited) :
    candidate ∈ used := by
  classical
  by_contra hnot
  let residual := {e : Edge // e ∉ used}
  have hresbal (v : Vertex) :
      (Finset.univ.filter fun e : residual => source e.val = v).card =
      (Finset.univ.filter fun e : residual => target e.val = v).card := by
    rw [residual_degree_card, residual_degree_card]
    exact closed_walk_residual_balanced source target start used hused hwalk hbalanced v
  obtain ⟨extra, hextra, hextrawalk, hextramax⟩ := longest_trail_closes
    (fun e : residual => source e.val) (fun e : residual => target e.val)
    (source visited) hresbal
  let c : residual := ⟨candidate, hnot⟩
  have hcwalk : DirectedWalk (fun e : residual => source e.val)
      (fun e : residual => target e.val) (source visited) [c] (target candidate) := by
    apply DirectedWalk.cons c [] hsame
    exact DirectedWalk.nil _
  have hlen := hextramax [c] (target candidate) (by simp) hcwalk
  have hne : extra ≠ [] := by
    intro he
    subst extra
    simp at hlen
  obtain ⟨extended, hextended, hwalkextended, hlonger⟩ :=
    splice_residual_closed_walk source target start used hused hwalk
      visited hvisited extra hextra hextrawalk hne
  have hshorter := hmax extended start hextended hwalkextended
  omega


theorem closed_walk_target_has_used_outgoing {Vertex Edge : Type*}
    [DecidableEq Vertex] (source target : Edge → Vertex) (start : Vertex)
    (used : List Edge) (hwalk : DirectedWalk source target start used start)
    (incoming : Edge) (hin : incoming ∈ used) :
    ∃ outgoing : Edge, outgoing ∈ used ∧ source outgoing = target incoming := by
  have hflow := directedWalk_flow source target hwalk (target incoming)
  rw [directedFlow_eq_filter_lengths] at hflow
  simp only [sub_self] at hflow
  have hpositive : 0 < (used.filter fun e => target e = target incoming).length := by
    apply List.length_pos_of_mem
    exact List.mem_filter.mpr ⟨hin, by simp⟩
  have hsourcepositive : 0 < (used.filter fun e => source e = target incoming).length := by
    omega
  cases hfilter : (used.filter fun e => source e = target incoming) with
  | nil => simp [hfilter] at hsourcepositive
  | cons outgoing rest =>
      have hmem : outgoing ∈ used.filter (fun e => source e = target incoming) := by
        rw [hfilter]
        simp
      obtain ⟨hused, heq⟩ := List.mem_filter.mp hmem
      exact ⟨outgoing, hused, by simpa using heq⟩


theorem longest_closed_trail_uses_outgoing_at_start {Vertex Edge : Type*}
    [Fintype Edge] [DecidableEq Edge] [DecidableEq Vertex]
    (source target : Edge → Vertex) (start : Vertex)
    (used : List Edge) (hused : used.Nodup)
    (hwalk : DirectedWalk source target start used start)
    (hmax : ∀ other : List Edge, ∀ otherFinish : Vertex,
      other.Nodup → DirectedWalk source target start other otherFinish →
        other.length ≤ used.length)
    (hbalanced : ∀ vertex,
      (Finset.univ.filter fun edge => source edge = vertex).card =
        (Finset.univ.filter fun edge => target edge = vertex).card)
    (candidate : Edge) (hsource : source candidate = start) :
    candidate ∈ used := by
  by_cases hempty : used = []
  · subst used
    have hsingle : DirectedWalk source target start [candidate] (target candidate) := by
      apply DirectedWalk.cons candidate [] hsource
      exact DirectedWalk.nil _
    have hle := hmax [candidate] (target candidate) (by simp) hsingle
    simp at hle
  · cases used with
    | nil => contradiction
    | cons first rest =>
        cases hwalk with
        | cons _ _ hfirst hrest =>
            exact longest_closed_trail_uses_outgoing_at_visited_source
              source target start (first :: rest) hused
              (DirectedWalk.cons first rest hfirst hrest) hmax hbalanced
              first (by simp) candidate (by rw [hsource, hfirst])


theorem outgoing_saturation_along_walk {Vertex Edge : Type*}
    (source target : Edge → Vertex) (used : List Edge)
    {start finish : Vertex} {route : List Edge}
    (hroute : DirectedWalk source target start route finish)
    (hstep : ∀ incoming : Edge, incoming ∈ used →
      ∀ outgoing : Edge, source outgoing = target incoming → outgoing ∈ used)
    (hstart : ∀ outgoing : Edge, source outgoing = start → outgoing ∈ used) :
    ∀ outgoing : Edge, source outgoing = finish → outgoing ∈ used := by
  induction hroute with
  | nil vertex => exact hstart
  | cons first rest hsource hrest ih =>
      have hfirst : first ∈ used := hstart first hsource
      exact ih (hstep first hfirst)

/-- Balanced finite directed graphs reachable from the start have an Euler circuit. -/
theorem finite_directed_euler_circuit {Vertex Edge : Type*}
    [Fintype Edge] [DecidableEq Edge] [DecidableEq Vertex]
    (source target : Edge → Vertex) (start : Vertex)
    (hbalanced : ∀ vertex,
      (Finset.univ.filter fun edge => source edge = vertex).card =
        (Finset.univ.filter fun edge => target edge = vertex).card)
    (hreaches : ∀ vertex : Vertex, ∃ route : List Edge,
      DirectedWalk source target start route vertex) :
    ∃ circuit : List Edge, circuit.Nodup ∧
      DirectedWalk source target start circuit start ∧
      ∀ edge : Edge, edge ∈ circuit := by
  obtain ⟨used, hused, hwalk, hmax⟩ :=
    longest_trail_closes source target start hbalanced
  have hroot : ∀ outgoing : Edge, source outgoing = start → outgoing ∈ used :=
    longest_closed_trail_uses_outgoing_at_start
      source target start used hused hwalk hmax hbalanced
  have hstep : ∀ incoming : Edge, incoming ∈ used →
      ∀ outgoing : Edge, source outgoing = target incoming → outgoing ∈ used := by
    intro incoming hin outgoing hsource
    obtain ⟨visited, hvisited, htarget⟩ :=
      closed_walk_target_has_used_outgoing source target start used hwalk incoming hin
    exact longest_closed_trail_uses_outgoing_at_visited_source
      source target start used hused hwalk hmax hbalanced
      visited hvisited outgoing (hsource.trans htarget.symm)
  refine ⟨used, hused, hwalk, ?_⟩
  intro edge
  obtain ⟨route, hroute⟩ := hreaches (source edge)
  exact outgoing_saturation_along_walk source target used hroute hstep hroot edge rfl


theorem directedWalk_take_drop {Vertex Edge : Type*}
    (source target : Edge → Vertex) {start finish : Vertex}
    {edges : List Edge} (hwalk : DirectedWalk source target start edges finish)
    (count : ℕ) (hcount : count ≤ edges.length) :
    ∃ middle : Vertex,
      DirectedWalk source target start (edges.take count) middle ∧
      DirectedWalk source target middle (edges.drop count) finish := by
  induction hwalk generalizing count with
  | nil vertex =>
      have hzero : count = 0 := by simpa using hcount
      subst count
      exact ⟨vertex, by simpa using (DirectedWalk.nil vertex :
        DirectedWalk source target vertex [] vertex),
        by simpa using (DirectedWalk.nil vertex :
        DirectedWalk source target vertex [] vertex)⟩
  | cons edge rest hsource hrest ih =>
      cases count with
      | zero =>
          exact ⟨_, by simpa using (DirectedWalk.nil _ :
            DirectedWalk source target _ [] _), by simpa using
              (DirectedWalk.cons edge rest hsource hrest)⟩
      | succ count =>
          have hrestcount : count ≤ rest.length := by simpa using hcount
          obtain ⟨middle, hbefore, hafter⟩ := ih count hrestcount
          refine ⟨middle, ?_, ?_⟩
          · simpa using (DirectedWalk.cons edge (rest.take count) hsource hbefore)
          · simpa using hafter

theorem directedWalk_rotate_closed {Vertex Edge : Type*}
    (source target : Edge → Vertex) {start : Vertex}
    {edges : List Edge} (hwalk : DirectedWalk source target start edges start)
    (count : ℕ) (hcount : count ≤ edges.length) :
    ∃ middle : Vertex,
      DirectedWalk source target middle (edges.rotate count) middle := by
  obtain ⟨middle, hbefore, hafter⟩ :=
    directedWalk_take_drop source target hwalk count hcount
  refine ⟨middle, ?_⟩
  rw [List.rotate_eq_drop_append_take hcount]
  exact directedWalk_append source target hafter hbefore

end Continuance.NumberOcean
