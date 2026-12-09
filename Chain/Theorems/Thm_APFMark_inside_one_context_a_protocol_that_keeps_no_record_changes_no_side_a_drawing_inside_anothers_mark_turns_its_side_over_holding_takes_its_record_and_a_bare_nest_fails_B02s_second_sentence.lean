/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_inside_one_context_a_protocol_that_keeps_no_record_changes_no_side_a_drawing_inside_anothers_mark_turns_its_side_over_holding_takes_its_record_and_a_bare_nest_fails_B02s_second_sentence
title: Inside one context of the world of marks with anything inside: a protocol that keeps no record changes no side; keeping a place's record marks its side whatever is inside; a place's own cell inside its own mark adds nothing; with nothing inside, the world is the world with a list; a bare nest fails B02's second sentence; and in the nested context a drawing inside the second place's mark, by the first place's protocol or off the list, turns its side over, and holding it takes its record
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's words of 2026-11-26, 08:11 Pacific time ("Yes, let’s continue to build this out -
 save it all to Google Drive."). A direction. No ruling.
 CONSULTED FIRST. Thm_APFMark_a_distinction_drawn_inside_anothers_mark_strikes_it_... (pass 202): its
 findings were said of two contexts set side by side by a supposition of this seat; here the two places
 are in ONE context and the forms are met there. Thm_APFMark_in_the_world_with_a_list_... (pass 201):
 "whatever is done off the list changes no reading" was shown there with nothing inside the marks.
 Thm_APFMark_to_hold_a_side_that_a_perturbation_can_turn_over_takes_a_record (pass 200). FOUNDATION_
 INPUTS revision 2026-11-20.2, B06's last sentence and B02's second sentence.
status: every theorem is said of SUPPLIED data, the world of Def_APFMark_TheWorldOfMarksWithAnythingInside.
 Nothing here is derived from the declared forms. The nested context is one supplied context.
statement: PART 1, of every context. A protocol that keeps no record changes no side. Where a protocol
 keeps the record of a place, its side is marked whatever is inside. What is inside a place may be read
 with its own cell unmarked. A place whose mark has only its own cell inside reads marked at every
 state, and no context has such a place. PART 2, with nothing inside. A side is the value at its own
 cell; the distinctions are those of the world with a list; what is drawn off the list changes no side.
 PART 3, the bare nest. With only the first place's cell inside the second's mark, no state holds both
 sides unmarked, and B02's second sentence fails. PART 4, the nested context. Its two sides written out.
 With nothing drawn the second side is marked, and it stays so under a protocol that keeps nothing.
 Keeping only the first place's record turns both sides over. Once the first place's record is kept, or
 once a mark is made off the list inside the second place's mark, the second side is marked exactly
 when the second place's record is kept. The two distinctions cost two records, which is the capacity.
 PART 5, where no mark reads off the list. A map of the combinations of sides that reaches every
 combination and never unmarks a side is the identity. So in a context where what is drawn at each
 place goes by the places' own cells alone, every side is the value at its own cell: nothing drawn at
 a place matters unless some place of the context reads a cell off the list. This is said of the whole
 context and not place by place.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Theorems.Thm_APFMark_the_world_of_marks_with_anything_inside_meets_the_declared_forms_whatever_is_drawn_inside_the_marks_when_every_combination_of_sides_is_held
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
namespace APFMark.Inside

open LawsOfForm
open APFMark.OnePlace (setBeside)
open APFMark.Places (Row Proc)

/-! ## Part 1. Of every context -/

/-- A protocol that keeps no record changes no side, whatever is drawn inside the marks. B06's last
sentence, said of protocols, holds in every context of this world. -/
theorem a_protocol_that_keeps_no_record_changes_no_side (g : Ctx) (p : Pr g) (h : kept g p = ∅)
    (z : St g) (i : Fin (g.dims.1 + 1)) :
    sideAt g.dims g.content i (runPr g p z) = sideAt g.dims g.content i z :=
  states_that_agree_in_value_at_every_cell_have_every_side_alike g.dims g.content (runPr g p z) z
    (fun k =>
      APFMark.Listed.a_protocol_that_keeps_no_record_changes_no_value_at_any_place g.dims p h z k)
    (fun j => congrArg value
      (APFMark.Listed.a_protocol_changes_nothing_off_the_list g.dims p j (z.2 j))) i

/-- Where a protocol keeps the record of a place, the side of that place is marked after it, whatever
is inside the place and whatever the state. To keep the record is to draw the distinction. -/
theorem where_a_protocol_keeps_the_record_of_a_place_its_side_is_marked_whatever_is_inside (g : Ctx)
    (p : Pr g) (i : Fin (g.dims.1 + 1)) (h : i ∈ kept g p) (z : St g) :
    sideAt g.dims g.content i (runPr g p z) = true := by
  have e : value (fill (p.val.1 i) (z.1 i)) = true :=
    APFMark.Listed.where_a_protocol_keeps_a_record_it_leaves_marked_whatever_it_is_given g.dims p i h
      (z.1 i)
  show (value (fill (p.val.1 i) (z.1 i)) ||
    eval (cellReads g.dims (runPr g p z)) (g.content i)) = true
  rw [e, Bool.true_or]

/-- What is inside a place may be read with the place's own cell taken as unmarked: a place that has
its own cell inside its mark reads as if it had not. At the level of states, a place that reads itself
adds nothing. -/
theorem what_is_inside_a_place_may_be_read_with_its_own_cell_unmarked (dims : Nat × Nat)
    (content : Fin (dims.1 + 1) → Expr) (i : Fin (dims.1 + 1)) (z : APFMark.Listed.St dims) :
    sideAt dims content i z =
      (value (z.1 i) || eval (Function.update (cellReads dims z) i.val false) (content i)) := by
  have ec : cellReads dims z i.val = value (z.1 i) := dif_pos i.isLt
  cases hv : value (z.1 i)
  · have e : Function.update (cellReads dims z) i.val false = cellReads dims z := by
      funext n
      by_cases hn : n = i.val
      · rw [hn, Function.update_self, ec]
        exact hv.symm
      · rw [Function.update_of_ne hn]
    show (value (z.1 i) || eval (cellReads dims z) (content i)) =
      (false || eval (Function.update (cellReads dims z) i.val false) (content i))
    rw [e, hv]
  · show (value (z.1 i) || eval (cellReads dims z) (content i)) =
      (true || eval (Function.update (cellReads dims z) i.val false) (content i))
    rw [hv, Bool.true_or, Bool.true_or]

/-- A place whose mark has only its own cell inside reads marked at every state. -/
theorem a_place_whose_mark_has_only_its_own_cell_inside_reads_marked_at_every_state
    (dims : Nat × Nat) (content : Fin (dims.1 + 1) → Expr) (i : Fin (dims.1 + 1))
    (h : content i = Expr.cross (Expr.var i.val)) (z : APFMark.Listed.St dims) :
    sideAt dims content i z = true := by
  have ec : cellReads dims z i.val = value (z.1 i) := dif_pos i.isLt
  show (value (z.1 i) || eval (cellReads dims z) (content i)) = true
  rw [h]
  show (value (z.1 i) || !(cellReads dims z i.val)) = true
  rw [ec]
  cases value (z.1 i) <;> rfl

/-- So no context has a place whose mark has only its own cell inside: its side would take one value
only, and every combination of sides is held. -/
theorem no_context_has_a_place_whose_mark_has_only_its_own_cell_inside (g : Ctx)
    (i : Fin (g.dims.1 + 1)) : g.content i ≠ Expr.cross (Expr.var i.val) := by
  intro h
  obtain ⟨z, hz⟩ := g.free (fun _ => false)
  have hf : sideAt g.dims g.content i z = false := hz i
  have ht := a_place_whose_mark_has_only_its_own_cell_inside_reads_marked_at_every_state
    g.dims g.content i h z
  rw [hf] at ht
  exact absurd ht (by decide)

/-! ## Part 2. With nothing inside the marks -/

/-- With nothing inside the marks, the side of a place is the value at its own cell. -/
theorem with_nothing_inside_a_side_is_the_value_at_its_own_cell (dims : Nat × Nat)
    (i : Fin (dims.1 + 1)) (z : APFMark.Listed.St dims) :
    sideAt (flat dims).dims (flat dims).content i z = value (z.1 i) := Bool.or_false _

/-- With nothing inside the marks, the distinctions are those of the world with a list: that world is
the case of this one in which nothing is drawn inside any mark. -/
theorem with_nothing_inside_the_distinctions_are_those_of_the_world_with_a_list (dims : Nat × Nat)
    (d : APFMark.Listed.St dims → Bool) : Delta (flat dims) d ↔ APFMark.Listed.Delta dims d := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, funext fun z => with_nothing_inside_a_side_is_the_value_at_its_own_cell dims i z⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, funext fun z =>
      (with_nothing_inside_a_side_is_the_value_at_its_own_cell dims i z).symm⟩

/-- With nothing inside the marks, what is drawn off the list changes no side. -/
theorem with_nothing_inside_what_is_drawn_off_the_list_changes_no_side (dims : Nat × Nat)
    (i : Fin (dims.1 + 1)) (a : Row dims.1) (u w : Row dims.2) :
    sideAt (flat dims).dims (flat dims).content i ((a, u) : APFMark.Listed.St dims) =
      sideAt (flat dims).dims (flat dims).content i ((a, w) : APFMark.Listed.St dims) :=
  (with_nothing_inside_a_side_is_the_value_at_its_own_cell dims i (a, u)).trans
    (with_nothing_inside_a_side_is_the_value_at_its_own_cell dims i (a, w)).symm

/-! ## Part 3. The bare nest -/

/-- With only the first place's own cell inside the mark of the second, no state holds both sides
unmarked: where the first is unmarked, the second's mark is empty and reads marked. -/
theorem with_only_the_first_places_cell_inside_the_seconds_mark_no_state_holds_both_sides_unmarked
    (z : APFMark.Listed.St (1, 0)) :
    ¬ (sideAt (1, 0) bareContent 0 z = false ∧ sideAt (1, 0) bareContent 1 z = false) := by
  rintro ⟨h0, h1⟩
  have e0 : sideAt (1, 0) bareContent 0 z = (value (z.1 0) || false) := rfl
  have e1 : sideAt (1, 0) bareContent 1 z = (value (z.1 1) || !(value (z.1 0))) := rfl
  rw [e0] at h0
  rw [e1] at h1
  have key : ∀ a b : Bool, (a || false) = false → (b || !a) = false → False := by decide
  exact key _ _ h0 h1

/-- So the bare nest fails B02's second sentence: not every combination of sides of its two
distinctions is held. A mark with another place inside it needs something more inside. -/
theorem with_only_the_first_places_cell_inside_the_seconds_mark_B02s_second_sentence_fails :
    ¬ APFB02.EveryCombinationHeld
      (fun (d : {f : APFMark.Listed.St (1, 0) → Bool // ∃ i, f = sideAt (1, 0) bareContent i})
        (x : APFMark.Listed.St (1, 0)) => d.val x) := by
  classical
  intro h
  obtain ⟨z, hz⟩ := h
    {⟨sideAt (1, 0) bareContent 0, 0, rfl⟩, ⟨sideAt (1, 0) bareContent 1, 1, rfl⟩} (fun _ => false)
  exact
    with_only_the_first_places_cell_inside_the_seconds_mark_no_state_holds_both_sides_unmarked z
      ⟨hz _ (Finset.mem_insert_self _ _),
        hz _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

/-! ## Part 4. The nested context -/

/-- The two sides of the nested context. The first place has one cell off the list inside it. The
second has, inside a mark, the first place's own cell, that cell off the list and one more. -/
theorem the_sides_of_the_nested_context (z : St nested) :
    sideAt nested.dims nested.content 0 z = (value (z.1 0) || value (z.2 0)) ∧
      sideAt nested.dims nested.content 1 z =
        (value (z.1 1) || !((value (z.1 0) || value (z.2 0)) || value (z.2 1))) :=
  ⟨rfl, rfl⟩

/-- With nothing drawn at any cell, the first side is unmarked and the second is marked: the second
place's mark is empty. -/
theorem with_nothing_drawn_the_first_side_is_unmarked_and_the_second_is_marked :
    sideAt nested.dims nested.content 0
        ((fun _ => Form.blank, fun _ => Form.blank) : St nested) = false ∧
      sideAt nested.dims nested.content 1
        ((fun _ => Form.blank, fun _ => Form.blank) : St nested) = true :=
  ⟨rfl, rfl⟩

/-- Under a protocol that keeps nothing the second side stays marked: before anything is drawn inside
its mark, it reads marked with no record kept. -/
theorem under_a_protocol_that_keeps_nothing_the_second_side_stays_marked (p : Pr nested)
    (h : kept nested p = ∅) :
    sideAt nested.dims nested.content 1
      (runPr nested p ((fun _ => Form.blank, fun _ => Form.blank) : St nested)) = true :=
  (a_protocol_that_keeps_no_record_changes_no_side nested p h _ 1).trans
    with_nothing_drawn_the_first_side_is_unmarked_and_the_second_is_marked.2

/-- A protocol that keeps the first place's record and not the second's turns both sides over: the
first becomes marked and the second unmarked. One record is kept and two sides change. -/
theorem keeping_only_the_first_places_record_turns_both_sides_over (p : Pr nested)
    (h0 : (0 : Fin (nested.dims.1 + 1)) ∈ kept nested p)
    (h1 : (1 : Fin (nested.dims.1 + 1)) ∉ kept nested p) :
    sideAt nested.dims nested.content 0
        (runPr nested p ((fun _ => Form.blank, fun _ => Form.blank) : St nested)) = true ∧
      sideAt nested.dims nested.content 1
        (runPr nested p ((fun _ => Form.blank, fun _ => Form.blank) : St nested)) = false := by
  have e0 : value (fill (p.val.1 0) Form.blank) = true :=
    APFMark.Listed.where_a_protocol_keeps_a_record_it_leaves_marked_whatever_it_is_given nested.dims
      p 0 h0 Form.blank
  have e1 : value (fill (p.val.1 1) Form.blank) = value Form.blank :=
    APFMark.Listed.where_a_protocol_keeps_no_record_it_changes_no_value nested.dims p 1 h1 Form.blank
  have e2 : ∀ j, fill (p.val.2 j) Form.blank = Form.blank := fun j =>
    APFMark.Listed.a_protocol_changes_nothing_off_the_list nested.dims p j Form.blank
  have s0 : sideAt nested.dims nested.content 0
      (runPr nested p ((fun _ => Form.blank, fun _ => Form.blank) : St nested)) =
      (value (fill (p.val.1 0) Form.blank) || value (fill (p.val.2 0) Form.blank)) :=
    (the_sides_of_the_nested_context _).1
  have s1 : sideAt nested.dims nested.content 1
      (runPr nested p ((fun _ => Form.blank, fun _ => Form.blank) : St nested)) =
      (value (fill (p.val.1 1) Form.blank) ||
        !((value (fill (p.val.1 0) Form.blank) || value (fill (p.val.2 0) Form.blank)) ||
          value (fill (p.val.2 1) Form.blank))) :=
    (the_sides_of_the_nested_context _).2
  refine ⟨?_, ?_⟩
  · rw [s0, e0, Bool.true_or]
  · rw [s1, e1, e0, Bool.true_or, Bool.true_or, Bool.not_true, Bool.or_false]
    try rfl

/-- Once the first place's record is kept, the second side is marked exactly when the second place's
record is kept. To hold its side against a drawing inside its mark, the second place's protocol must
keep its record. -/
theorem once_the_first_places_record_is_kept_the_second_side_is_marked_exactly_when_its_record_is_kept
    (p : Pr nested) (h0 : (0 : Fin (nested.dims.1 + 1)) ∈ kept nested p) (z : St nested)
    (hz : value (z.1 1) = false) :
    sideAt nested.dims nested.content 1 (runPr nested p z) = true ↔
      (1 : Fin (nested.dims.1 + 1)) ∈ kept nested p := by
  have e0 : value (fill (p.val.1 0) (z.1 0)) = true :=
    APFMark.Listed.where_a_protocol_keeps_a_record_it_leaves_marked_whatever_it_is_given nested.dims
      p 0 h0 (z.1 0)
  have s1 : sideAt nested.dims nested.content 1 (runPr nested p z) =
      (value (fill (p.val.1 1) (z.1 1)) ||
        !((value (fill (p.val.1 0) (z.1 0)) || value (fill (p.val.2 0) (z.2 0))) ||
          value (fill (p.val.2 1) (z.2 1)))) :=
    (the_sides_of_the_nested_context _).2
  rw [s1, e0, Bool.true_or, Bool.true_or, Bool.not_true, Bool.or_false]
  constructor
  · intro h
    by_contra h1
    have e1 : value (fill (p.val.1 1) (z.1 1)) = value (z.1 1) :=
      APFMark.Listed.where_a_protocol_keeps_no_record_it_changes_no_value nested.dims p 1 h1 (z.1 1)
    rw [e1, hz] at h
    exact absurd h (by decide)
  · intro h1
    exact APFMark.Listed.where_a_protocol_keeps_a_record_it_leaves_marked_whatever_it_is_given
      nested.dims p 1 h1 (z.1 1)

/-- A mark made off the list, at the cell that only the second place has inside its mark, turns the
second side over. The two states shown have the same arrangement at each place's own cell, and the
first side reads the same at both. What is off the list and inside a mark is read by a distinction. -/
theorem a_mark_made_off_the_list_inside_the_second_places_mark_turns_its_side_over :
    sideAt nested.dims nested.content 1
        ((fun _ => Form.blank, fun _ => Form.blank) : St nested) = true ∧
      sideAt nested.dims nested.content 1
        ((fun _ => Form.blank,
          fun j => Fin.cases (motive := fun _ => Form) Form.blank (fun _ => marked) j) :
            St nested) = false ∧
      sideAt nested.dims nested.content 0
        ((fun _ => Form.blank,
          fun j => Fin.cases (motive := fun _ => Form) Form.blank (fun _ => marked) j) :
            St nested) = false :=
  ⟨rfl, rfl, rfl⟩

/-- Against a mark made off the list inside its mark, the second side is marked exactly when the second
place's record is kept. A protocol that keeps nothing does not hold it. -/
theorem against_a_mark_made_off_the_list_inside_its_mark_the_second_side_is_marked_exactly_when_its_record_is_kept
    (p : Pr nested) (z : St nested) (hz : value (z.1 1) = false) (hc : value (z.2 1) = true) :
    sideAt nested.dims nested.content 1 (runPr nested p z) = true ↔
      (1 : Fin (nested.dims.1 + 1)) ∈ kept nested p := by
  have e2 : fill (p.val.2 1) (z.2 1) = z.2 1 :=
    APFMark.Listed.a_protocol_changes_nothing_off_the_list nested.dims p 1 (z.2 1)
  have s1 : sideAt nested.dims nested.content 1 (runPr nested p z) =
      (value (fill (p.val.1 1) (z.1 1)) ||
        !((value (fill (p.val.1 0) (z.1 0)) || value (fill (p.val.2 0) (z.2 0))) ||
          value (fill (p.val.2 1) (z.2 1)))) :=
    (the_sides_of_the_nested_context _).2
  rw [s1, e2, hc, Bool.or_true, Bool.not_true, Bool.or_false]
  constructor
  · intro h
    by_contra h1
    have e1 : value (fill (p.val.1 1) (z.1 1)) = value (z.1 1) :=
      APFMark.Listed.where_a_protocol_keeps_no_record_it_changes_no_value nested.dims p 1 h1 (z.1 1)
    rw [e1, hz] at h
    exact absurd h (by decide)
  · intro h1
    exact APFMark.Listed.where_a_protocol_keeps_a_record_it_leaves_marked_whatever_it_is_given
      nested.dims p 1 h1 (z.1 1)

/-- The two distinctions of the nested context cost two records by the forms: one each, and none
shared, although the second side reads marked with no record while nothing is drawn. -/
theorem the_two_distinctions_of_the_nested_context_cost_two_records :
    fcost nested {dd nested 0, dd nested 1} = 2 := by
  have hne : dd nested 0 ≠ dd nested 1 := by
    intro h
    have h' : (0 : Fin (nested.dims.1 + 1)) = 1 :=
      (the_distinction_of_a_place_has_that_place nested 0).symm.trans
        ((congrArg (placeOf nested) h).trans (the_distinction_of_a_place_has_that_place nested 1))
    exact absurd (congrArg Fin.val h') (by decide)
  rw [the_cost_of_a_family_is_the_number_of_its_distinctions, Finset.card_pair hne]
  norm_num

/-- Two records is the capacity of the nested context. -/
theorem the_capacity_of_the_nested_context_is_two_records : ((cap nested : NNReal) : ℝ) = 2 := by
  show ((((1 + 1 : ℕ)) : NNReal) : ℝ) = 2
  norm_num

/-! ## Part 5. Where no mark reads off the list -/

/-- A map of the combinations of sides that reaches every combination and never unmarks a side is the
identity. -/
theorem a_map_of_the_combinations_that_reaches_every_one_and_unmarks_nothing_is_the_identity
    {n : Nat} (s : (Fin n → Bool) → (Fin n → Bool)) (hsurj : Function.Surjective s)
    (hinf : ∀ v i, v i = true → s v i = true) : ∀ v, s v = v := by
  have hinj : Function.Injective s := Finite.injective_iff_surjective.mpr hsurj
  have key : ∀ m : Nat, ∀ v : Fin n → Bool,
      (Finset.univ.filter (fun i => v i = false)).card = m → s v = v := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro v h
      by_contra hne
      have hsub : Finset.univ.filter (fun i => s v i = false) ⊂
          Finset.univ.filter (fun i => v i = false) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro i hi
          have hi2 : s v i = false := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
          cases hv : v i
          · rfl
          · rw [hinf v i hv] at hi2
            exact absurd hi2 (by decide)
        · intro heq
          apply hne
          funext i
          cases hv : v i
          · have hmem : i ∈ Finset.univ.filter (fun i => v i = false) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv⟩
            rw [← heq] at hmem
            exact (Finset.mem_filter.mp hmem).2
          · exact hinf v i hv
      have hlt : (Finset.univ.filter (fun i => s v i = false)).card < m :=
        lt_of_lt_of_eq (Finset.card_lt_card hsub) h
      have hfix : s (s v) = s v := ih _ hlt (s v) rfl
      exact hne (hinj hfix)
  intro v
  exact key _ v rfl

/-- In a context where what is drawn at each place goes by the places' own cells alone, every side is
the value at its own cell. Every combination of sides is held, and marking an own cell never unmarks a
side; so nothing drawn at a place can matter unless some place of the context reads a cell off the
list. The statement is of the whole context, not place by place. -/
theorem where_no_mark_reads_off_the_list_every_side_is_the_value_at_its_own_cell (g : Ctx)
    (hdep : ∀ (i : Fin (g.dims.1 + 1)) (z w : St g), (∀ k, value (z.1 k) = value (w.1 k)) →
      eval (cellReads g.dims z) (g.content i) = eval (cellReads g.dims w) (g.content i))
    (z : St g) (i : Fin (g.dims.1 + 1)) : sideAt g.dims g.content i z = value (z.1 i) := by
  have hval : ∀ b : Bool, value (normal b) = b := fun b => by cases b <;> rfl
  have hside : ∀ (x w : St g), (∀ k, value (x.1 k) = value (w.1 k)) →
      ∀ j, sideAt g.dims g.content j x = sideAt g.dims g.content j w := by
    intro x w h j
    show (value (x.1 j) || eval (cellReads g.dims x) (g.content j)) =
      (value (w.1 j) || eval (cellReads g.dims w) (g.content j))
    rw [h j, hdep j x w h]
  have hs : ∀ (x : St g) (j : Fin (g.dims.1 + 1)), sideAt g.dims g.content j x =
      sideAt g.dims g.content j
        ((fun k => normal (value (x.1 k)), fun _ => Form.blank) : St g) :=
    fun x j => hside x _ (fun k => (hval _).symm) j
  have hsurj : Function.Surjective (fun (v : Fin (g.dims.1 + 1) → Bool) (j : Fin (g.dims.1 + 1)) =>
      sideAt g.dims g.content j ((fun k => normal (v k), fun _ => Form.blank) : St g)) := by
    intro w
    obtain ⟨x, hx⟩ := g.free w
    exact ⟨fun k => value (x.1 k), funext fun j => (hs x j).symm.trans (hx j)⟩
  have hinf : ∀ (v : Fin (g.dims.1 + 1) → Bool) (j : Fin (g.dims.1 + 1)), v j = true →
      (fun (v : Fin (g.dims.1 + 1) → Bool) (j : Fin (g.dims.1 + 1)) =>
        sideAt g.dims g.content j ((fun k => normal (v k), fun _ => Form.blank) : St g)) v j =
        true := by
    intro v j hv
    show (value (normal (v j)) ||
      eval (cellReads g.dims ((fun k => normal (v k), fun _ => Form.blank) : St g))
        (g.content j)) = true
    rw [hval, hv, Bool.true_or]
  have hid := a_map_of_the_combinations_that_reaches_every_one_and_unmarks_nothing_is_the_identity
    _ hsurj hinf (fun k => value (z.1 k))
  exact (hs z i).trans (congrFun hid i)

end APFMark.Inside
