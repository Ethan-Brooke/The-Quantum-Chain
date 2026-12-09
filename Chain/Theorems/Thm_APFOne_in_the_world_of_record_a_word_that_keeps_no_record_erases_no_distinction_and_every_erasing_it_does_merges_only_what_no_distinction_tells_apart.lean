/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFOne_in_the_world_of_record_a_word_that_keeps_no_record_erases_no_distinction_and_every_erasing_it_does_merges_only_what_no_distinction_tells_apart
title: In the world of record, a closed word that keeps no record takes no two states that differ in a distinction to two that agree in it, so it erases none of what the occupant carries; where it takes two states to one profile, the two agreed in every distinction; and the two states the blanking wire takes to one agree in every distinction, though their profiles differ
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 08:22 Pacific: "Ok, let's figure this out", on whether the ruling
 of 2026-11-18 14:37 HST ("a process that keeps no record erases nothing held") or the model is at fault. That
 ruling's typing NoFreeWordErases (pass 127 of the pull-back seat), which reads "held apart" as different
 continuation profiles (HeldApart, pass 125). The author's ruling of 2026-11-26 20:56 Pacific, "B": held is said
 relative to the records the occupant keeps (Sib's Def_APFSib_HeldOnADistinctionRelativeToTheOccupantsRecords).
 In the world of record (the quarter-turn one world): a closed word that keeps no record changes no distinction,
 and each distinction is fixed by what can follow. The occupant's family at the context of two, heldTwo. Row 99.
status: Theorems about the SUPPLIED world of record. No declared input is used.
statement: in words. In the world of record, for C at least 1:
 1. A closed word that keeps no record takes no two states that differ in a distinction to two states that agree
    in it.
 2. So at the context of two it erases none of what the occupant carries there: the pair's distinction and both
    places' sides.
 3. Where a closed word that keeps no record takes two states to states with one profile, the two agreed in every
    distinction.
 4. The two states of row 99, which the blanking wire takes to one state, agree in every distinction, though their
    profiles differ.
 SO, in words: every erasing a process that keeps no record does in the world of record merges only what no
 distinction tells apart. With "held" read as the distinctions, the ruling of 11-18 holds there and follows from
 the wide sentence 11; with "held apart" read as different profiles, as pass 125 types it, it fails, and what it
 bars beyond sentence 11 is the merging of content that no record bears on.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. This rules nothing.
-/
import Theorems.Thm_APFOne_in_the_world_of_record_a_marks_wire_that_blanks_an_unrecorded_cell_keeps_no_record_in_either_half_and_erases_so_the_rider_read_inside_the_world_changes_nothing
import Definitions.Def_APFOne_TheOccupantWhereTheCoupledStepLives

set_option autoImplicit false
namespace APFOne.HeldReadings

open LawsOfForm APFPaper1.Continuation APFPaper6.TurnRule3 APFOne.Quarter
open APFMark.Inside (twoModulators)

/-- 1. A closed word that keeps no record takes no two states that differ in a distinction to two that agree in
it. -/
theorem a_closed_word_that_keeps_no_record_erases_no_distinction (g : APFOne.Ctx) (W : Word APFOne.Fr g g)
    (x x' y y' : StQ g) (hk : keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag g W = ∅)
    (he : Executes stepQO W x y) (he' : Executes stepQO W x' y') (f : StQ g → Bool) (hf : DeltaQ g f)
    (h : f x ≠ f x') : f y ≠ f y' := by
  intro hy
  apply h
  rw [← a_closed_quarter_turn_word_that_keeps_no_record_changes_no_distinction g W x y hk he f hf,
    ← a_closed_quarter_turn_word_that_keeps_no_record_changes_no_distinction g W x' y' hk he' f hf]
  exact hy

/-- 2. At the context of two it erases none of what the occupant carries there. -/
theorem a_closed_word_that_keeps_no_record_erases_none_of_what_the_occupant_carries (p0 : V3) :
    ∀ d ∈ APFOne.heldTwo p0, ∀ (W : Word APFOne.Fr APFOne.gTwo APFOne.gTwo) (x x' y y' : StQ APFOne.gTwo),
      keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag APFOne.gTwo W = ∅ →
      Executes stepQO W x y → Executes stepQO W x' y' →
      d.val (forgetQ x) ≠ d.val (forgetQ x') → d.val (forgetQ y) ≠ d.val (forgetQ y') :=
  fun d _ W x x' y y' hk he he' h =>
    a_closed_word_that_keeps_no_record_erases_no_distinction APFOne.gTwo W x x' y y' hk he he'
      (fun z => d.val (forgetQ z)) ⟨d, rfl⟩ h

/-- 3. Where a closed word that keeps no record takes two states to one profile, the two agreed in every
distinction. -/
theorem where_a_closed_word_that_keeps_no_record_takes_two_states_to_one_profile_they_agreed_in_every_distinction
    (C : NNReal) (hC : 1 ≤ C) (g : APFOne.Ctx) (W : Word APFOne.Fr g g) (x x' y y' : StQ g)
    (hk : keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag g W = ∅)
    (he : Executes stepQO W x y) (he' : Executes stepQO W x' y')
    (h : InClassQO C g y = InClassQO C g y') (f : StQ g → Bool) (hf : DeltaQ g f) : f x = f x' := by
  have hy := each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hC g ⟨f, hf⟩ y y' h
  rw [← a_closed_quarter_turn_word_that_keeps_no_record_changes_no_distinction g W x y hk he f hf,
    ← a_closed_quarter_turn_word_that_keeps_no_record_changes_no_distinction g W x' y' hk he' f hf]
  exact hy

/-- 4. The two states of row 99 agree in every distinction. -/
theorem the_two_states_the_blanking_wire_takes_to_one_agree_in_every_distinction (a : APFOne.GCtx) (s : SQ)
    (f : StQ (a, twoModulators) → Bool) (hf : DeltaQ (a, twoModulators) f) :
    f ((s, ((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Inside.St twoModulators)) :
        StQ (a, twoModulators)) =
      f ((s, ((fun _ => Form.blank, fun j => if j = 1 then marked else Form.blank) :
        APFMark.Inside.St twoModulators)) : StQ (a, twoModulators)) := by
  obtain ⟨⟨f1, hf1⟩, rfl⟩ := hf
  rcases hf1 with ⟨d, rfl⟩ | ⟨i, rfl⟩
  · rfl
  · change APFMark.Inside.sideAt twoModulators.dims twoModulators.content i
        ((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Inside.St twoModulators) =
      APFMark.Inside.sideAt twoModulators.dims twoModulators.content i
        ((fun _ => Form.blank, fun j => if j = 1 then marked else Form.blank) : APFMark.Inside.St twoModulators)
    have key : ∀ k : Fin (twoModulators.dims.1 + 1),
        APFMark.Inside.sideAt twoModulators.dims twoModulators.content k
          ((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Inside.St twoModulators) =
        APFMark.Inside.sideAt twoModulators.dims twoModulators.content k
          ((fun _ => Form.blank, fun j => if j = 1 then marked else Form.blank) :
            APFMark.Inside.St twoModulators) := by decide
    exact key i

/-- 4. So they agree in every distinction, though their profiles differ. -/
theorem the_profile_tells_apart_two_states_that_no_distinction_tells_apart (C : NNReal) (a : APFOne.GCtx)
    (s : SQ) :
    (∀ f, DeltaQ (a, twoModulators) f →
      f ((s, ((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Inside.St twoModulators)) :
          StQ (a, twoModulators)) =
        f ((s, ((fun _ => Form.blank, fun j => if j = 1 then marked else Form.blank) :
          APFMark.Inside.St twoModulators)) : StQ (a, twoModulators))) ∧
    InClassQO C (a, twoModulators)
        ((s, ((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Inside.St twoModulators)) :
          StQ (a, twoModulators)) ≠
      InClassQO C (a, twoModulators)
        ((s, ((fun _ => Form.blank, fun j => if j = 1 then marked else Form.blank) :
          APFMark.Inside.St twoModulators)) : StQ (a, twoModulators)) :=
  ⟨fun f hf => the_two_states_the_blanking_wire_takes_to_one_agree_in_every_distinction a s f hf,
    APFOne.RiderInside.the_two_states_have_different_profiles_in_the_world_of_record C a s⟩

end APFOne.HeldReadings
