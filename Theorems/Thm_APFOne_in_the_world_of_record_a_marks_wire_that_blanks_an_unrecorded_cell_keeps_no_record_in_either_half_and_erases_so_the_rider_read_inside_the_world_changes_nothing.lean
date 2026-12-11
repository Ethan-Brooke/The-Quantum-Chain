/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFOne_in_the_world_of_record_a_marks_wire_that_blanks_an_unrecorded_cell_keeps_no_record_in_either_half_and_erases_so_the_rider_read_inside_the_world_changes_nothing
title: The rider of the ruling of 2026-11-18 read inside the world of record: at the context of the grid and the two modulators, a marks wire that blanks an unrecorded cell keeps no record in either half of the world, runs from every state, and takes two states with different profiles in the world of record to one state; so reading "no record anywhere" as no record in either half changes nothing, since the world has no surroundings in which the blanked content could be kept
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 08:11 Pacific: "Yes", to this seat's "type the rider and see whether
 the ring meets the ruling once its settling counts as a record. Want me to set that up with Sib?" The ruling of
 2026-11-18 14:37 HST with its rider, as the pull-back seat recorded it: "'Keeps no record' means no record anywhere:
 a commitment across an interface counts as one"; its typing NoFreeWordErases (pass 127), which does not type the
 rider. Sib's check of 07:48 (row 96) and this seat's pass 273 (row 98). The quarter-turn one world (the world of
 record) and its lemma that one class there gives one class in the marks.
status: Theorems about the SUPPLIED world of record. The rider is read here as: no record kept in either half of the
 world, the grid's or the marks'. That reading is this seat's, not ruled.
statement: in words. At the context (a, the two modulators) of the world of record, for any grid context a:
 1. The marks wire that redraws the first place's first ring cell blank, and every other cell as it is, keeps no
    record in either half of the world.
 2. It runs from every state.
 3. Two states with the same grid part, one with nothing drawn in the marks and one with only that ring cell marked,
    have different profiles in the world of record.
 4. The wire takes the two to one state.
 SO, in words: read inside the world, the rider changes nothing; a process of the world of record keeps no record
 anywhere in it and erases. For the rider to bear, the world needs surroundings in which erased content is kept.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. This rules nothing.
-/
import Theorems.Thm_APFOne_the_quarter_turn_one_world_meets_every_declared_form_in_every_context_a_turn_carries_every_word_and_at_even_links_it_is_the_one_world

set_option autoImplicit false
namespace APFOne.RiderInside

open LawsOfForm APFPaper1.Continuation APFOne.Quarter
open APFMark.Inside (Wire runWire twoModulators)

theorem the_blanking_wire_keeps_no_record_in_either_half (a : APFOne.GCtx) :
    APFOne.keptFrag (a, twoModulators) _ _
      (APFOne.Fr.marks a (APFMark.Words.Fr.wire twoModulators ((fun k => Expr.var k.val), fun l =>
        if l = 1 then Expr.blank else Expr.var (twoModulators.dims.1 + 1 + l.val)))) = ∅ := by
  simp only [APFOne.keptFrag, Finset.map_eq_empty]
  ext i
  simp only [Finset.notMem_empty, iff_false]
  intro hi
  obtain ⟨z, hz⟩ := (APFMark.Words.what_a_wire_keeps twoModulators ((fun k => Expr.var k.val), fun l =>
    if l = 1 then Expr.blank else Expr.var (twoModulators.dims.1 + 1 + l.val)) i).mp hi
  apply hz
  fin_cases i <;> rfl

theorem the_blanking_wire_runs_from_every_state (a : APFOne.GCtx) (x : StQ (a, twoModulators)) :
    runsQO (APFOne.Fr.marks a (APFMark.Words.Fr.wire twoModulators ((fun k => Expr.var k.val), fun l =>
      if l = 1 then Expr.blank else Expr.var (twoModulators.dims.1 + 1 + l.val)))) x := trivial

theorem the_two_states_have_different_profiles_in_the_world_of_record (C : NNReal) (a : APFOne.GCtx) (s : SQ) :
    InClassQO C (a, twoModulators)
        ((s, ((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Inside.St twoModulators)) :
          StQ (a, twoModulators)) ≠
      InClassQO C (a, twoModulators)
        ((s, ((fun _ => Form.blank, fun j => if j = 1 then marked else Form.blank) :
          APFMark.Inside.St twoModulators)) : StQ (a, twoModulators)) := by
  intro h
  have hm := APFOne.Quarter.the_same_class_in_the_quarter_turn_one_world_gives_the_same_class_in_the_marks C a
    twoModulators _ _ h
  have h2 := ((APFMark.Words.two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell
    twoModulators _ _).mp hm).2 1
  change value (((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Inside.St twoModulators).2 1) = value (((fun _ => Form.blank, fun j => if j = 1 then marked else Form.blank) : APFMark.Inside.St twoModulators).2 1) at h2
  exact absurd h2 (by decide)

theorem the_blanking_wire_takes_the_two_states_to_one (a : APFOne.GCtx) (s : SQ) :
    actQO (APFOne.Fr.marks a (APFMark.Words.Fr.wire twoModulators ((fun k => Expr.var k.val), fun l =>
        if l = 1 then Expr.blank else Expr.var (twoModulators.dims.1 + 1 + l.val))))
        ((s, ((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Inside.St twoModulators)) :
          StQ (a, twoModulators)) =
      actQO (APFOne.Fr.marks a (APFMark.Words.Fr.wire twoModulators ((fun k => Expr.var k.val), fun l =>
        if l = 1 then Expr.blank else Expr.var (twoModulators.dims.1 + 1 + l.val))))
        ((s, ((fun _ => Form.blank, fun j => if j = 1 then marked else Form.blank) :
          APFMark.Inside.St twoModulators)) : StQ (a, twoModulators)) := by
  show (s, runWire twoModulators.dims ((fun k => Expr.var k.val), fun l =>
        if l = 1 then Expr.blank else Expr.var (twoModulators.dims.1 + 1 + l.val)) ((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Inside.St twoModulators)) =
    (s, runWire twoModulators.dims ((fun k => Expr.var k.val), fun l =>
        if l = 1 then Expr.blank else Expr.var (twoModulators.dims.1 + 1 + l.val)) ((fun _ => Form.blank, fun j => if j = 1 then marked else Form.blank) : APFMark.Inside.St twoModulators))
  congr 1
  decide

end APFOne.RiderInside
