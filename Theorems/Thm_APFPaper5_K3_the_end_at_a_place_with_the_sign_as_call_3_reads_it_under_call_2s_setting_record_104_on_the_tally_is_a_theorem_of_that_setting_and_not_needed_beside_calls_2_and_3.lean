/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-06; not gated, not reviewed)
name: APFPaper5_K3_the_end_at_a_place_with_the_sign_as_call_3_reads_it_under_call_2s_setting_record_104_on_the_tally_is_a_theorem_of_that_setting_and_not_needed_beside_calls_2_and_3
title: The end at a place, with the sign as call 3 reads it under call 2's setting. Record 104 on the tally is a
 theorem of that setting, and is not needed beside calls 2 and 3
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-06 11:30 Pacific: "go", to step 1 of this seat's plan
 of 11:22 (record 104). A direction; not a ruling. The end it restates: row 415, statement 7, the end at a place
 on the ring, whose sign premise ("the reverse turns every reading over") is grounded on record 104 with calls 2
 and 3 (BASIS version 16). Record 104, 3 December: a held side turned over and brought back by carrying on the
 same turn is the same with a sign turned. Call 2 (record 109): record 104 set on the tally; a held way's side is
 its line, its sign the arrow, and the quarter turn the knock. Call 3 (record 109): a held way with its sign
 turned counts as minus that way. Call 12 (a) (record 110): the premise said outright. Row 369, statements 1 to
 3: the geometry of the knock on unit ways, and record 104 at the half turn is exactly the premise.
status: PROVED. No definition is added. A way's line is read as row 369 reads it: its heading, and whether its
 two outputs read alike.
statement: in words.
 1. On a way's line, the one other way is its reverse.
 2. Call 3 under call 2's setting (the other way on a way's line counts as minus the way, against every way) is
    exactly the premise that the reverse turns every reading over.
 3. So under call 3 in that form, record 104 at the half turn holds of the count: the way twice knocked scores
    as minus the way.
 4. The end at a place on the ring, with the sign premise in call 3's form: where every record of a family is a
    count one and two ways at a time by a table the knock keeps and in which the other way on a line counts as
    minus, two families of one number are one object, by B01.
note: What it shows. Under call 2's setting, record 104 on the tally is not a separate content: two quarter turns
 bring a way's line back with the arrow reversed (row 369, statement 1), and the arrow is the sign, so the way is
 brought back with its sign turned. Call 3 then says how a count reads it (2), and record 104's count form
 follows (3). The end at a place holds with its sign premise in that form (4), so it needs calls 2 and 3 and not
 record 104, nor call 12 (a), which says the premise again. What it does not show. That this comes from the mark:
 the geometry is the knock on two outputs, typed on 4 December (row 369) and again under record 122 (row 454,
 statement 5); the sign, "counts as minus", is call 3's and needs a sum. That call 2's setting is forced: it is a
 named reading. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper5_K3_record_104_set_at_the_half_turn_two_quarter_turns_of_a_held_way_count_as_the_way_with_its_sign_turned_just_when_the_reverse_turns_every_reading_over_and_four_count_nothing
import Theorems.Thm_APFOne_the_family_on_Spencer_Browns_ring_a_held_ring_knocked_turns_its_outputs_a_quarter_and_the_chains_ends_at_a_place_and_at_the_field_hold_on_the_ring

set_option autoImplicit false

namespace APFPaper5.K3.SignAsCall3Reads

open APFSib.UnitWays
open APFOne.FamilyOnTheRing

/-- **1. On a way's line, the one other way is its reverse.** -/
theorem on_a_ways_line_the_one_other_way_is_its_reverse :
    ∀ w u : UWay, ((u.1, decide (u.2.1 = u.2.2)) = (w.1, decide (w.2.1 = w.2.2)) ∧ u ≠ w) ↔ u = oppU w := by
  decide

/-- **2. Call 3 under call 2's setting is exactly the premise that the reverse turns every reading over.** -/
theorem call_3_under_call_2s_setting_is_the_reverse_turning_every_reading_over (P : UWay → UWay → ℤ) :
    (∀ w u v : UWay, (u.1, decide (u.2.1 = u.2.2)) = (w.1, decide (w.2.1 = w.2.2)) → u ≠ w →
      P u v = -P w v) ↔ (∀ w v : UWay, P (oppU w) v = -P w v) := by
  constructor
  · intro h w v
    obtain ⟨hl, hne⟩ := (on_a_ways_line_the_one_other_way_is_its_reverse w (oppU w)).2 rfl
    exact h w (oppU w) v hl hne
  · intro h w u v hl hne
    rw [(on_a_ways_line_the_one_other_way_is_its_reverse w u).1 ⟨hl, hne⟩]
    exact h w v

/-- **3. So under call 3 in that form, record 104 at the half turn holds of the count.** -/
theorem so_under_call_3_record_104_at_the_half_turn_holds_of_the_count (P : UWay → UWay → ℤ)
    (h3 : ∀ w u v : UWay, (u.1, decide (u.2.1 = u.2.2)) = (w.1, decide (w.2.1 = w.2.2)) → u ≠ w →
      P u v = -P w v) :
    ∀ (w : UWay) (m : Tally),
      ∑ v, ∑ v', single (knockU (knockU w)) v * P v v' * m v' =
        ∑ v, ∑ v', (fun u => -single w u) v * P v v' * m v' :=
  (APFPaper5.K3.HalfTurnIsSignTurned.record_104_at_the_half_turn_holds_exactly_when_the_reverse_turns_every_reading_over
    P).2 ((call_3_under_call_2s_setting_is_the_reverse_turning_every_reading_over P).1 h3)

/-- **4. The end at a place on the ring, with the sign premise in call 3's form.** -/
theorem the_end_at_a_place_on_the_ring_with_the_sign_as_call_3_reads_it_two_families_of_one_number_are_one_object
    {O ι : Type*} (obj : Family → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hcounts : ∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      (∀ w w', P (knockU w) (knockU w') = P w w') ∧
      (∀ w u v : UWay, (u.1, decide (u.2.1 = u.2.2)) = (w.1, decide (w.2.1 = w.2.2)) → u ≠ w →
        P u v = -P w v) ∧
      ∀ fam, ρ k (obj fam) = g (countOne P m fam) (countTwo P fam))
    (fam fam' : Family) (h : numT (tallyOf fam) = numT (tallyOf fam')) : obj fam = obj fam' := by
  refine APFOne.TheFamilyOnTheRing.the_end_at_a_place_on_the_ring_two_families_of_one_number_are_one_object_by_B01
    obj ρ hB01 (fun k => ?_) fam fam' h
  obtain ⟨P, m, g, hk, h3, hg⟩ := hcounts k
  exact ⟨P, m, g, hk, (call_3_under_call_2s_setting_is_the_reverse_turning_every_reading_over P).1 h3, hg⟩

end APFPaper5.K3.SignAsCall3Reads
