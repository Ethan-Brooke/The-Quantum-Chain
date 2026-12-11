/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_pattern_is_every_other_record_of_the_line_world
title: The regular pattern of joint records is pass 55's line world with every other record left out: the same order, at the records whose count and context are both even or both odd, and with no record that waits one layer in place
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_LineWorld and Thm_APFPaper6_line_world_cone (pass 55: the order "at most as many
 contexts away as records later"; waiting_one_record_is_on_the_cone, the exception at one record);
 Def_APFPaper6_JointRecordOrder; Thm_APFPaper6_far_takes_records.
consumes_inputs: none. Both worlds are SUPPLIED.
statement: (the_pattern_sits_in_the_line_world) sending a record of the pattern to the line record with
 its layer as count and its bond as context keeps the order both ways. (and_it_is_every_other_record) a
 line record comes from the pattern exactly when its count and context total an even number.
 (no_record_of_the_pattern_waits_one_layer) no two records of the pattern are one layer apart at the same
 bond.
reading: pass 55 found that in the line world a record one count later at the same context read as on
 the cone, for want of a record between. That record is not a joint record of the pattern: a context's
 next record is with its other neighbour. With records taken as joint between two contexts the exception
 does not arise, and the order alone reads the cone everywhere.
not_claimed: that the pattern is forced; anything beyond the two supplied worlds.
-/
import Definitions.Def_APFPaper6_LineWorld
import Definitions.Def_APFPaper6_JointRecordOrder
import Theorems.Thm_APFPaper6_line_world_cone
import Theorems.Thm_APFPaper6_far_takes_records

set_option autoImplicit false
namespace APFPaper6.JointRecords

theorem the_pattern_sits_in_the_line_world (e f : ℤ × ℤ) :
    ((⟨layer e, bond e⟩ : APFPaper6.LineWorld.LineRecord) ≤ ⟨layer f, bond f⟩) ↔ e ≤ f := by
  rw [APFPaper6.LineWorld.le_iff, Prod.le_def]
  unfold layer bond
  dsimp only
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

theorem and_it_is_every_other_record (x : APFPaper6.LineWorld.LineRecord) :
    (∃ e : ℤ × ℤ, layer e = x.count ∧ bond e = x.ctx) ↔ (x.count + x.ctx) % 2 = 0 := by
  constructor
  · rintro ⟨e, h1, h2⟩
    unfold layer at h1
    unfold bond at h2
    omega
  · intro h
    refine ⟨((x.count + x.ctx) / 2, (x.count - x.ctx) / 2), ?_, ?_⟩
    · unfold layer
      dsimp only
      omega
    · unfold bond
      dsimp only
      omega

theorem no_record_of_the_pattern_waits_one_layer :
    ¬ ∃ e f : ℤ × ℤ, layer f = layer e + 1 ∧ bond f = bond e := by
  rintro ⟨e, f, h1, h2⟩
  unfold layer at h1
  unfold bond at h2
  omega

end APFPaper6.JointRecords
