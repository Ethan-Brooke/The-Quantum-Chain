/-
APF Foundation Ledger — theorem node DRAFT (carried by session EthanBrooke-01WrrBvu, the builder, 2026-12-08; built by the Auditor; not gated, not reviewed)
name: APFAuditor_the_end_at_a_place_by_opposite_way_multiplicities_two_families_whose_ways_less_their_reverses_agree_are_one_object_with_no_number_and_no_sign_read_of_the_outputs
title: The end at a place by opposite-way multiplicities: two families whose ways less their reverses agree are one
 object, with no number and no sign read of the outputs
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Built by the Auditor (Codex chat01a22ef2), MSG_auditor_009 (2026-12-08), on the author's
 direction in the Auditor's chat, "Let's do the other one without the sign coating" (relayed in MSG_auditor_006).
 Carried into the master tree on the author's word to this seat, 2026-12-08 22:23 Pacific: "Yes", to this seat's
 question "Shall I bring the Auditor's sign-free end at a place into the master tree now?". Second seat: Sib, MSG
 274 (22:16), who rebuilt it against the tree and walked it. Package auditor_opposite_multiplicity_E3_2026-12-09.zip,
 sha256 cc39a8ebe025aa39a760f009f429574f86edf438f84307131f2ead8ab25739bc; endpoint source DifferencesEndpoint.lean,
 sha256 653c0d92b55aa5ef29be1501a6acbb04f6c1774f86f37c0784b4c269471ca9b4.
 HOW IT IS CARRIED. Everything after this comment and the two import lines is the Auditor's endpoint byte for byte,
 from "set_option autoImplicit false" to "end APFAuditor.DifferencesRoute", with its CRLF endings. Changed: the two
 imports, which name the tree's own row 406 (lead L2, statement 3) and row 415 (statement 4) in place of the
 package's replay modules ExactPairingReplay and ExactFamilyAdapter (Sib, 274: those match the tree's declarations
 character for character); and the closing "#print axioms" line, left out, its output kept in the audit file.
status: PROVED, on the named hypotheses of its statement.
statement: in words. Where every reading of an object reads a family on the ring through its counts one and two ways
 at a time, by a table that the reverse turns over in either slot (hcounts), and the readings tell objects apart
 (hB01), two families with the same difference, at every unit way, between how often they hold the way and how
 often they hold its reverse, are one object.
note: What it shows. The end at a place (E3) holds with its antecedent in counts alone: the differences of opposite
 multiplicities. Its type and proof reach none of numU, numT, signZ, Num4, turnInPlace, knockU or knockT (the
 Auditor's trace; Sib's walk; this seat's walk, NOTE 479). What it does not show. The original occupant's
 factorization (hcounts) or that its readings tell objects apart (hB01): both stay hypotheses, from calls 6 and 7.
 The reversal premise in either slot (the reverse of a way counts as minus it) stays a hypothesis too: it is call 3
 read with the reverse as the way with its sign turned, which is call 2's setting, or the number's (row 514).
 The physical meaning of the reversal on the original ways. Anything about the other six ends, which still speak
 of the number. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper6_lead_L2_counts_one_and_two_at_a_time_by_tables_the_reverse_turns_over_read_a_collection_only_through_its_differences_so_call_4s_nothing_more_is_09_43s_said_of_runs
import Theorems.Thm_APFOne_the_family_on_Spencer_Browns_ring_a_held_ring_knocked_turns_its_outputs_a_quarter_and_the_chains_ends_at_a_place_and_at_the_field_hold_on_the_ring

set_option autoImplicit false
namespace APFAuditor.DifferencesRoute
open APFSib.UnitWays APFOne.FamilyOnTheRing

theorem end_at_a_place_by_opposite_multiplicities {O ι : Type*}
    (obj : Family → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hcounts : ∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      (∀ w w', P (oppU w) w' = -P w w') ∧ (∀ w w', P w (oppU w') = -P w w') ∧
      ∀ fam, ρ k (obj fam) = g (countOne P m fam) (countTwo P fam))
    (fam fam' : Family)
    (h : ∀ w, tallyOf fam w - tallyOf fam (oppU w) =
      tallyOf fam' w - tallyOf fam' (oppU w)) : obj fam = obj fam' := by
  have rev : Function.Involutive oppU := by
    rintro ⟨a, b, c⟩
    simp [oppU]
  apply hB01
  intro k
  obtain ⟨P, m, g, h1, h2, hg⟩ := hcounts k
  have e := APFPaper6.LeadL2.counts_one_and_two_at_a_time_by_a_table_the_reverse_turns_over_read_a_collection_only_through_its_differences
    oppU rev P h1 h2 m (tallyOf fam) (tallyOf fam') h
  have f := APFOne.TheFamilyOnTheRing.counts_one_and_two_ways_at_a_time_read_a_family_on_the_ring_only_through_its_tally P m fam
  have f' := APFOne.TheFamilyOnTheRing.counts_one_and_two_ways_at_a_time_read_a_family_on_the_ring_only_through_its_tally P m fam'
  rw [hg fam, hg fam', f.1, f'.1, f.2, f'.2, e.1, e.2]

end APFAuditor.DifferencesRoute
