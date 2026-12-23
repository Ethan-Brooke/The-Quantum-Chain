/-
name: APFBuilder_TheRingsOwnKnocksAsOneHoldAndARunThatKeepsNoRecordAndDoesWhatAHoldDoes
title: The rings' own knocks as one hold, and a run that keeps no record and does what a hold does
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 22 December 2026, on Auditor 279 and the author's words of the day: 08:01 "No, I want k1 discharged,
 let's finish this", and 09:12 "is auditor correct that what is asked is a k1 requirement? Can we comply?"; research, carried under record 196.
status: definitions only.
statement: in words.
 1. turns: each ring turned by its own knocks, none, once, twice or three times.
 2. DoesAs: a run that keeps no record, goes through from every state with no record kept, and does to its reading what the hold does.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper5_K2_the_three_closure_facts_derived
import Theorems.Thm_APFBuilder_the_rebuilt_occupant_is_one_of_the_occupants_on_which_K1_as_Paper_5_asks_it_holds_so_what_that_theorem_takes_is_met_together
import Theorems.Thm_APFBuilder_on_every_occupant_of_B06_in_held_rings_K1s_classes_are_the_original_objects_and_each_score_is_the_bill_of_a_protocol_that_draws_what_two_objects_have_alike
import Theorems.Thm_APFAuditor_with_the_holds_of_a_test_fixed_before_the_preparation_one_greatest_draw_is_admitted_and_its_bill_is_the_score_less_half_of_the_whole

set_option autoImplicit false

namespace APFBuilder.K1Bound

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.K1FromTheTable

open APFSib.HeldRingWorld (Rd Hold)

open APFBuilder.K1Closed APFBuilder.K1Families APFSib.K1Experiments APFAuditor.List273

variable {n : ℕ}

/-- Each ring turned by its own knocks, `b` and `c` saying how many on each: none, once, twice or three times. -/
def turns (b c : Fin n → Bool) : Hold n := ⟨1, b, c⟩

section Form

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
  [∀ g, DecidableEq (Record g)]

/-- A run that keeps no record and does to every state with no record kept what the hold `h` does to its reading. -/
def DoesAs (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g)) {g : Context} (rings : Raw g → Outs (n + 1))
    (bare : Raw g → Prop) (W : Word Frag g g) (h : Hold n) : Prop :=
  keptByFragments keptFrag g W = ∅ ∧ ∀ x, bare x → (∃ y, Executes step W x y) ∧
    ∀ y, Executes step W x y → bare y ∧ readAgainst (rings y) = h.act (readAgainst (rings x))

end Form

end APFBuilder.K1Bound
