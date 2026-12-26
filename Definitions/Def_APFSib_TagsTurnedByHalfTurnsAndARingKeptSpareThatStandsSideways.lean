/-
name: APFSib_TagsTurnedByHalfTurnsAndARingKeptSpareThatStandsSideways
title: Tags turned by half turns and a ring kept spare that stands sideways
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: Halves, Sideways, ofRing, Left, sgn, halfTurns, Tags.few. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_BranchesEachWithItsTurnOfASecondMemberCalledTheTagAndAllOfThemBroughtTogetherAsOne
import Theorems.Thm_APFSib_Write_on_a_second_member_which_branch_was_run_and_bring_the_branches_together_and_on_the_prepared_pair_every_share_is_what_it_is_for_the_branches_kept_apart

set_option autoImplicit false

namespace APFSib.ItsOwnStates.BranchTag

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant hiding share Question Asked Change paid sound fragment changes the_bills_say the_share_is_a_trace every_channel_is_approached every_measurement_is_approached every_change_is_a_channel the_far_end_as_ruled the_two_members_compose shares_of_each_multiply

open APFSib.EveryContext APFSib.AnyContext

open APFSib.DrawnOccupant (DataRun Settled' data testsOf they_test MarksAll settled_by_the_readings)

open APFSib.StandsFor (Own nothing words one_matrix own_of own_family words_there nothing_num sum_times one_effect effect_herm rests_goes_with_effects)

open scoped ComplexOrder

variable {m n c : ℕ} {A : Context m} {F : Context n} {C : Context (m * n)}

/-- a state whose rings each have both outputs marked, or neither: as half turns leave one -/
def Halves (o : Outs m) : Prop := ∀ i, o (i, false) = o (i, true)

/-- a ring that stands with one output marked and one not -/
def Sideways (o : Outs n) (r : Fin n) : Prop := o (r, false) ≠ o (r, true)

/-- the outputs of the pair that belong to the ring `r` of the member, whatever the ring of the tag -/
def ofRing (m : ℕ) (r : Fin n) : Finset (Rd (m * n)) := Finset.univ.filter fun p => (ringAt.symm p.1).2 = r

/-- the family that branch `j` leaves, its tag and all -/
def Left (t : Tags A c) (j : Fin c) (Q : List (Seen C)) : Prop := ∃ w : Fin n → ℂ, ∀ i r, number Q (ringAt (i, r)) = phases (t.at j).reads i * w r

/-- the signs: one for each two strings of `p` bits -/
def sgn {p : ℕ} (u x : Fin p → Bool) : ℤ := ∏ q, if (u q && x q) = true then -1 else 1

/-- half turns of the rings in a list -/
def halfTurns (l : List (Fin m)) : List (RMove m) := l.flatMap fun k => [.knock k, .knock k]

/-- and fewer branches can use them -/
def Tags.few {c' : ℕ} (t : Tags A c) (h : c' ≤ c) : Tags A c' := ⟨t.start, fun j => t.turn (Fin.castLE h j), fun _ _ ne => t.apart _ _ fun e => ne (Fin.castLE_injective h e)⟩

end APFSib.ItsOwnStates.BranchTag
