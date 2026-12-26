/-
name: APFSib_ALaunchThatDrawsWhichBranchItIsAndThenIsTestedAsTheRecordSaysAndTheSharesSortedByTheRecord
title: A launch that draws which branch it is and then is tested as the record says and the shares sorted by the record
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: spareRing, setAside, one, along, launch, found, way, sortedOwn, sortedShare. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TagsTurnedByHalfTurnsAndARingKeptSpareThatStandsSideways
import Theorems.Thm_APFSib_The_outputs_of_a_spare_ring_say_which_branch_ran_at_one_unit_a_ring_of_the_tag_and_under_the_strict_rule_no_run_of_the_two_members_own_that_may_still_be_done_turns_the_tag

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

variable {m n k c : ℕ} {A : Context m} {F : Context n} {C : Context (m * n)}

/-- both outputs of the ring `r` -/
def spareRing (r : Fin n) : Finset (Rd n) := {(r, false), (r, true)}

/-- **the member with its spare ring set aside:** the states that read there as `x₀` does, its other rings, and the runs of its own that leave the spare ring alone -/
abbrev setAside (F : Context n) (r : Fin n) (e : Fin k ≃ {q : Fin n // Open (spareRing r) q}) (x₀ : F.X) : Context k := afterRecords F (spareRing r) e x₀

variable {r : Fin n} {e : Fin k ≃ {q : Fin n // Open (spareRing r) q}} {x₀ : F.X}

/-- its steps, as one run of the member's own -/
noncomputable def one (l : List (setAside F r e x₀).Step) : Own F := (as_one l).choose

/-- the outputs of the pair along the ring `i` of the tag, but for the spare one -/
def along (n : ℕ) (i : Fin m) (r : Fin n) : Finset (Rd (m * n)) := Finset.univ.filter fun p => (ringAt.symm p.1).1 = i ∧ (ringAt.symm p.1).2 ≠ r

variable (b : Both A F C)

/-- **one launch:** a run of the branch with its turn of the tag; the drawing that says which branch; the test, chosen by what was drawn; and the drawing along one ring of the tag -/
noncomputable def launch (t : Tags A c) (i : Fin m) (j : Fin c) (l l' : List (setAside F r e x₀).Step) : List (Act C) :=
  [.run (Own.andThen (atTag b (t.turn j)) (atIt b (one l)))] ++ (drawing (ofRing m r) ++ ([.run (atIt b (one l'))] ++ drawing (along n i r)))

/-- the pair as a launch finds it: the tag where it begins, and the member at `x` -/
noncomputable def found (C : Context (m * n)) (t : Tags A c) (x : (setAside F r e x₀).X) : C.X := (C.every (across t.start.reads (F.reads x.1))).choose

/-- the sign of the count: from the bottom up, or from the top down -/
def way (d : Bool) : ℝ := if d then -1 else 1

/-- the launches of branch `j`, each tested for an end of that same branch, as the record says. Of each bill is taken what was spent on the record, and half of what the last drawing could come to -/
noncomputable def sortedOwn (eps : ℝ) (t : Tags A c) (i : Fin m) (T : Tests' (setAside F r e x₀)) (j : Fin c) (S : List (Own (setAside F r e x₀))) (P : List (Seen (setAside F r e x₀))) : ℝ :=
  ((after S P).flatMap fun a => S.flatMap fun u => P.map fun x => billed eps (launch b t i j u.steps (T.test a.reads).steps) (found C t x.1) - eps * m - eps * k).sum

/-- **the share, read from whole bills and sorted by the record.** Its reference is launches of one branch, whichever it be, with nothing done to the member -/
noncomputable def sortedShare (eps : ℝ) (t : Tags A c) (i : Fin m) (T : Tests' (setAside F r e x₀)) (N L : ℕ) (j₀ : Fin c) (S : Fin c → List (Own (setAside F r e x₀))) (G : List (List (Seen (setAside F r e x₀)))) : ℝ :=
  (∑ j, (G.map fun P => sortedOwn b eps t i T j (S j) P).sum) / (N * (G.map fun P => sortedOwn b eps t i T j₀ (List.replicate L nothing) P).sum)

end APFSib.ItsOwnStates.BranchTag
