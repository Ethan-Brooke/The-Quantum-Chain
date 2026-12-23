/-
name: APFSib_with_one_ring_at_each_combination_of_two_sides_each_pairs_of_the_two_numbers_read_pairOf_and_a_turn_of_either_is_the_one_quarter_turn_of_the_joint
title: With one ring at each combination of two sides each, pairs of the two numbers read pairOf, and a turn of either is the one quarter turn of the joint
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10 from one context, Closet 06955c303, 23 December 2026, on the author's word to him of 07:47, "yes - but i want p10 derived"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 On the premises of `InOneContext`, with nothing more than the two headings.
 1. own_hold_of_either: a step of all that is the one's, and of all that is the other's, is a knock of every ring.
 2. P10_from_one_context: with two sides each, the rings are the four rings of one context, pairs of the two numbers read `pairOf`, whatever is held there, drawn twice, is a sum of pairs, and a turn of either
    is one and the same hold and is the one quarter turn of whatever joint is read.
note: So both of P10's sentences follow from those premises, the first for drawings taken twice. The premise that each of the two has a ring at every potential state has no source in the basement's sentence. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheRingsOfTwoOccupantsInOneContextNumberedByTheCombinationsOfTheirSides
import Theorems.Thm_APFSib_if_the_rings_of_two_in_one_context_run_through_every_potential_state_and_no_record_tells_two_at_one_state_apart_there_is_one_ring_at_each_and_it_is_of_both
import Theorems.Thm_APFSib_the_four_rings_of_one_context_held_as_pairs_of_its_two_members_read_pairOf_and_a_step_of_either_is_the_one_quarter_turn_of_whatever_joint_it_reads
import Definitions.Def_APFSib_TwoOccupantsInOneContextWithRingsThatRunThroughItsPotentialStates
import Definitions.Def_APFSib_AFamilyOfReadingsOfTwoRingsReadAsANumberAndOneOfFourRingsReadAsAJointOfTwo

set_option autoImplicit false

namespace APFSib.OneRingForEachCombination

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.OneContextIsP10

open APFPaper6.TurnRule3 (Num4)

open APFPaper6.TwoWays (Joint2 pairOf cmul jquarter quarter)

variable {m n : ℕ} {Pot Ring K V : Type*}

variable {side₁ : Pot → Fin m} {side₂ : Pot → Fin n} {through : Ring → Pot} {first second : Ring → Prop} {ρ : K → Ring → V}

theorem own_hold_of_either (h : InOneContext side₁ side₂ through first second ρ) (o : NothingMore side₁ side₂) :
    ownHold (numbered h o) first = everyRing (m * n) ∧ ownHold (numbered h o) second = everyRing (m * n) := by
  constructor <;> simp [ownHold, everyRing, (each_ring_is_of_both h _).1, (each_ring_is_of_both h _).2]

/-- **5. P10, both sentences, at `pairOf`.** Two occupants in one context, two sides each, and nothing more.
* Their rings are the four rings of one context, ring `(i, j)` at the combination of side `i` and side `j`.
* Pairs of their two numbers read as `pairOf`.
* Whatever is held there, drawn twice, is a sum of pairs.
* A turn of either is one and the same hold, and it is the one quarter turn of whatever joint is read. -/
theorem P10_from_one_context {side₁ side₂ : Pot → Fin 2}
    (h : InOneContext side₁ side₂ through first second ρ) (o : NothingMore side₁ side₂) :
    (∀ r, numbered h o r = ringAt (side₁ (through r), side₂ (through r))) ∧
    (∀ (F G : List (Outs 2)) (x y : Num4), Reads F x → Reads G y → ReadsJoint (pairs F G) (pairOf x y)) ∧
    (∀ Q : List (Outs (2 * 2)), ∃ L : List (Outs 2 × Outs 2), ∀ i,
      oriented (Q ++ Q) i = oriented (L.map fun p => across p.1 p.2) i) ∧
    ownHold (numbered h o) first = ownHold (numbered h o) second ∧
    (∀ (Q : List (Outs (2 * 2))) (J : Joint2), ReadsJoint Q J →
      ReadsJoint (done (ownHold (numbered h o) first) Q) (jquarter J) ∧
      ReadsJoint (done (ownHold (numbered h o) second) Q) (jquarter J)) := by
  obtain ⟨a, b⟩ := own_hold_of_either h o
  refine ⟨fun _ => rfl, the_context_reads_pairOf, and_sums_of_pairs, a.trans b.symm, fun Q J q => ?_⟩
  have key := (a_step_of_either_is_the_one_step Q J q).2.1
  rw [(one_knock_of_either_is_one_knock_of_the_context (m := 2) (n := 2)).1] at key
  exact ⟨by rw [a]; exact key, by rw [b]; exact key⟩

end APFSib.OneRingForEachCombination
