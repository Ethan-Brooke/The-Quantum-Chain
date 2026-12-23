/-
name: APFSib_the_four_rings_of_one_context_held_as_pairs_of_its_two_members_read_pairOf_and_a_step_of_either_is_the_one_quarter_turn_of_whatever_joint_it_reads
title: The four rings of one context, held as pairs of its two members, read pairOf, and a step of either is the one quarter turn of whatever joint it reads
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, two members of one context, the shortest form of the full argument, Closet 73118a32a, 23 December 2026, on the author's word to him of 07:22, "Yes"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. the_context_reads_pairOf: two members of two rings each, whose readings read as x and as y; their pairs on the four rings of one context read `pairOf x y`, all four entries.
 2. a_step_of_either_is_the_one_step: a step of all that is the one's is the same hold as a step of all that is the other's, and it is the one quarter turn of whatever joint the context reads.
 3. and_sums_of_pairs: whatever the context holds, drawn twice, is a sum of pairs. done_every_ring: a knock of every ring turns each ring's number by a quarter.
note: So with "two occupants at one place are two members of one context" both of P10's sentences follow, the first for drawings taken twice. That sentence is a restatement no weaker than P10, and is not ruled. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AFamilyOfReadingsOfTwoRingsReadAsANumberAndOneOfFourRingsReadAsAJointOfTwo
import Theorems.Thm_APFSib_the_two_members_readouts_commute_share_one_quarter_turn_and_generate_every_readout_and_the_composite_is_the_whole_complex_tensor_product
import Theorems.Thm_APFSib_if_two_at_one_place_are_one_occupant_each_takes_one_own_step_forward_or_back_so_the_steps_are_the_same_or_the_one_still_says_who_stepped
import Definitions.Def_APFSib_FormalSumsOfAMembersRunsDoneOnTheContextOneMembersRunsAfterTheOthersAndFamiliesTakenPairByPair
import Definitions.Def_APFSib_TwoAtOnePlaceAsOneOccupantWithOneOwnStep

set_option autoImplicit false

namespace APFSib.OneContextIsP10

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant

open APFPaper6.TurnRule3 (Num4)

open APFPaper6.TwoWays (Joint2 pairOf cmul jquarter quarter)

/-- **The four rings of one context, held as pairs of its two members, read `pairOf` of their numbers.** -/
theorem the_context_reads_pairOf (F G : List (Outs 2)) (x y : Num4) (hF : Reads F x) (hG : Reads G y) :
    ReadsJoint (pairs F G) (pairOf x y) := by
  obtain ⟨f0, f1⟩ := hF
  obtain ⟨g0, g1⟩ := hG
  have i2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [pairs_num] <;> simp only [f0, f1, g0, g1, pairOf, cmul] <;> push_cast <;>
    linear_combination (norm := ring_nf) (0 : ℂ) * i2 <;> (simp only [Complex.I_sq]; ring)

theorem done_every_ring (Q : List (Outs (2 * 2))) (r : Fin (2 * 2)) :
    famNum (done (everyRing (2 * 2)) Q) r = Complex.I * famNum Q r := by
  have one : ∀ q : Outs (2 * 2), phases ((everyRing (2 * 2)).act q) r = Complex.I * phases q r := by
    intro q
    rw [unit_of_a_hold]
    simp [everyRing, unitOf]
  induction Q with
  | nil => simp [done, famNum]
  | cons q Q ih =>
      have : done (everyRing (2 * 2)) (q :: Q) = (everyRing (2 * 2)).act q :: done (everyRing (2 * 2)) Q := rfl
      rw [this, famNum_cons, famNum_cons, Pi.add_apply, Pi.add_apply, ih, one]; ring

/-- **P10's second sentence.** A step of all that is the one's, and a step of all that is the other's, are one and the same
step of the context, and it is the one quarter turn of whatever joint the context reads. -/
theorem a_step_of_either_is_the_one_step (Q : List (Outs (2 * 2))) (J : Joint2) (h : ReadsJoint Q J) :
    firsts 2 (everyRing 2) = seconds 2 (everyRing 2) ∧
    ReadsJoint (done (firsts 2 (everyRing 2)) Q) (jquarter J) ∧ ReadsJoint (done (seconds 2 (everyRing 2)) Q) (jquarter J) := by
  have e := one_knock_of_either_is_one_knock_of_the_context (m := 2) (n := 2)
  have key : ReadsJoint (done (everyRing (2 * 2)) Q) (jquarter J) := by
    obtain ⟨a, b, c, d⟩ := h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [done_every_ring] <;> simp only [a, b, c, d, jquarter, quarter] <;> push_cast <;>
      ring_nf <;> simp only [Complex.I_sq] <;> ring
  exact ⟨e.1.trans e.2.symm, by rw [e.1]; exact key, by rw [e.2]; exact key⟩

/-- **P10's first sentence, as far as whole drawings go.** Whatever the context holds, drawn twice, is a sum of pairs. -/
theorem and_sums_of_pairs (Q : List (Outs (2 * 2))) :
    ∃ L : List (Outs 2 × Outs 2), ∀ i, oriented (Q ++ Q) i = oriented (L.map fun p => across p.1 p.2) i :=
  whatever_it_holds_is_a_sum_of_pairs Q

end APFSib.OneContextIsP10
