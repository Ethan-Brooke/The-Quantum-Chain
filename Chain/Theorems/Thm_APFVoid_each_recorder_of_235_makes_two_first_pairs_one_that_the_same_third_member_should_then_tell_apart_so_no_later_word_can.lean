/-
name: APFVoid_each_recorder_of_235_makes_two_first_pairs_one_that_the_same_third_member_should_then_tell_apart_so_no_later_word_can
title: Each recorder of 235 makes two first pairs one that the same third member should then tell apart, so no later word can
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet 899029b9f, 10370df33 and 6286b42a1, astra/01a27746/join_deletion_235, 22 December 2026; research, carried under record 196, after the
 author's word to the builder of 10:22, "Add voids work". Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 On the original receiver at the original three epsilon, for the ordinary recorder and for the relative one:
 1. deletions: two first pairs, with the same third member offered, would by deleting an opposite pair leave opposite single members.
 2. survivors: on single members one fixed test, of cell 17, runs on the one and not on the other.
 3. collision: once either first pair is recorded, the two have the same future, with or without the extra knock of row 4161. So no word after them,
    common to both, can bring that test to run on the one and not on the other.
note: Void: these are actual preparations of 235. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheTwoFirstPairsForEachRecorderAndTheTestOfCell17
import Theorems.Thm_APFVoid_on_the_paid_receiver_of_235_one_fixed_word_erases_a_pair_of_settings_beside_a_held_spectator_exactly_when_the_two_are_opposite
import Definitions.Def_APFVoid_TheSameFutureTheFixedWordThatErasesAPairAndTheWordThatOffersOneBesideASpectator

set_option autoImplicit false

namespace Astra.ThirdLiar235

open LawsOfForm APFPaper1.Continuation APFOne APFOne.TurnWriter

open APFOne.OccupiedFlight (charge)

open Seeker

open Seeker.Dispatch (Room keys)

open Seeker.Knock132 Seeker.Self232 Seeker.Keep233 Seeker.Hand234 Seeker.Join235

open Astra.JoinDeletion235

open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

open Seeker.Domain089 (serveThenSettle89 afterService89)

open Seeker.Pair083 (named83)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

/-- Deletion is the specification being tested, expressed as actual three-member
    multisets. The same incoming third is −B for both recorders. -/
theorem deletions (rel : Bool) :
    (∃ k : Signs, ({(firstPair rel).1,(firstPair rel).2,negSign B} : Multiset Signs) =
      {k,negSign k,negSign (positive rel)}) ∧
    (∃ k : Signs, ({(secondPair rel).1,(secondPair rel).2,negSign B} : Multiset Signs) =
      {k,negSign k,positive rel}) := by
  cases rel
  · exact ⟨⟨A,by decide⟩,⟨B,by decide⟩⟩
  · exact ⟨⟨B,by decide⟩,⟨B,by decide⟩⟩

theorem pointer (p : paid C hr x w s) :
    cell17 C x w ↔ (signAt s 1).2 = true := by
  have budget : calibration gTwo keys ≤ cap C gTwo := by
    have h := p.2.1.2
    change calibration gTwo (charge w) ≤ cap C gTwo at h
    rwa [p.2.2.2.1] at h
  have sub := cellTestKeys90 17
  have own : calibration gTwo (charge (cellTest90 17)) ≤ cap C gTwo :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card sub)) budget
  apply (p.2.2.2.2.2 ask17).trans
  change ((∃ z, Executes step ask17 s z) ∧ calibration gTwo (keys ∪ charge ask17) ≤ cap C gTwo) ↔
    value (s.2.2 17) = true
  have sub' : charge ask17 ⊆ keys := sub
  rw [Finset.union_eq_left.mpr sub',and_iff_left budget]
  exact (show (∃ z, Executes step ask17 s z) ↔ InClass C gTwo s ⟨gTwo,ask17⟩ from
    ⟨fun h => ⟨h,own⟩,fun h => h.1⟩).trans (cellTestRuns90 C s 17)

/-- Actual singleton templates, with the same physical reference and one fixed probe. -/
theorem survivors (p : paid C hr x w s) (rel : Bool) :
    ∃ (u v : Offer) (y z : Room),
      paid C hr x (w.append u) y ∧ paid C hr x (w.append v) z ∧
      signAt y 1 = negSign (positive rel) ∧ signAt z 1 = positive rel ∧
      cell17 C x (w.append u) ∧ ¬ cell17 C x (w.append v) := by
  obtain ⟨u,y,py,_,_,hy⟩ := pairAfter p origin (negSign (positive rel))
  obtain ⟨v,z,pz,_,_,hz⟩ := pairAfter p origin (positive rel)
  refine ⟨u,v,y,z,py,pz,hy,hz,?_,?_⟩
  · rw [pointer py,hy]; cases rel <;> decide
  · rw [pointer pz,hz]; cases rel <;> decide

private theorem input (p : paid C hr x w s) (turn : Bool) :
    paid C hr x (before turn w) (atInput turn s) ∧ (atInput turn s).1 = s.1 ∧
    (signAt (atInput turn s) 0, signAt (atInput turn s) 1) =
      preSigns turn (signAt s 0,signAt s 1) := by
  cases turn
  · exact ⟨p,rfl,rfl⟩
  · exact ⟨turnPaid p 1,rfl,Prod.ext (signOther s 1 0 (by decide)) (signTurn s p.2.2.1.2.2 1)⟩

theorem collision (p : paid C hr x w s) (rel turn : Bool) :
    ∃ (u v : Offer) (y z : Room),
      signAt y 0 = (firstPair rel).1 ∧ signAt y 1 = (firstPair rel).2 ∧
      signAt z 0 = (secondPair rel).1 ∧ signAt z 1 = (secondPair rel).2 ∧
      paid C hr x (record rel turn (w.append u)) (finish rel (atInput turn y)) ∧
      paid C hr x (record rel turn (w.append v)) (finish rel (atInput turn z)) ∧
      sameFuture C x (record rel turn (w.append u)) (record rel turn (w.append v)) ∧
      ∀ suffix : Offer, ¬ (cell17 C x ((record rel turn (w.append u)).append suffix) ∧
        ¬ cell17 C x ((record rel turn (w.append v)).append suffix)) := by
  obtain ⟨u,y,py,gy,ay,by'⟩ := pairAfter p (firstPair rel).1 (firstPair rel).2
  obtain ⟨v,z,pz,gz,az,bz⟩ := pairAfter p (secondPair rel).1 (secondPair rel).2
  obtain ⟨p1,g1,s1⟩ := input py turn
  obtain ⟨p2,g2,s2⟩ := input pz turn
  rw [ay,by'] at s1
  rw [az,bz] at s2
  have eq : sameFuture C x (record rel turn (w.append u)) (record rel turn (w.append v)) := by
    apply (paidFutures p1 p2 ((g1.trans gy).trans (g2.trans gz).symm) rel).mpr
    unfold onPair
    rw [show signAt (atInput turn y) 0 = _ from congrArg Prod.fst s1,
      show signAt (atInput turn y) 1 = _ from congrArg Prod.snd s1,
      show signAt (atInput turn z) 0 = _ from congrArg Prod.fst s2,
      show signAt (atInput turn z) 1 = _ from congrArg Prod.snd s2]
    cases rel <;> cases turn <;> decide
  refine ⟨u,v,y,z,ay,by',az,bz,recordPaid p1 rel,recordPaid p2 rel,eq,?_⟩
  intro suffix h
  have same := eq gTwo (suffix.append ask17)
  apply h.2
  simpa only [cell17,Word.append_assoc] using
    (same.mp (by simpa only [cell17,Word.append_assoc] using h.1))

end Astra.ThirdLiar235
