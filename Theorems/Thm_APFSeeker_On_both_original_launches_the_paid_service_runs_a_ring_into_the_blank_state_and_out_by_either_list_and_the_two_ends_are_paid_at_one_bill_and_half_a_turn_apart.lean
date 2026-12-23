/-
name: APFSeeker_On_both_original_launches_the_paid_service_runs_a_ring_into_the_blank_state_and_out_by_either_list_and_the_two_ends_are_paid_at_one_bill_and_half_a_turn_apart
title: On both original launches the paid service runs a ring into the blank state and out by either list, and the two ends are paid at one bill and half a turn apart
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 362 (Closet seeker/362), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. realize, throughout, blank, exit_paid: the lists as free wires, with the task kept at each cut.
 2. fork, named: one room from which both ends follow.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheWiresIntoTheBlankRingAndTheTwoWaysOutAsPaidEnds
import Theorems.Thm_APFSeeker_One_fixed_list_blanks_a_ring_crossed_back_after_one_change_from_every_settled_start_and_from_the_blank_ring_two_lists_of_three_lead_to_two_settled_ends
import Definitions.Def_APFSeeker_ListsOfGatesToRefreshAndTheTwoWaysOutOfTheBlankRing

set_option autoImplicit false

namespace Blank362

open CausalOrder

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf knockSecondWire)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Meet317

open APFBuilder.OccupantRebuilt (ringsOf ofMarks)

open RawRotation (PairState)

open WireCheck (tracks raw raw_out)

open ReentryStudy OwnMotion ServedStudy CompletionStudy

open APFSib.E4AsWritten (TurnsSome)

open APFPaper5.K1.SideAndRing (knock St)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

/-- Each selected update is the existing guarded second-bank wire. -/
theorem realize (p : Active C hr x w s) (l : List Selection) :
    let t := actW s (l.map mask)
    let z := bank s.2 1
    bank t.2 0 = bank s.2 0 ∧ bank t.2 1 = (z.1, finish z.1 z.2 l) := by
  induction l generalizing s w with
  | nil => exact ⟨rfl,rfl⟩
  | cons q l ih =>
    obtain ⟨a,b⟩ := masked p q
    obtain ⟨e,g⟩ := ih (one_active p (mask q))
    rw [b] at g
    exact ⟨e.trans a,g⟩

/-- Every finite prefix of either schedule carries the full serving task.
    This predicate does not require that both rings be settled yet. -/
theorem throughout (p : paid C hr x w s) (n : ℕ) (b : Bool) (j : ℕ) :
    let l := (stem n ++ lastThree b).take j
    Executes step (appendW l) s (actW s l) ∧ charge (appendW l) = ∅ ∧
    Active C hr x (w.append (appendW l)) (actW s l) := by
  intro l
  have a := all_prefixes (start_active p) l
  exact ⟨a.1,suffix_empty l,a.2⟩

/-- After two crossings with one effective refresh between them, four
    fixed masks and n pairs of full refreshes, the second bank is blank.
    The input is back, the reference bank is fixed and service stays live. -/
theorem blank (p : paid C hr x w s) (n : ℕ) :
    let l := stem n
    let t := actW s l
    let v := w.append (appendW l)
    Executes step (appendW l) s t ∧ charge (appendW l) = ∅ ∧
    Active C hr x v t ∧ bank t.2 0 = bank s.2 0 ∧
    bank t.2 1 = ((bank s.2 1).1,dark) ∧ ¬paid C hr x v t := by
  intro l t v
  obtain ⟨a,h⟩ := all_prefixes (start_active p) l
  have p0 := (all_prefixes (start_active p) (crossAt 1)).2
  obtain ⟨r,g⟩ := at_cross p 1 (by decide)
  obtain ⟨e,f⟩ := realize p0 (enter ++ delay n)
  have z : held (bank s.2 1) := p.2.2.1.2.2 1
  rw [g,(entry _ z).1,(wait_any _ z n).2] at f
  have t1 : bank t.2 1 = ((bank s.2 1).1,dark) := by
    dsimp only [t,l,stem,actW]
    rw [List.foldl_append]
    exact f
  refine ⟨a,suffix_empty _,h,?_,t1,?_⟩
  · dsimp only [t,l,stem,actW]
    rw [List.foldl_append]
    exact e.trans r
  · intro hp
    have bad := ((paid_iff h).mp hp).2
    rw [t1] at bad
    exact (oscillates _).1 bad

theorem exit_paid (p : Active C hr x w s) (h0 : held (bank s.2 0))
    (d : Bool) (h1 : bank s.2 1 = (d,dark)) (b : Bool) :
    Returns C hr x w s b d := by
  obtain ⟨r,g⟩ := all_prefixes p (lastThree b)
  obtain ⟨a,e⟩ := realize p (exitMasks b)
  obtain ⟨_,f,hz,_,k⟩ := after_exit d b
  rw [h1] at e
  have y : bank (actW s (lastThree b)).2 1 = target d b := e.trans f
  refine ⟨r,suffix_empty _,(paid_iff g).mpr ?_,a,y,?_⟩
  · exact ⟨a.symm ▸ h0,y.symm ▸ hz⟩
  · rw [y]
    exact k

theorem fork (p : paid C hr x w s) (n : ℕ) : Fork C hr x w s n := by
  obtain ⟨_,_,h,e,f,k⟩ := blank p n
  have held0 : held (bank (actW s (stem n)).2 0) := by
    rw [e]; exact p.2.2.1.2.2 0
  have ex := exit_paid h held0 _ f
  refine ⟨h,k,e,f,ex,?_⟩
  dsimp only
  rw [(ex false).2.2.2.2.1,(ex true).2.2.2.2.1]
  exact opposite _

open Seeker.Prediction312 (respects)

open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)

/-- Both original launches, the actual registered service, its designated
    carrier, the keeper, the whole task and the settled cut before any fork. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    let hr := respects hc
    let x := start site b named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord ∧
    Executes step sameWord.1.2 x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    Seeker.Return.cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).1.2 (flatWrite named83) (flatFinish named83) ∧
    Seeker.Return.satisfies C hr (flatFinish named83) ∧
    paid C hr x serveThenSettle89 (afterService89 named83) ∧
    ∀ n, Fork C hr x serveThenSettle89 (afterService89 named83) n := by
  obtain ⟨a,c,d,e,f,g,h,i,_⟩ := Seeker.Certain316.named C hc b
  have p := named_start C hc b
  exact ⟨a,c,d,e,f,g,h,i,p,fork p⟩

end Blank362
