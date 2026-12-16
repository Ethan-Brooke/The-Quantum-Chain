/-
APF Foundation Ledger — private research, Seeker 196
name: APFSeeker_the_reached_two_context_tally_is_the_held_family_number
title: The two physical views and their held family have the same tally
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, native Trial150, Sib 495 Part 10 and record 155. Supplied original receiver.
status: Proved for private research on the stated readings.
statement: Use the original FamilyN, waysN and numN along with the existing record 155 comparison. This is a held representation of sign readings.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No independent receiver creation.
-/
import Definitions.Def_APFSeeker_AFamilyReadFromBothBanksOfOnePhysicalReceiver

set_option autoImplicit false

namespace Seeker.Relay196

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFMark.Inside (twoModulators numOfTwo signZ firstOf secondOf readsCell Wire)
open APFPaper6.TurnRule3 (Num4)
open APFPaper6.MarkWorld (relay)
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89)
open Seeker.Interface149 (input eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Frame194 (Pair paired reading served)
open APFOccupant.AnyRings (CtxN FamilyN waysN tallyN numN numN_parts a_familys_number_is_its_members_sum)
open Seeker.HeldEnd097 (reading97)
open APFPaper5.K1.SideAndRing (held)
open APFSib.Undoing (splitA splitB famSum famPlus Raw Family)

theorem onOne (c : CtxN 2) (k : Fin 2) :
    numN (waysN c) k = ⟨signZ ((c k).2 3), signZ ((c k).2 7)⟩ := by
  apply Zsqrtd.ext
  · rw [(numN_parts _ _).1]
    simp only [waysN]
    cases h : (c k).2 3 <;> cases l : (c k).2 7 <;> norm_num [signZ]
  · rw [(numN_parts _ _).2]
    simp only [waysN]
    cases h : (c k).2 3 <;> cases l : (c k).2 7 <;> norm_num [signZ]

theorem primary (t : Room) : asGrid (numN (waysN (context89 t.2))) = reading t := by
  rw [asGrid,onOne,onOne]
  rfl

theorem asHeldWays (c : CtxN 2) : waysN (asHeld c) = waysN c := by
  funext v
  have eq : RingTest.readD (asHeld c v.1) = RingTest.readD (c v.1) :=
    (RingTest.stateFacts _).2.1
  have e3 : (asHeld c v.1).2 3 = (c v.1).2 3 := congrArg Prod.fst eq
  have e7 : (asHeld c v.1).2 7 = (c v.1).2 7 := congrArg Prod.snd eq
  simp only [waysN,e3,e7]

theorem heldReadback (t : Room) :
    (represented t).length = 2 ∧
    (∀ c ∈ represented t, ∀ k, held (c k)) ∧
    tallyN (represented t) = tallyN (views t) ∧
    reading97 (represented t) = reading97 (views t) := by
  have tally : tallyN (represented t) = tallyN (views t) := by
    simp only [represented,views,tallyN,List.map_cons,List.map_nil,asHeldWays]
  refine ⟨rfl,?_,tally,Builder515.reading_of_numN _ _ (congrArg numN tally)⟩
  intro c hc k
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hc
  exact (RingTest.stateFacts _).1

theorem fromViews (t : Room) :
    ((views t).map fun c => asGrid (numN (waysN c))) = members t ∧
    ((represented t).map fun c => asGrid (numN (waysN c))) = members t := by
  constructor <;>
    simp only [represented,views,List.map_cons,List.map_nil,asHeldWays,
      primary,(shown t).1,members]

theorem tallyRead (t : Room) :
    asGrid (numN (tallyN (views t))) = famPlus (reading t) (backSigns t) := by
  rw [a_familys_number_is_its_members_sum]
  simp only [views,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [← (shown t).1,← primary t,← primary (moved flip t)]
  rfl

theorem bothHeadings (v : Fin 2 → GaussianInt) : asPair (asGrid v) = v := by
  funext i
  fin_cases i <;> rfl

end Seeker.Relay196
