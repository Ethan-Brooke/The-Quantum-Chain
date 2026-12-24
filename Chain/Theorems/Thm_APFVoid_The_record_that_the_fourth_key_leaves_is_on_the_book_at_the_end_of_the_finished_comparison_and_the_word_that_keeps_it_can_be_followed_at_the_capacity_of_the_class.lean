/-
name: APFVoid_The_record_that_the_fourth_key_leaves_is_on_the_book_at_the_end_of_the_finished_comparison_and_the_word_that_keeps_it_can_be_followed_at_the_capacity_of_the_class
title: The record that the fourth key leaves is on the book at the end of the finished comparison, and the word that keeps it can be followed at the capacity of the class
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 051, can an earlier answer survive the last member of a merge on 096 (Closet void/early-096), 23 December 2026, 20:03, in the layout of its Standalone051. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 book, service.
note: The word is put in once, before the last member, and is the same for all that is compared. The list of visits is made from the held experiment. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_With_a_fourth_key_one_fixed_probe_made_while_the_comparison_is_live_leaves_a_record_that_the_last_member_and_the_finish_do_not_take_away_and_it_can_be_read_again
import Definitions.Def_APFVoid_AProbeAtEighteenTheReadOfItsRecordAndAComparisonInterruptedByIt

set_option autoImplicit false

noncomputable section

namespace Astra.Keeper051

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open Lone096 (Tap Tape add play done val cell)

open Lone096.Tap

open Divide047 (point atEnd equal)

open Balance046 (together)

open JointReading096 (finalRoom)

open LineWire096 (finish)

open LiveRounds096 (three four)

open Local046 (suffix)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal firstLap secondLap)

open TwoWaysGrid (JField tickFirst tickSecond)

open Reopen096 (Live)

open SingleReturn096 (single)

open Sweep096 (back)

open NativeGuard096 (data)

open Flight047 (R S)

open Erase047 (writes)

open Seeker.Cells151 (residual)

open Store051 (path addr hit)

open APFOne.TicksBeforePair (site)

theorem book (p r : Tape) (q : Bool) (z : Room)
    (h : Executes step (path q p r) source z) :
    z.1.1=Function.update EmissionMultiplicity.kept.1.1 (addr q) true := by
  obtain ⟨x,i,a⟩ := (executes_append step _ _ _ _).mp h
  obtain ⟨v,⟨_,⟨_,rfl⟩,e⟩,b⟩ := (executes_append step _ _ _ _).mp a
  change act (hit q) x=v at e
  subst v
  obtain ⟨t,c,d⟩ := (executes_append step _ _ _ _).mp b
  obtain ⟨_,⟨_,rfl⟩,f⟩ := d
  change t=z at f
  subst z
  obtain ⟨F,k,_⟩ := Tail051.finishMoves r
  rw [(k c).1]
  obtain ⟨s,j,_⟩ := Live051.track p
  have eq := (Seeker.Pair083.reached83 _ i).symm.trans (Seeker.Pair083.reached83 _ j.1)
  change Function.update x.1.1 (addr q) true=_
  rw [eq,j.2.2.1,LapTests096.coordinates]
  rfl

theorem service (p r : Tape) (q : Bool) (h : InClass 2 gTwo source ⟨gTwo,path q p r⟩)
    (hr : Respects 2) :
    ∃ z, Executes step (path q p r) source z ∧ z.1.1 (addr q)=true ∧
      Seeker.Return.satisfies 2 hr z ∧ (charge (path q p r)).card=4 ∧
      ∀ {g : Ctx} (u : Word Fr gTwo g),
        InClass 2 gTwo source ⟨g,(path q p r).append u⟩ ↔
        (∃ y, Executes step u z y) ∧ calibration gTwo (charge (path q p r) ∪ charge u) ≤ cap 2 gTwo := by
  obtain ⟨z,e,a,m⟩ := Store051.retained p r q h
  refine ⟨z,e,a,?_,Store051.cost _ _ _,?_⟩
  · have pair : z.1.1 (TiedGrid.pairRec (0,0) site false)=true := by
      rw [book p r q z e, Function.update_of_ne (by simp [TiedGrid.pairRec,addr,TiedGrid.wayRec])]
      rfl
    have sides (i) : (dMarksTwo i).val z = true := by
      change (LawsOfForm.value (z.2.1 i) || _) = true
      rw [m,Written096.initial i]; rfl
    intro d hd
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hd
    rcases Finset.mem_insert.mp hv with eq | more
    · subst v; exact pair
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp more; exact sides i
  · intro g u
    refine and_congr ?_ ?_
    · constructor
      · rintro ⟨y,f⟩
        obtain ⟨t,j,k⟩ := (executes_append step _ _ _ _).mp f
        rw [(Seeker.Pair083.reached83 _ j).symm.trans (Seeker.Pair083.reached83 _ e)] at k
        exact ⟨_,k⟩
      · rintro ⟨y,k⟩
        exact ⟨y,(executes_append step _ _ _ _).mpr ⟨_,e,k⟩⟩
    · change calibration gTwo (charge ((path q p r).append u)) ≤ _ ↔ _
      rw [charge_append]

end Astra.Keeper051
