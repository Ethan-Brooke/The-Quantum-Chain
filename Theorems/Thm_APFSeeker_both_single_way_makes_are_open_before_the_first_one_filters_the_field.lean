/-
APF Foundation Ledger — private research, Seeker 272
name: APFSeeker_both_single_way_makes_are_open_before_the_first_one_filters_the_field
title: Both single way makes are open before filtering and the two arms differ after it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Before117, Source241, Remainder269 and Witness271.
statement: Both single way makes are open before filtering and the two arms differ after it. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheOldFirstAddressAndOneNewSecondWayAddressAfterService

set_option autoImplicit false

namespace Seeker.Contact272

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open Seeker.Before117 (mirror spin reflectAt reflectTick)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four five slot atGate matched)
open Seeker.Fork240 (hops joined both endRoom finish close takeSide after first singleTest
  test readBoth entry check pos keeps readIff firstRun keptTask notPair freeHops)
open Seeker.Witness271 (back inlet serves bothOrders)
open Seeker.Home263 (outputField)
open Seeker.Raw267 (reference)

/-- Only the first clock enters a first-way address. -/
theorem sameSlot : entry true false = slot := rfl

theorem distinctNew : Fork240.key false false ∉ four := by
  rw [four,Finset.mem_insert]
  exact fun p => p.elim (by intro h; cases h) (Fork240.fresh false false).1

theorem directions (r : RingTest.D) (e : Bool) :
    let j := Fork240.mix (outputField (back (inlet r e)))
    TwoWays.firstOpen false (j (pos false) (pos true)) ∧
    TwoWays.secondOpen false (j (pos true) (pos false)) ∧
    (TwoWays.secondOpen false (TwoWays.gainFirst false (j (pos false) (pos false))) ↔
      e = false) := by
  dsimp only [outputField]
  rw [(Fork240.mixedLaw _ _ _ _).2.2.1,(Fork240.mixedLaw _ _ _ _).2.1,
    (Fork240.mixedLaw _ _ _ _).2.2.2]
  simp only [TwoWays.firstOpen,TwoWays.secondOpen,TwoWays.gainFirst,MarkWorld.SideOpen]
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> cases e <;> decide +kernel

theorem contacts (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (e : Bool) :
    let s := joined (ready (atGate m e))
    s.1.1 (entry true false) = true ∧ s.1.1 (entry false false) = false ∧
    runs (takeSide true false) s ∧ runs (takeSide false false) s ∧
    (runs (takeSide false false) (first s false) ↔ e = false) := by
  intro s
  obtain ⟨_,_,_,_,out⟩ := serves C hc hr m e
  have fld : s.1.2 = Fork240.mix (outputField (back (inlet (reference m) e))) :=
    congrArg Fork240.mix out
  obtain ⟨p,q,b⟩ := directions (reference m) e
  have bk := Witness271.book m e
  refine ⟨(bk _).mpr (Or.inr sameSlot),?_,⟨pos true,?_⟩,⟨pos true,?_⟩,?_⟩
  · exact Bool.eq_false_iff.mpr (fun h =>
      (by decide : ¬ (entry false false = Write259.key ∨ entry false false = slot))
        ((bk _).mp h))
  · change TwoWays.firstOpen false (s.1.2 (pos false) (pos true))
    rw [fld]
    exact p
  · change TwoWays.secondOpen false (s.1.2 (pos true) (pos false))
    rw [fld]
    exact q
  · rw [Fork240.secondOpen,fld]
    exact b

end Seeker.Contact272
