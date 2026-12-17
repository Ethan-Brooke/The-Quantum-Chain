/-
APF Foundation Ledger — private research, Seeker 226
name: APFSeeker_each_leg_of_the_linked_flight_has_its_literal_tick_and_book
title: Travel preserves the book and both link tables while a positive selection keeps the chosen part
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, Sib 559, TrialField140, Trial142, Seeker 225.
statement: Travel preserves the book and both link tables while a positive selection keeps the chosen part. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_OneTubeAndTwoReadingsOfTheFirstTick

set_option autoImplicit false

namespace Seeker.Tube226

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open APFOne.TubeForm (tubeFormLinks)
open APFSib.Undoing (nudgedTube)
open Seeker.TrialField140 (liftRoom setFirst)
open Seeker.Trial142 (served reached context flight)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (keys)
open Seeker.Price086 (bill86)
open APFPaper6.TwoWaysGrid (JField zeroJ)
open Seeker.Trial142 (clock tick)
open APFPaper6.TwoWays (Joint2 firstOpen gainFirst)
open Seeker.Native142 (slice)

theorem travel (m n : Nat) (x : StQ (context m)) :
    Executes stepQO (fly m n) x (out m x n) ∧ charge (fly m n) = ∅ ∧
    (out m x n).1.1.1 = x.1.1.1 ∧ (out m x n).2 = x.2 ∧ (out m x n).1.2 = x.1.2 := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    refine ⟨(executes_append stepQO _ _ _ _).mpr ⟨_,ih.1,_,⟨trivial,rfl⟩,rfl⟩,?_,ih.2.2⟩
    rw [fly,charge_append,ih.2.1,Finset.empty_union]
    rfl

theorem field (m n : Nat) (x : StQ (context m)) (v : V3 → Joint2)
    (f : x.1.1.2 = slice v) (l : x.1.2.1 = tubeFormLinks) :
    (out m x n).1.1.2 = slice (flow m v n) := by
  induction n with
  | zero => exact f
  | succ n ih =>
    change APFSib.Links.tickFirstThrough (clock (m+n)+1)
      ((out m x n).1.2.1 (clock (m+n)+1)) (out m x n).1.1.2 = _
    rw [(travel m n x).2.2.2.2,l,ih]
    exact Native142.sliceTick _ _ _

theorem sliceOpen (v : V3 → Joint2) (p : V3) (a : Bool) :
    TwoWaysGrid.openFirstAt p a (slice v) ↔ firstOpen a (v p) := by
  constructor
  · rintro ⟨q,h⟩
    by_cases e : q = site
    · simpa [slice,e] using h
    · have z : firstOpen a zeroJ := by simpa [slice,e] using h
      cases a <;> exact False.elim (z rfl)
  · exact fun h => ⟨site,by simpa [slice] using h⟩

theorem getIff (x y : StQ (context 1)) (p : V3) (a : Bool) :
    Executes stepQO (get p a) x y ↔ runsQO (make p a) x ∧ y = actQO (make p a) x := by
  constructor
  · rintro ⟨_,⟨h,rfl⟩,_,⟨_,rfl⟩,rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    have on : runsQO (read p a) (actQO (make p a) x) := by
      change Function.update x.1.1.1 (entry p a) true (entry p a) = true
      exact Function.update_self ..
    exact ⟨_,⟨h,rfl⟩,_,⟨on,rfl⟩,rfl⟩

theorem extract (x : StQ (context 1)) (v : V3 → Joint2)
    (f : x.1.1.2 = slice v) (p : V3) (a : Bool) :
    (actQO (make p a) x).1.1.2 =
    slice (fun q => if q = p then gainFirst a (v p) else zeroJ) := by
  change TwoWaysGrid.madeFirstF p a x.1.1.2 = _
  rw [f]
  funext i j
  by_cases r : j = site
  · simp [TwoWaysGrid.madeFirstF,slice,r]
  · cases a <;> simp [TwoWaysGrid.madeFirstF,slice,r,gainFirst,zeroJ]

end Seeker.Tube226
