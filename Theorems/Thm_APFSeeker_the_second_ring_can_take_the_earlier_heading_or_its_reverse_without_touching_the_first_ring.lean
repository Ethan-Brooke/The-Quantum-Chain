/-
APF Foundation Ledger — private research, Seeker 253
name: APFSeeker_the_second_ring_can_take_the_earlier_heading_or_its_reverse_without_touching_the_first_ring
title: The conditional companion uses the actual two-knock expression and keeps the original held first reference
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Side251 and Reference252.
statement: The conditional companion uses the actual two-knock expression and keeps the original held first reference. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_ACopyOfTheEarlierHeadingOrItsReverseInTheSecondRing

set_option autoImplicit false

namespace Seeker.Origins253

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD rev J)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord after)
open APFSib.JointSheets
open Seeker.Sheet222 (joint eqSign)
open Seeker.Test231 (twice testWord checked finish)
open Seeker.Homes223 (toJ toN)
open Seeker.Read246
open APFTwoG.TwoWays (firstOpen jcmul)
open LawsOfForm APFOccupant.AnyRings APFOccupant.RingWords
open APFMark.Inside (Wire twoModulators runWire drawCell readsCell firstOf secondOf signZ)

open Seeker.Timing247
open Seeker.Source242 (partner everyWord fragment)
open APFOne.FieldContinuation (Tree)

open Seeker.Origin248 (bottom entrance)
open Seeker.Raw243 (headings)
open Seeker.Knock132 (heldAfter nativeRuns nativeCost)
open Seeker.Source241 (actualTurn opposed alive)
open Seeker.Five097 (canonical97)

open Seeker.Contact249
open Seeker.Origin248 (earlierSign turns counts)
open APFPaper6.TwoWaysGrid (JField)
open Seeker.Ancestry250
open APFOccupant.RingWordsSpread (RMove)
open APFSib.K2OnTallies (sMove sRun)
open APFOccupant APFSib.FormInSteps
open Seeker.Side251 (reading rawPair nativeRound)
open APFMark.Inside (modulator knockIn cellIn ringWireIn feedBack)
open APFMark.Wired (a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part)
open Seeker.Reference252 (saved localRing contactReadings named252)
open APFMark.Inside (knockFirstWire knockSecondWire)

theorem untouched (e : Expr) : preservesFirst (arrange e) := by
  intro m
  have f : (runWire twoModulators.dims (arrange e) m).1 = m.1 := by
    funext i
    fin_cases i <;> rfl
  refine ⟨f,Prod.ext ?_ ?_⟩
  · funext i
    fin_cases i
    rfl
  · funext i
    fin_cases i <;> rfl

theorem doubledAction (m : Memory) :
    runWire twoModulators.dims doubled m = Knock132.afterMem 0 (Knock132.afterMem 0 m) := by
  rw [doubled,APFMark.Wired.one_wire_after_another_is_a_wire,
    (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two m).1,
    (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two _).1]
  rfl

theorem pick (m : Memory) (b x y : Expr) :
    bitRead m (chooseCell b x y) = if bitRead m b then bitRead m x else bitRead m y :=
  (show ∀ a p q : Bool, (!(!a || !p) || !(!!a || !q)) = (if a then p else q) by decide)
    (bitRead m b) (bitRead m x) (bitRead m y)

theorem pickedCell (m : Memory) (e : Expr) (j : Fin 9) :
    value ((secondOf (runWire twoModulators.dims (arrange e) m)).2 j) =
      if bitRead m e then value ((firstOf m).2 j)
      else value ((firstOf (runWire twoModulators.dims doubled m)).2 j) := by
  have d : (secondOf (runWire twoModulators.dims (arrange e) m)).2 j =
      drawCell twoModulators.dims m (chooseCell e (.var (2+j.val))
        (doubled.2 ⟨j.val,by change j.val < 18; omega⟩)) := by
    fin_cases j <;> rfl
  rw [d]
  unfold bitRead
  rw [show ∀ x y, value (drawCell twoModulators.dims m (chooseCell e x y)) =
      if bitRead m e then bitRead m x else bitRead m y from pick m e]
  fin_cases j <;> rfl

theorem arrangement (s : Room) (e : Expr) :
    let z := changed (arrange e) s
    context89 z.2 0 = context89 s.2 0 ∧
    context89 z.2 1 =
      if bitRead s.2 e then context89 s.2 0 else context89 (after 0 (after 0 s)).2 0 := by
  intro z
  constructor
  · exact congrArg readsCell ((untouched e s.2).2)
  · change readsCell (secondOf (runWire twoModulators.dims (arrange e) s.2)) =
      if bitRead s.2 e then readsCell (firstOf s.2)
      else readsCell (firstOf (Knock132.afterMem 0 (Knock132.afterMem 0 s.2)))
    rw [← doubledAction]
    have k := pickedCell s.2 e 0
    cases h : bitRead s.2 e <;>
      simp only [h,Bool.false_eq_true,if_false,if_true] at k <;>
      simp only [readsCell,pickedCell,h,Bool.false_eq_true,if_false,if_true] <;>
      exact Prod.ext k rfl

theorem orientation (s : Room) (e : Expr) (h : stable s) :
    let z := changed (arrange e) s
    stable z ∧ headRead z = headRead s ∧ tag z = bitRead s.2 e ∧
    (view z).2.1 = aim (view s).1 (bitRead s.2 e) := by
  intro z
  obtain ⟨a,b⟩ := arrangement s e
  have ok : stable z := by
    intro j
    fin_cases j
    · exact a.symm ▸ h 0
    · change APFPaper5.K1.SideAndRing.held (context89 (changed (arrange e) s).2 1)
      rw [b]
      split
      · exact h 0
      · exact heldAfter 0 _ (heldAfter 0 _ h) 0
  have first : (view z).1 = (view s).1 := congrArg readD a
  have second : (view z).2.1 = aim (view s).1 (bitRead s.2 e) := by
    change readD (context89 (changed (arrange e) s).2 1) = _
    rw [b]
    cases hb : bitRead s.2 e
    · exact Raw243.twiceSelected 0 s.2 h
    · rfl
  refine ⟨ok,(heldHead z ok).trans ((congrArg J first).trans (heldHead s h).symm),?_,second⟩
  rw [Origin248.heldTag z ok,first,second]
  exact (show ∀ (d : D) (b : Bool), (d.1 == (aim d b).1) = b by decide) _ _

end Seeker.Origins253
