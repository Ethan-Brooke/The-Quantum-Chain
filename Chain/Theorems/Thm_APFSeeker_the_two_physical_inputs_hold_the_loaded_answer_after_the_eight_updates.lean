/-
APF Foundation Ledger — private research, Seeker 260
name: APFSeeker_the_two_physical_inputs_hold_the_loaded_answer_after_the_eight_updates
title: The E4 inputs keep the actual opening decision through both four-step responses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, Source241, Arrival255, Start256, Gate258, Write259 and Drive197.
statement: The E4 inputs keep the actual opening decision through both four-step responses. Original supplied world. Comparison through the original writer, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_displayed_relay_sum_needs_only_the_held_pair

set_option autoImplicit false

namespace Seeker.Feed260

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Read246
open Seeker.Timing247 (onset captured observe tag enter)
open Seeker.Contact249
open Seeker.Origin248 (entrance earlierSign)
open Seeker.Ancestry250 (cutAt high)
open Seeker.Arrival255
open Seeker.Start256
open Seeker.Gate258 (lead arrive agrees)
open Seeker.Source241 (initial written)
open Seeker.Raw243 (reset resetRun)
open Seeker.Pair083 (named83)
open Seeker.Ancestry250 (gainFor)
open Seeker.Derivation (flatWrite)
open APFPaper6.TwoWays (Joint2)
open Seeker.RingTest (J)
open Seeker.Write259 (cleared focused)
open Seeker.Relay196 (bank present)
open Seeker.Drive197 (endRoom)
open Seeker.Knock132 (after)
open Seeker.Timing247 (aim)
open Seeker.Raw243 (native headings)
open Seeker.Domain089 (context89)
open Seeker.Frame194 (paired reading)
open Seeker.RingTest (readD)
open Seeker.Relay196 (members reopened)
open Seeker.Drive197 (lit loaded toggle)
open APFPaper6.TurnRule3 (Num4)
open APFPaper6.MarkWorld (relay)
open APFSib.Undoing (famSum)
open APFMark.Inside (signZ drawCell)
open LawsOfForm (value)

open Seeker.Interface149 (input eight)
open Seeker.Drive197 (next)

theorem driveByPhase (s : Room) (p r : Fin 4) (e : paired s (p,r)) :
    drives s = (input p,input r) ∧
    outputs s = ((eight p 3,eight p 7),(eight r 3,eight r 7)) := by
  have a : context89 s.2 0 = (input p,eight p) := e.1
  have b : context89 s.2 1 = (input r,eight r) := e.2
  unfold drives outputs view
  rw [a,b]
  exact ⟨rfl,rfl⟩

theorem driven (s : Room) (h : stable s) :
    let x := (outputs s).1
    let y := (outputs s).2
    drives (loaded (bank s)) = drives (endRoom s) ∧
    drives (endRoom s) =
      (toggle (x.1 == x.2) (mask s).1,toggle (!(y.1 == y.2)) (mask s).2) := by
  intro x y
  obtain ⟨p,r,e⟩ := phases s h
  have t : paired (reopened (bank s)) (p,r+1) := Relay196.restored (nextPair s p r e)
  have g := Drive197.follows (bank s) p (r+1) t
  have done : drives (endRoom s) = (input (next p (mask s).1),input (next (r+1) (mask s).2)) :=
    (driveByPhase _ _ _ g).1
  have changeInput : ∀ j : Fin 4, ∀ b : Bool, input (next j b) = toggle (input j) b :=
    by decide +kernel
  rw [changeInput,changeInput] at done
  constructor
  · rw [done]
    have a : context89 (reopened (bank s)).2 0 = (input p,eight p) := t.1
    have b : context89 (reopened (bank s)).2 1 = (input (r+1),eight (r+1)) := t.2
    unfold drives
    rw [Drive197.inputs,Drive197.inputs,a,b]
    rfl
  · have k : ∀ j : Fin 4, input j = (eight j 3 == eight j 7) ∧
        input (j+1) = !(eight j 3 == eight j 7) := by decide +kernel
    dsimp only [x,y]
    rw [done,(driveByPhase s p r e).2,(k p).1,(k r).2]

end Seeker.Feed260
