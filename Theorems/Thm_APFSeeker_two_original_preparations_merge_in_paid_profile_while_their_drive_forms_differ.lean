/-
APF Foundation Ledger — private research, Seeker 198
name: APFSeeker_two_original_preparations_merge_in_paid_profile_while_their_drive_forms_differ
title: Two reached alternatives have identical paid futures and different retained raw drive syntax
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 501, Seeker 197, the native B06 kept fragment, E4 wires and typed execution.
statement: Two reached alternatives have identical paid futures and different retained raw drive syntax. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_drive_forms_retain_both_openings_as_syntax

set_option autoImplicit false

namespace Seeker.Kept198

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFMark.Inside (twoModulators signZ Wire runWire drawCell)
open APFPaper6.TurnRule3 (Num4 weight)
open APFPaper6.MarkWorld (relay SideOpen partOn)
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89)
open Seeker.Interface149 (input eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Frame194 (Pair paired reading served vector)
open Seeker.Relay196 (bank members present reopened recoverWire)
open APFSib.Undoing (famSum)
open APFOne.RelativeRead (eqE)
open Seeker.Split150 (tick)

open Seeker.Drive197
open Seeker.Relay196 (send tap storeWord recoverWord)
open Seeker.Cells151 (residual readCell bit)

open Seeker.Withdraw191 (joined)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem collision (p : Fin 4) :
    let x : Pair := (p,p+2)
    let y : Pair := (p,p+2+1)
    cycle x = cycle y ∧
    lit false (relay (vector x)) = true ∧ lit false (relay (vector y)) = false := by
  fin_cases p <;> decide +kernel

theorem sameAfter {p : Fin 4} (h : served C hr b w s (p,p+2)) :
    let t := after 1 s
    let v := w.append (nativeWord 1)
    residual C s ≠ residual C t ∧
    joined C hr b (w.append lap) (v.append lap) (endRoom s) (endRoom t) ∧
    openings (bank s) ≠ openings (bank t) ∧ endRoom s ≠ endRoom t := by
  have y := Frame194.secondPaid h
  have f := law h
  have g := law y
  obtain ⟨eq,l,r⟩ := collision p
  rw [eq] at f
  have ge : (endRoom s).1 = (endRoom (after 1 s)).1 :=
    (witness h).2.2.1.trans ((Knock132.gridFixed 1 s).symm.trans (witness y).2.2.1.symm)
  have ne : openings (bank s) ≠ openings (bank (after 1 s)) := by
    intro e
    have side := congrArg Prod.snd e
    change lit false (famSum (members (bank s))) =
      lit false (famSum (members (bank (after 1 s)))) at side
    rw [view h,view y,l,r] at side
    exact Bool.false_ne_true side.symm
  refine ⟨?_,Frame194.coincide f g ge,ne,?_⟩
  · intro e
    have bad := congrArg Prod.snd (Frame194.recover h y e)
    exact (show ∀ u : Fin 4, u ≠ u+1 by decide) (p+2) bad
  · intro e
    exact ne ((earlier s).symm.trans ((congrArg terms e).trans (earlier _)))

theorem reachedCollision (h : served C hr b w s a) :
    ∃ v : LocalWord, ∃ x : Room,
    served C hr b v x (a.1,a.1+2) ∧ residual C x ≠ residual C (after 1 x) ∧
    joined C hr b (v.append lap) ((v.append (nativeWord 1)).append lap)
      (endRoom x) (endRoom (after 1 x)) ∧
    openings (bank x) ≠ openings (bank (after 1 x)) ∧
    endRoom x ≠ endRoom (after 1 x) := by
  have r := Frame194.secondPaid (Frame194.secondPaid (prepare h))
  have e : a.1+1+1 = a.1+2 := (show ∀ i : Fin 4, i+1+1 = i+2 by decide) _
  rw [e] at r
  exact ⟨_,_,r,sameAfter r⟩

end Seeker.Kept198
