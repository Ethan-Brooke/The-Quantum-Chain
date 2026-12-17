/-
APF Foundation Ledger — private research, Seeker 192
name: APFSeeker_an_interrupted_input_reaches_the_predecessor_at_every_start_only_on_E4
title: An interrupted input reaches the preceding phase on all four starts exactly on E4
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 190 coverage and the finite input response of Seeker 192.
statement: Among drawings calibrated on the ordinary trajectories and held half turn, one input schedule relative to the starting input reaches the entire preceding vector on every phase exactly for E4.
-/
import Definitions.Def_APFSeeker_AnyReturnToRestUsingOnlyTheInputOfTheRing

set_option autoImplicit false

namespace Seeker.Revive192

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open Seeker.Time185
open APFOne.TurnWriter
open Seeker.Return (cls)
open APFOccupant.OnTheOriginal (Obj profileReading)
open APFMark.Inside (twoModulators Wire)
open APFMark.Wired
open Seeker.Held094 (memory94 setWord94 decode94)
open Seeker.Cells151 (residual readCell)

open Seeker.Origin188 (Gates answer op run turn)
open Seeker.Split150 (feedback)

open APFSib.EightMarks (Net HalfTurn inputAt e4Net valueOf)

open Seeker.Origin188 (probeAt prefixAt result commands inspect)
open Seeker.Source190 (predict ordinary drawing possible Row)

open Seeker.Withdraw191 (pulse respond oppositeStart joined waitLow)
open APFSib.EightMarks (MeetsAll)


theorem predecessorLaw (w : Net 8) (h : ordinary w) (symm : HalfTurn w eight) :
    (∀ p : Fin 4, follow w (eight p)
      ([true,false,false,true,false,false,false,true,true,true,true].map
        (fun b => xor (input p) b)) = eight (p+3)) ↔ w = e4Net := by
  obtain ⟨ha,hb,hd,eq⟩ := Source190.covered w h symm
  rw [eq]
  generalize w 0 = a at ha ⊢
  generalize w 1 = b at hb ⊢
  generalize w 6 = d at hd ⊢
  simp [possible] at ha hb hd
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;> decide +kernel

end Seeker.Revive192
