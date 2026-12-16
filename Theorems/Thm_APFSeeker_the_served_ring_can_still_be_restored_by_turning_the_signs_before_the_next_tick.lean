/-
APF Foundation Ledger — private research, Seeker 192
name: APFSeeker_the_served_ring_can_still_be_restored_by_turning_the_signs_before_the_next_tick
title: One intervention before the next update restores the prepared phase
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Use the actual isolated sign wire and the ordinary signal commands on a reached room. The negative part covers only input levels and ring updates.
statement: Every signal-only suffix at the stated cut executes and none yields a fixed state. A different common word including two sign turns restores each initial held phase and the entire paid continuation profile.
-/
import Theorems.Thm_APFSeeker_a_further_low_update_excludes_all_signal_only_settling_on_E4
import Theorems.Thm_APFSeeker_one_signal_word_undoes_the_ordinary_knock_in_either_order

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


theorem lastChance (C : NNReal) (hr : Respects C) (b : Bool)
    (w : LocalWord) (s : Room) (done : Complete C hr b w s)
    (lit : ∀ i, value (s.2.1 i) = true)
    (p : Fin 4) (low : p = 0 ∨ p = 2) (hp : atPhase 0 s p) :
    let t := result s (pulse 3)
    let v := w.append (commands (pulse 3))
    Complete C hr b v t ∧ context89 t.2 0 = (false,risk p) ∧
    (∀ u : List Bool, let y := target t false u
      Complete C hr b (v.append (schedule false u)) y ∧
      (∀ a, ¬ held (a,(context89 y.2 0).2))) ∧
    atPhase 0 (result t rescue) p ∧
    joined C hr b (v.append (commands rescue)) w (result t rescue) s := by
  have start : context89 s.2 0 = (false,eight p) := by
    rcases low with rfl | rfl <;> exact hp
  let t := result s (pulse 3)
  obtain ⟨a,l,e,g,r,o⟩ := Origin188.extend C hr b w s _ (pulse 3) done lit start
  obtain ⟨d,_,q,g',r',o'⟩ := Origin188.extend C hr b _ t (risk p) rescue a l e
  have phase : atPhase 0 (result t rescue) p := by
    rw [(onEdge p low).2.2] at q
    rcases low with rfl | rfl <;> exact q
  refine ⟨a,e,?_,phase,Withdraw191.sameFuture C hr b _ _ _ _ d done
    (sameClass C s _ p hp phase (g'.trans g) (r'.trans r) (o'.trans o))⟩
  intro u
  refine ⟨(paid C hr b _ t a l false u).1,?_⟩
  have eq := method t false false (risk p) u e
  unfold scheduleResult at eq
  intro sideValue h
  apply lost p low
  refine ⟨u.map (fun x => xor false x),sideValue,?_⟩
  rw [APFSib.EightMarks.e4Net_step_is_eightStep]
  rw [eq] at h
  exact h

end Seeker.Revive192
