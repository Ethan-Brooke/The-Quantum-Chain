/-
APF Foundation Ledger — private research, Seeker 192
name: APFSeeker_the_backward_word_works_at_every_held_phase_of_the_same_original_service
title: The backward word is available at every held phase after original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The master serving process and the known original preparation from the 186 phase tests. A separate reachable pulse demonstrates loss of drive-only rest on that very ring.
statement: One preparation works for either launch. All four reached phases accept the same backward word and the ordinary forward knock in either order. Both low starts also accept the interrupted intervention with the full charge.
-/
import Theorems.Thm_APFSeeker_the_served_ring_can_still_be_restored_by_turning_the_signs_before_the_next_tick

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


theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ n : Fin 4, ∀ b : Bool,
      let s := reached 0 n.val home
      let w := startLeg 0 n.val
      HeldGrid138.OriginalRun C hr b 0 ∧ Complete C hr b w s ∧ atPhase 0 s 0 ∧
      ∀ p : Fin 4,
        let y := reached 0 p.val s
        let v := w.append (knocks 0 p.val)
        Complete C hr b v y ∧ atPhase 0 y p ∧
        Complete C hr b (v.append back) (previous y) ∧ atPhase 0 (previous y) (p+3) ∧
        Complete C hr b (v.append forward) (successor y) ∧ atPhase 0 (successor y) (p+1) ∧
        joined C hr b ((v.append back).append forward) v (successor (previous y)) y ∧
        joined C hr b ((v.append forward).append back) v (previous (successor y)) y ∧
        (p = 0 ∨ p = 2 →
          let t := result y (pulse 3)
          let a := v.append (commands (pulse 3))
          Complete C hr b a t ∧ context89 t.2 0 = (false,risk p) ∧
          (∀ u : List Bool, let z := target t false u
            Complete C hr b (a.append (schedule false u)) z ∧
            (∀ i, ¬ held (i,(context89 z.2 0).2))) ∧
          atPhase 0 (result t rescue) p ∧
          joined C hr b (a.append (commands rescue)) v (result t rescue) y) := by
  obtain ⟨n,ok⟩ := Profile186.named C hc hr 0
  refine ⟨n,?_⟩
  intro b
  obtain ⟨base,_,cost,start,_,all⟩ := ok b
  refine ⟨base,cost,start.1,?_⟩
  intro p
  let s := reached 0 n.val home
  let y := reached 0 p.val s
  obtain ⟨phase,paidHere,_⟩ := all p
  have light : ∀ i, value (y.2.1 i) = true := by
    have same : y.2.1 = s.2.1 := Prepare150.own 0 p.val s
    rw [same]
    exact drawn 0 n.val
  obtain ⟨a,x,d,z,j,k⟩ := inverse C hr b _ y paidHere light p phase
  exact ⟨paidHere,phase,a,x,d,z,j,k,fun low =>
    lastChance C hr b _ y paidHere light p low phase⟩

end Seeker.Revive192
