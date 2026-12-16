/-
APF Foundation Ledger — private research, Seeker 189
name: APFSeeker_the_original_held_start_has_both_responses_at_three_keys
title: The original service has different later responses at the same three keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Native continuation runs of 188 and 189 after the one common preparation and sign intervention.
statement: The turn alone and four high commands agree on both signs but a subsequent original test distinguishes them. Continuing the same turn by distinct updates separates the drawings at every length three plus an even number.
-/
import Theorems.Thm_APFSeeker_the_same_sign_turn_leaves_the_common_held_cycle

set_option autoImplicit false

namespace Seeker.Sign189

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


theorem differentCut (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (n : Fin 4) (hp : atPhase 0 (reached 0 n.val home) 0) :
    let s := reached 0 n.val home
    let y := Origin188.result s [2]
    let z := Origin188.result s [1,1,1,1]
    Complete C hr b (Origin188.prefixAt n [2]) y ∧
    Complete C hr b (Origin188.prefixAt n [1,1,1,1]) z ∧
    (context89 y.2 0).1 = (context89 z.2 0).1 ∧
    (context89 y.2 0).2 3 = (context89 z.2 0).2 3 ∧
    (context89 y.2 0).2 7 = (context89 z.2 0).2 7 ∧
    cls C y ≠ cls C z ∧
    Complete C hr b (Origin188.probeAt n [2] [0,0]) (Origin188.result y [0,0]) ∧
    ¬ InClass C gTwo (launch b) ⟨gTwo,Origin188.probeAt n [1,1,1,1] [0,0]⟩ := by
  let s := reached 0 n.val home
  have cutAt (u : List (Fin 3)) :
      context89 (Origin188.result s u).2 0 = (false,run (eight 0) u) :=
    (Origin188.extend C hr b _ s (eight 0) u
      (beforeTests C hc hr b 0 n.val) (drawn 0 n.val) hp).2.2.1
  obtain ⟨a,_,_,_,_,_,_,yes,r⟩ := Origin188.trial C hc hr b n hp [2] [0,0]
  obtain ⟨d,_,_,_,_,_,no,_,r'⟩ := Origin188.trial C hc hr b n hp [1,1,1,1] [0,0]
  have h : answer [2] [0,0] = true := by decide +kernel
  have g : answer [1,1,1,1] [0,0] ≠ true := by decide +kernel
  refine ⟨a,d,?_,?_,?_,?_,yes h,fun e => g (no.mp e)⟩
  · rw [cutAt,cutAt]
  · rw [cutAt,cutAt]
    decide +kernel
  · rw [cutAt,cutAt]
    decide +kernel
  · intro eq
    have paid := Profile186.toSpent C _ _ eq
    exact g (r'.mp ((iff_of_eq (congrFun paid _)).mp (r.mpr h)))

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ n : Fin 4, ∀ b : Bool,
      let s := reached 0 n.val home
      let y := Origin188.result s [2]
      HeldGrid138.OriginalRun C hr b 0 ∧
      Complete C hr b (startLeg 0 n.val) s ∧ atPhase 0 s 0 ∧
      leg n [2] = Origin188.prefixAt n [2] ∧ finish s [2] = y ∧
      Complete C hr b (Origin188.prefixAt n [2]) y ∧
      ∀ k : ℕ, let v : List (Fin 3) := [0,0,0] ++ List.replicate (2*k) 0
        Complete C hr b ((Origin188.prefixAt n [2]).append (Origin188.commands v))
          (Origin188.result y v) ∧
        charge (Origin188.probeAt n [2] v) = keys ∧
        ¬ InClass C gTwo (launch b) ⟨gTwo,Origin188.probeAt n [2] v⟩ ∧
        Complete C hr b ((leg n [2]).append (words v)) (finish y v) ∧
        Complete C hr b (offer n [2] v) (finish y v) := by
  obtain ⟨n,ok⟩ := Origin188.named C hc hr
  refine ⟨n,?_⟩
  intro b
  obtain ⟨orig,start,hp,_⟩ := ok b
  refine ⟨orig,start,hp,rfl,rfl,(differentCut C hc hr b n hp).1,?_⟩
  intro k
  let v : List (Fin 3) := [0,0,0] ++ List.replicate (2*k) 0
  obtain ⟨_,a,_,_,_,bill,accepted,_,_⟩ := Origin188.trial C hc hr b n hp [2] v
  obtain ⟨_,d,_,_,_,_,_,yes,_⟩ := trial C hc hr b n hp [2] v
  have no : answer [2] v = false := congrFun (repeated k).1 3
  have hit : reply [2] v = true := congrFun (repeated k).2 3
  exact ⟨a,bill,fun e => Bool.false_ne_true (no.symm.trans (accepted.mp e)),d,yes hit⟩

end Seeker.Sign189
