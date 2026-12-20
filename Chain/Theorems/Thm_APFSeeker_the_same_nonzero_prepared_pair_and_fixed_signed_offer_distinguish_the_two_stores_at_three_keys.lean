/-
APF Foundation Ledger — private research, Seeker 311
name: APFSeeker_the_same_nonzero_prepared_pair_and_fixed_signed_offer_distinguish_the_two_stores_at_three_keys
title: Both stores agree at one nonzero reference pair and the same priced sign test separates their second turns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, compact 097, 222–233, 307, Sib 618, master 35114ec.
statement: Both stores agree at one nonzero reference pair and the same priced sign test separates their second turns. The original world is supplied. Current presentations do not change a past launch.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_other_four_answer_store_has_the_opposite_second_turn_on_every_held_input

set_option autoImplicit false

namespace Seeker.Product311
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

theorem reference (s : Room) (h : ∀ j, held (context89 s.2 j))
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    reading s = ⟨0,2⟩ ∧ opposite s = ⟨0,2⟩ ∧
    reading (after 0 s) = ⟨-2,0⟩ ∧ reading (after 1 s) = ⟨-2,0⟩ ∧
    opposite (after 0 s) = ⟨-2,0⟩ ∧ opposite (after 1 s) = ⟨2,0⟩ := by
  rw [(signed s h).1,(signed s h).2.1,← (equalTurns s h).1,
    reflectedSigns,multiply,multiply,signTurn s h 0,signOther s 0 1 (by decide),l,r]
  decide +kernel

/-- There is one fixed sign offer and one prefix before either choice of knocked ring or store. -/
theorem signedTrial {C : NNReal} {hr : Respects C} {x base : Room} {w : Local}
    (p : paid C hr x w base) :
    ∃ (u : Signs) (v : Local) (s : Room), decode u = ⟨-2,0⟩ ∧
      paid C hr x v s ∧ s.1 = base.1 ∧ reading s = ⟨0,2⟩ ∧ opposite s = ⟨0,2⟩ ∧
      (∀ j : Fin 2, let t := v.append (nativeWord j)
        paid C hr x t (after j s) ∧
        paid C hr x (t.append (storeWord none)) (stored none (after j s)) ∧
        paid C hr x (t.append mirrorStore) (reflected (after j s)) ∧
        paid C hr x ((t.append (storeWord none)).append (offer u))
          (stored (some u) (stored none (after j s)))) ∧
      paid C hr x (((v.append (nativeWord 0)).append mirrorStore).append (offer u))
        (stored (some u) (reflected (after 0 s))) ∧
      reading (reflected (after 1 s)) = ⟨2,0⟩ ∧
      ¬ InClass C gTwo x ⟨gTwo,((v.append (nativeWord 1)).append mirrorStore).append (offer u)⟩ := by
  obtain ⟨v,s,q,g,l,r,turn⟩ := sixteen p (false,false) (false,false)
  obtain ⟨a,b,c,d,e,f⟩ := reference s q.2.2.1.2.2 l r
  let u := code (after 0 s)
  have hu : decode u = ⟨-2,0⟩ := (correct _).trans c
  have yes : ∀ j : Fin 2, reading (after j s) = decode u := by
    intro j
    rw [hu]
    fin_cases j
    · exact c
    · exact d
  have left := mirrorPaid (turn 0)
  have right := mirrorPaid (turn 1)
  refine ⟨u,v,s,hu,q,g,a,b,?_,((offered left.1 u).2
    (left.2.trans (e.trans hu.symm))).1,right.2.trans f,?_⟩
  · intro j t
    have fixed := fixedPaid (turn j)
    exact ⟨turn j,fixed.1,(mirrorPaid (turn j)).1,((offered fixed.1 u).2
      (fixed.2.trans (yes j))).1⟩
  · intro no
    have eq := (offered right.1 u).1.mp no
    rw [right.2,f,hu] at eq
    exact (by decide : (⟨2,0⟩ : GaussianInt) ≠ ⟨-2,0⟩) eq

end Seeker.Product311
