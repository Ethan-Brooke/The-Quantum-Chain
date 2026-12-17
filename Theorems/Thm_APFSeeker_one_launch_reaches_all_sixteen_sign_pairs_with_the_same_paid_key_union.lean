/-
APF Foundation Ledger — private research, Seeker 233
name: APFSeeker_one_launch_reaches_all_sixteen_sign_pairs_with_the_same_paid_key_union
title: Both actual addresses turn independently after the service and all sixteen sign pairs cost the same three keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 569, K4 row 2272 and Seeker 232.
statement: Both actual addresses turn independently after the service and all sixteen sign pairs cost the same three keys.
note: Supplied receiver and separate algebra. No adoption of a physical copy identification or new premise.
-/
import Definitions.Def_APFSeeker_AHeldSignReadingAndTheTestOfMovingOneTurn
import Theorems.Thm_APFSeeker_all_four_joint_answers_are_reached_and_the_old_separator_stops_separating

set_option autoImplicit false

namespace Seeker.Keep233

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

theorem signTurn (s : Room) (h : ∀ j, held (context89 s.2 j)) (k : Fin 2) :
    signAt (after k s) k = spin (signAt s k) := by
  obtain ⟨_,a,b⟩ :=
    TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ (h k)
  simp [signAt,after,contextAction,knockAtCtx,a,b,spin]

theorem signOther (s : Room) (k j : Fin 2) (ne : j ≠ k) :
    signAt (after k s) j = signAt s j := by
  simp [signAt,after,contextAction,knockAtCtx,ne]

theorem setOne {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (k j : Fin 2) (ne : j ≠ k) (u : Signs) :
    ∃ (v : Word Fr gTwo gTwo) (t : Room), paid C hr x v t ∧
      t.1 = s.1 ∧ signAt t k = u ∧ signAt t j = signAt s j := by
  have q := turnPaid p k
  have r := turnPaid q k
  have a := signTurn s p.2.2.1.2.2 k
  have b := signTurn (after k s) q.2.2.1.2.2 k
  have c := signTurn (after k (after k s)) r.2.2.1.2.2 k
  rw [a] at b
  rw [b] at c
  have l := signOther s k j ne
  have m := (signOther (after k s) k j ne).trans l
  have n := (signOther (after k (after k s)) k j ne).trans m
  rcases four (signAt s k) u with h|h|h|h
  · exact ⟨_,_,p,rfl,h.symm,rfl⟩
  · exact ⟨_,_,q,rfl,a.trans h.symm,l⟩
  · exact ⟨_,_,r,rfl,b.trans h.symm,m⟩
  · refine ⟨_,_,turnPaid r k,rfl,?_,n⟩
    rw [c,h]
    simp [spin]

theorem sixteen {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (a b : Signs) :
    ∃ (v : Word Fr gTwo gTwo) (t : Room), paid C hr x v t ∧
      t.1 = s.1 ∧ signAt t 0 = a ∧ signAt t 1 = b ∧
      ∀ k, paid C hr x (v.append (nativeWord k)) (after k t) := by
  obtain ⟨_,_,q,g,l,_⟩ := setOne p 0 1 (by decide) a
  obtain ⟨_,_,r,h,m,n⟩ := setOne q 1 0 (by decide) b
  exact ⟨_,_,r,h.trans g,n.trans l,m,turnPaid r⟩

theorem multiply (s : Room) : reading s = times (signAt s 0) (signAt s 1) := by
  rw [reading,joint,parts,parts]
  rfl

end Seeker.Keep233
