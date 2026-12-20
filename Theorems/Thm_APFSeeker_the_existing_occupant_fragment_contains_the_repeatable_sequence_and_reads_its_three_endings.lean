/-
APF Foundation Ledger — private research, Seeker 315
name: APFSeeker_the_existing_occupant_fragment_contains_the_repeatable_sequence_and_reads_its_three_endings
title: One fixed measurement in the occupant fragment reads all three repeatable endings on every paid prefix
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and Seeker 314 and master 76103a2.
statement: One fixed measurement in the occupant fragment reads all three repeatable endings on every paid prefix. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_same_three_fixed_words_have_the_predicted_support_on_every_paid_receiver

set_option autoImplicit false

namespace Seeker.Serial315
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

open Seeker.Reuse116 (remaining)
open APFSib.OriginalResidual (residual one_residual_stays_one_after_any_further_word)
open APFSib.TheFarEndOnTallies APFSib.K2OnTallies APFOccupant.RingWordsSpread Matrix
open APFSib.K2Readout (state)
open APFOccupant.RingWords (toCN)
open scoped ComplexOrder

open Seeker.Prediction312 APFSib.TheFarEndAtTheEnds
open APFMark.Inside (signZ drawCell)

open Seeker.Odds313

open Seeker.Refine314

variable {C : NNReal} {hr : Respects C} {x s y z : Room} {w v : Offer}

theorem fragment (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    let t := after 0 s
    let F := occupantFragment 2
    ∃ (m : OccMs 2) (h : m.1 = 3),
      let E := fun i : Fin 3 => m.2.1 (Fin.cast h.symm i)
      (∀ i, (E i).1 = threeWay t (1/2) i) ∧ E 1 = E 2 ∧
      F.weight (received s) (E 0) = 1/2 ∧
      F.weight (received s) (E 1) = 1/4 ∧
      F.weight (received s) (E 2) = 1/4 ∧
      ∀ (y z : Room) (v : Offer), paid C hr y v z →
        (∀ i, remaining C y v ⟨gTwo,refined s i⟩ ↔ 0 < F.weight (received z) (E i)) ∧
        F.weight (received z) (E 1) = F.weight (received z) (E 2) ∧
        F.weight (received z) (E 1) + F.weight (received z) (E 2) = chance z (screen t) := by
  intro t F
  obtain ⟨⟨m,h,e⟩,_⟩ := allInputs hc p l r p
  refine ⟨m,h,?_⟩
  intro E
  have eq : E 1 = E 2 := by
    apply Subtype.ext
    refine (e 1).trans (Eq.trans ?_ (e 2).symm)
    change (1/2 : ℝ) • screen t = (1-1/2 : ℝ) • screen t
    norm_num
  have a (y : Room) (i : Fin 3) : F.weight (received y) (E i) =
      chance y (threeWay t (1/2) i) :=
    (identifies y (E i)).trans (congrArg (chance y) (e i))
  obtain ⟨_,d,b,c,_⟩ := balanced s t (signature hc p l r).1 (1/2)
  refine ⟨e,eq,(a s 0).trans d,(a s 1).trans b,(a s 2).trans c,?_⟩
  intro y z v q
  refine ⟨?_,congrArg (F.weight (received z)) eq,?_⟩
  · intro i
    rw [a]
    exact (allInputs hc p l r q).2 i
  · rw [a,a,(weights z t (1/2)).2.1,(weights z t (1/2)).2.2]
    ring

end Seeker.Serial315
