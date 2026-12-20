/-
APF Foundation Ledger — private research, Seeker 309
name: APFSeeker_the_output_rings_are_a_faithful_held_encoding_of_the_symmetric_sign_and_follow_the_input_half_turn
title: The held encoding loses the members and follows the common half-turn on the sixteen settings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097, 308 and the E4 half turn.
statement: The held encoding loses the members and follows the common half-turn on the sixteen settings. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheTwoE4HalvesAndTheirTwoHeldOutputRings

set_option autoImplicit false

namespace Seeker.Persistence309
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Service097 (LocalWord)
open Seeker.Held094 (setWord94 setMemory94)
open Seeker.Families090 (cellTest90)
open Seeker.RingTest (state)
open Seeker.Five097
open Seeker.Groups097 (entry97 members97 phaseClass97 exactClass97 total97 companions97)
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Note156 (numbers)
open Seeker.Persistence308
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Held094 (bits94 memory94)

open APFPaper5.K1.SideAndRing APFMark.Inside

theorem pairCode (x y u v : D) :
    pair x y = pair u v ↔ relationCode x y = relationCode u v := by
  exact (by decide +kernel : ∀ i j k l : D, pair i j = pair k l ↔
    relationCode i j = relationCode k l) x y u v

theorem follows (x y : D) :
    pair (rev x) (rev y) = (rev (pair x y).1,rev (pair x y).2) := by
  exact (by decide +kernel : ∀ i j : D,
    pair (rev i) (rev j) = (rev (pair i j).1,rev (pair i j).2)) x y

theorem heldOutputs (x y : D) :
    readsCell (firstOf (output x y)) = state (pair x y).1 ∧
    readsCell (secondOf (output x y)) = state (pair x y).2 ∧
    held (readsCell (firstOf (output x y))) ∧ held (readsCell (secondOf (output x y))) := by
  have t := Held094.decode94 (state (pair x y).1) (state (pair x y).2)
  refine ⟨t.1,t.2,?_,?_⟩
  · exact t.1.symm ▸ (RingTest.stateFacts _).1
  · exact t.2.symm ▸ (RingTest.stateFacts _).1

theorem lost :
    companions (fun x y => (flatWrite (output x y),flatFinish (output x y))) := by
  intro x y
  obtain ⟨u,v,k,diff⟩ := signLoss x y
  have h := (pairCode ..).mpr k
  have eq : output x y = output u v := by unfold output; rw [h]
  exact ⟨u,v,Prod.ext (congrArg flatWrite eq) (congrArg flatFinish eq),diff⟩

theorem outputReads (x y : D) :
    (value ((output x y).2 4),value ((output x y).2 8)) = (pair x y).1 ∧
    (value ((output x y).2 13),value ((output x y).2 17)) = (pair x y).2 := by
  obtain ⟨l,r,_⟩ := heldOutputs x y
  exact ⟨(congrArg RingTest.readD l).trans (RingTest.stateFacts _).2.1,
    (congrArg RingTest.readD r).trans (RingTest.stateFacts _).2.1⟩

theorem cancelled (x y : D) (g : group97 x = false) :
    value ((output x y).2 4) = extra x y ∧
      (moment (numbers (family97 x y))).re =
        (if value ((output x y).2 4) then -4 else 4) := by
  have q : ∀ i j : D, group97 i = false → (pair i j).1.1 = extra i j := by decide +kernel
  have eq : value ((output x y).2 4) = extra x y :=
    (congrArg Prod.fst (outputReads x y).1).trans (q x y g)
  exact ⟨eq,by rw [eq,signLaw x y g]⟩

end Seeker.Persistence309
