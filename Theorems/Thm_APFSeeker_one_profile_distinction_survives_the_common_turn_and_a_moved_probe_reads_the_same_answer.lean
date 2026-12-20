/-
APF Foundation Ledger — private research, Seeker 309
name: APFSeeker_one_profile_distinction_survives_the_common_turn_and_a_moved_probe_reads_the_same_answer
title: A fixed probe separates the turns while its exchanged partner restores the answer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097, 308 and the E4 half turn.
statement: A fixed probe separates the turns while its exchanged partner restores the answer. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_whole_paid_profile_and_the_two_held_states_at_the_finish_are_both_reached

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

theorem transport (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) (x y : D) (j : Fin 18) :
    let s := start site e m
    paidFuture C s (trial x y true true) gTwo (cellTest90 j) ↔
    paidFuture C s (trial x y false false) gTwo (cellTest90 (perm true true j)) := by
  intro s
  have eq : result x y true true = runWire _ (half true true) (result x y false false) :=
    (bothEnds x y).symm
  have atCell : (result x y true true).2 j = (result x y false false).2 (perm true true j) :=
    congrArg (fun n : Memory => n.2 j) (eq.trans (permutation _ _ _))
  exact (probe C hc hr e m x y true true j).2.2.1.trans
    ((iff_of_eq (congrArg (fun f => value f = true) atCell)).trans
      (probe C hc hr e m x y false false _).2.2.1.symm)

theorem fixedProbe (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) (x y : D) :
    let s := start site e m
    paidFuture C s (trial x y true true) gTwo (cellTest90 4) ↔
    ¬ paidFuture C s (trial x y false false) gTwo (cellTest90 4) := by
  intro s
  have diff := firstPair (output x y) (heldOutputs x y).2.2.1
  apply (transport C hc hr e m x y 4).trans
  apply (probe C hc hr e m x y false false 3).2.2.1.trans
  apply Iff.trans _ (not_congr (probe C hc hr e m x y false false 4).2.2.1.symm)
  exact (by decide +kernel : ∀ i j : Bool, i ≠ j → (j = true ↔ ¬ i = true)) _ _ diff

theorem sameClassDifferentFuture (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) (x y : D) (g : group97 x = false) :
    let s := start site e m
    (∀ p, entry97 (rev x) (rev y) p = -entry97 x y p) ∧
    joint97 x y = joint97 (rev x) (rev y) ∧
    paidFuture C s (trial x y false false) ≠ paidFuture C s (trial x y true true) := by
  intro s
  refine ⟨negatives x y g,(phaseClass97 ..).mpr ⟨(selectors true x).symm,Or.inl g⟩,?_⟩
  intro h
  have no := fixedProbe C hc hr e m x y
  dsimp only at no
  rw [← h] at no
  exact iff_not_self no

theorem differentWithEqualCounts (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) :
    let s := start site e m
    sum97 b a = sum97 d a ∧
    paidFuture C s (trial b a false false) ≠ paidFuture C s (trial b a true false) ∧
    paidFuture C s (trial b a true false) = paidFuture C s (trial b a true true) ∧
    paidFuture C s (trial b a false false) = paidFuture C s (trial b a false true) := by
  intro s
  have same : paidFuture C s (trial b a true false) = paidFuture C s (trial b a true true) :=
    (exactProfile C hc hr e m ..).mpr rfl
  exact ⟨sameMultiplicity.2.1,fun h =>
    (sameClassDifferentFuture C hc hr e m b a rfl).2.2 (h.trans same),same,
    (exactProfile C hc hr e m ..).mpr rfl⟩

end Seeker.Persistence309
