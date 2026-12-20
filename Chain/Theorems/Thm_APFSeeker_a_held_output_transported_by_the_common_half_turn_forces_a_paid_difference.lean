/-
APF Foundation Ledger — private research, Seeker 309
name: APFSeeker_a_held_output_transported_by_the_common_half_turn_forces_a_paid_difference
title: A single held output following the common turn forces a fixed witness against paid equality
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097, 308 and the E4 half turn.
statement: A single held output following the common turn forces a fixed witness against paid equality. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_native_wire_exchanges_the_two_halves_of_either_actual_modulator_and_is_its_own_inverse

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

open APFMark.Inside APFPaper5.K1.SideAndRing

theorem heldPair (s : Bool) (q : Fin 8 → Bool) (h : eightStep s q = q) :
    q 3 ≠ q 2 ∧ q 7 ≠ q 6 := by
  exact (by decide +kernel : ∀ i : Bool, ∀ f : Fin 8 → Bool, eightStep i f = f →
    f 3 ≠ f 2 ∧ f 7 ≠ f 6) s q h

theorem firstPair (n : Memory) (h : held (readsCell (firstOf n))) :
    value (n.2 4) ≠ value (n.2 3) :=
  (heldPair (readsCell (firstOf n)).1 (readsCell (firstOf n)).2 h).1

theorem secondPair (n : Memory) (h : held (readsCell (secondOf n))) :
    value (n.2 13) ≠ value (n.2 12) :=
  (heldPair (readsCell (secondOf n)).1 (readsCell (secondOf n)).2 h).1

/-- Just the two target bits of the transported reading suffice.
No wire grammar or source equivalence is assumed in this implication. -/
theorem heldObstruction (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {s t : Room} {w u : LocalWord} {m n : Memory}
    (left : Executes step w s (flatFinish m)) (right : Executes step u t (flatFinish n))
    (cost : charge w = keys) (other : charge u = keys)
    (task : satisfies C hr (flatFinish m)) (met : satisfies C hr (flatFinish n))
    (moveOne : value (n.2 4) = value (m.2 3))
    (moveTwo : value (n.2 13) = value (m.2 12))
    (live : held (readsCell (firstOf m)) ∨ held (readsCell (secondOf m))) :
    paidFuture C s w ≠ paidFuture C t u := by
  intro eq
  have all := (allFutures C hc hr left right cost other task met).mp eq
  rcases live with f|g
  · exact firstPair m f ((all 4).trans moveOne)
  · exact secondPair m g ((all 13).trans moveTwo)

theorem canonicalBlank (x y : D) (hx : group97 x = false) :
    ¬ held (readsCell (firstOf (packed97 x y))) ∧
    ¬ held (readsCell (secondOf (packed97 x y))) := by
  have eq : packed97 x y = raw97 (false,false,false) := by
    simp [packed97,bits97,hx]
  rw [eq]
  exact ⟨fun h => firstPair _ h rfl,fun h => secondPair _ h rfl⟩

end Seeker.Persistence309
