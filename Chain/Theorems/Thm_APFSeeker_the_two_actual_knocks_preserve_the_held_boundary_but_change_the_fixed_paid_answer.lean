/-
APF Foundation Ledger — private research, Seeker 309
name: APFSeeker_the_two_actual_knocks_preserve_the_held_boundary_but_change_the_fixed_paid_answer
title: Two ordinary knocks on each ring change the fixed paid answer on the same offered route
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097, 308 and the E4 half turn.
statement: Two ordinary knocks on each ring change the fixed paid answer on the same offered route. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_profile_distinction_survives_the_common_turn_and_a_moved_probe_reads_the_same_answer
import Theorems.Thm_APFSeeker_the_four_ordinary_knocks_and_one_fixed_wire_feed_the_original_service_and_whole_bill
import Theorems.Thm_APFSeeker_the_ordinary_knocks_reach_the_same_mark_values_as_the_permutation_on_the_fixed_offer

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

open APFMark.Inside (firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

theorem paidMatch (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) (x y : D) (t : Bool) (hx : group97 x = false)
    (hy : group97 y = true) :
    let s := start site e m
    paidFuture C s (ordinary x y t) = paidFuture C s (trial x y t t) := by
  obtain ⟨_,_,_,_,_,p,_,h,k,_⟩ := ordinaryService C hc hr e m x y t
  obtain ⟨_,_,_,_,_,q,_,j,l,_⟩ := exactService C hc hr e m x y t t
  exact (allFutures C hc hr p q k l h j).mpr (destValues x y t hx hy)

theorem ordinaryHeld (x y : D) (t : Bool) (hx : group97 x = false)
    (hy : group97 y = true) :
    let n := (flatFinish (destination x y t)).2
    held (readsCell (firstOf n)) ∧ held (readsCell (secondOf n)) := by
  intro n
  let n' := (flatFinish (result x y t t)).2
  have same (i : Fin 18) : value (n.2 i) = value (n'.2 i) :=
    (congrArg value (Service097.off97 (destination x y t) i)).trans
      ((destValues x y t hx hy i).trans (congrArg value (Service097.off97 (result x y t t) i)).symm)
  have lift (u v : Memory) (k : ∀ i : Fin 18, value (u.2 i) = value (v.2 i)) :
      readsCell (firstOf u) = readsCell (firstOf v) ∧
      readsCell (secondOf u) = readsCell (secondOf v) := by
    constructor
    · exact Prod.ext (k 0) (funext fun i => k ⟨i.val+1,by omega⟩)
    · exact Prod.ext (k 9) (funext fun i => k ⟨i.val+1+9,by omega⟩)
  rw [(lift n n' same).1,(lift n n' same).2]
  exact stillHeld (turn t x) (turn t y)

theorem fixedAnswer (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) (x y : D) (hx : group97 x = false) (hy : group97 y = true) :
    let s := start site e m
    (paidFuture C s (ordinary x y true) gTwo (cellTest90 4) ↔
      ¬ paidFuture C s (ordinary x y false) gTwo (cellTest90 4)) ∧
    (∀ i : Fin 18, paidFuture C s (ordinary x y true) gTwo (cellTest90 i) ↔
      paidFuture C s (ordinary x y false) gTwo (cellTest90 (perm true true i))) := by
  dsimp only
  rw [paidMatch C hc hr e m x y true hx hy,paidMatch C hc hr e m x y false hx hy]
  exact ⟨fixedProbe C hc hr e m x y,transport C hc hr e m x y⟩

end Seeker.Persistence309
