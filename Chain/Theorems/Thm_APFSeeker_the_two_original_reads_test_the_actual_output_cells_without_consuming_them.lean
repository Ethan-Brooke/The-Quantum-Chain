/-
APF Foundation Ledger — private research, Seeker 317
name: APFSeeker_the_two_original_reads_test_the_actual_output_cells_without_consuming_them
title: Positive reads are actual partial words that retain both flags and the signed data
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 231 and 231A, 232, 233, 261, 307, Sib 626 and master 36ec144.
statement: Positive reads are actual partial words that retain both flags and the signed data. The original world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheTwoPortIndicatorsAndOneCommonReceiverRead

set_option autoImplicit false

namespace Seeker.Meet317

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
open APFMark.Inside (signZ drawCell knockFirstWire knockSecondWire)
open Seeker.Test231

theorem ownRead (d : Bool) (s : Room) (i : Fin 2) :
    value ((seen d s).2.1 i) = lit s d := by cases d <;> rfl

theorem readRuns (d : Bool) (s t : Room) :
    Executes step (read d) s t ↔ lit s d = true ∧ t = seen d s := by
  constructor
  · rintro ⟨y,hy,z,hz,h⟩
    have e := hy.2
    subst y
    change z = t at h
    subst t
    exact ⟨(ownRead d s 0).symm.trans hz.1,hz.2⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨seen d s,⟨trivial,rfl⟩,seen d s,⟨(ownRead d s 0).trans ok,rfl⟩,rfl⟩

theorem readCost (d : Bool) : charge (read d) ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0)
    (.wire twoModulators (examine d))) ∪
    ((∅ : Finset (Fin 2)).map (inrE gTwo) ∪ ∅) ⊆ keys
  rw [Finset.union_empty]
  apply Finset.union_subset (Dispatch.wireCost (examine d))
  intro v hv
  obtain ⟨i,hi,_⟩ := Finset.mem_map.mp hv
  exact (Finset.notMem_empty i hi).elim

theorem readPreserves (s : Room) (d k : Bool) :
    (seen d s).2.2 = s.2.2 ∧ lit (seen d s) k = lit s k ∧
    port (seen d s) k = port s k := by
  refine ⟨?_,?_,?_⟩
  · funext i
    fin_cases i <;> rfl
  · cases k <;> rfl
  · ext i j
    cases k <;> fin_cases i <;> fin_cases j <;> rfl

end Seeker.Meet317
