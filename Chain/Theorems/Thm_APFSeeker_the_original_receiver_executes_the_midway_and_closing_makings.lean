/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_original_receiver_executes_the_midway_and_closing_makings
title: The actual original receiver executes the midway making and the aligned closing making and read
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on composition, native flat-grid dynamics, the Seeker 124 reached first-side projection and the two-place joint word.
status: Supplied original B06 world on the identified localized input.
statement: The native word runs from the actual first-side projection, using both field guards. The midway making, the five subsequent second ticks, the closing making and the ensuing read form one execution. The acquired closing field has weight 64.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_midway_word_keeps_both_entries_and_the_served_task
import Theorems.Thm_APFSeeker_the_original_partial_grid_word_reaches_the_midway_and_closing_sites

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open Seeker.Dispatch (Room)
open Seeker.TickOrbit101 (tick)
open Seeker.Radius102 (test)
open TwoWaysGrid (onlyAtJ)

namespace Seeker.Mid125

theorem outRun (p q : V3) (v : Room) (field : v.1.2 = onlyAtJ p q Field125.projected) :
    Executes step (out q) v (atMid q v) := by
  have gate : TwoWaysGrid.openSecondAt (Field125.mid q) true (Field125.first v.1.2) := by
    rw [field]
    exact Field125.midOpen p q
  exact ⟨_,⟨trivial,rfl⟩,_,⟨gate,rfl⟩,rfl⟩

theorem backRun (q : V3) (v : Room) : Executes step back (atMid q v) (atHome q v) := by
  exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem closeRun (p q : V3) (v : Room) (field : v.1.2 = onlyAtJ p q Field125.projected) :
    Executes step (test .first q) (atHome q v) (result q v) ∧
    Executes step (Record119.read q) (result q v) (result q v) := by
  have gate : TwoWaysGrid.openSecondAt q true (Field125.beforeClose q v.1.2) := by
    rw [field]
    exact Field125.lastOpen p q
  have made := (Record119.writeIff q (atHome q v) (result q v)).mpr ⟨gate,rfl⟩
  exact ⟨made,(Record119.afterWrite q made).2⟩

theorem run (p q : V3) (v : Room) (field : v.1.2 = onlyAtJ p q Field125.projected) :
    Executes step (word q) v (result q v) := by
  obtain ⟨made,read⟩ := closeRun p q v field
  have ended : Executes step (finish q) (atHome q v) (result q v) :=
    (executes_append step _ _ _ _).mpr ⟨_,made,read⟩
  exact (executes_append step _ _ _ _).mpr ⟨_,outRun p q v field,
    (executes_append step _ _ _ _).mpr ⟨_,backRun q v,ended⟩⟩

theorem weight (p q : V3) (v : Room) (field : v.1.2 = onlyAtJ p q Field125.projected) :
    TwoWays.jweight ((result q v).1.2 p q) = 64 := by
  change TwoWays.jweight ((TwoWaysGrid.madeSecondF q true (Field125.beforeClose q v.1.2)) p q) = 64
  rw [field]
  exact Field125.weight p q

end Seeker.Mid125
