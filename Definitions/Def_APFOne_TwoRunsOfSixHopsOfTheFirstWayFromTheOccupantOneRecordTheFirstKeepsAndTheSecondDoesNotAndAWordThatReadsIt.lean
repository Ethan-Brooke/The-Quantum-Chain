/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 740; research, record 196)
name: APFOne_TwoRunsOfSixHopsOfTheFirstWayFromTheOccupantOneRecordTheFirstKeepsAndTheSecondDoesNotAndAWordThatReadsIt
title: Two runs of six hops of the first way from the occupant; one record the first keeps and the second does not; and
 a word that reads it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 14:30 Pacific: "proceed", to derive record 156's exit (ii) (steps 1 and 2
 of this seat's plan of 14:27: the family map on the occupant's sector, and condition 2, D-OM per heading). The two
 runs were found by this seat's search of every run of up to eight hops from the tied joint: from six hops on, some
 runs leave one field and keep different records.
status: SUPPLIED definitions; no claim.
statement: origin (the place 0, 0, 0); runA (six hops of the first way, sides with, against, with, with, with, with);
 runB (six hops of the first way, sides with, with, with, with, against, with); recA (the first way's record at
 0, 1, minus 1 on the third axis, on the side against); readsRecA (from the first context: two ticks of the first
 way, then the reading of recA).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_ATicksWayAndItsMakingAsAHopOfTheTiedGridARunOfHopsOfBothWaysAsAWordEachMakingWhereItsWayIsAndThatEveryMakingAlongItHasItsSideOpen

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6

namespace APFOne.RunSector

/-- 1. The place 0, 0, 0. -/
def origin : V3 := ⟨0, 0, 0⟩

/-- 2. Six hops of the first way: sides with, against, with, with, with, with. -/
def runA : List (Bool × Bool) :=
  [(true, true), (true, false), (true, true), (true, true), (true, true), (true, true)]

/-- 3. Six hops of the first way: sides with, with, with, with, against, with. -/
def runB : List (Bool × Bool) :=
  [(true, true), (true, true), (true, true), (true, true), (true, false), (true, true)]

/-- 4. The first way's record at 0, 1, minus 1, on the third axis, on the side against. -/
def recA : TiedGrid.Rc := TiedGrid.wayRec true (2, 0) ⟨0, 1, -1⟩ false

/-- 5. From the first context: two ticks of the first way, then the reading of `recA`. -/
def readsRecA : Word TiedGrid.Fr (0, 0) (2, 0) :=
  Word.cons (TiedGrid.Fr.tick1 (0, 0)) (Word.cons (TiedGrid.Fr.tick1 (1, 0))
    (Word.cons (TiedGrid.Fr.rd (2, 0) true ⟨0, 1, -1⟩ false) (Word.nil (2, 0))))

end APFOne.RunSector
