/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 743; research, record 196)
name: APFOne_TheTicksOfTheTiedGridAsAWordTheFieldTheyLeaveAStateThatKeepsAWaysRecordAndTheOccupantsLaunchBookAndTickSectors
title: The ticks of the tied grid as a word, the field they leave, a state that keeps a way's record, and the
 occupant's launch-book and tick sectors
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 15:04 Pacific: "Yes hold for now - let's return to the work" (record
 156's exit (ii), derived, not ruled: the author's 14:27 "need to derive ii"). Auditor 173 (14:48), recommended step
 1: check whether runs A and B both satisfy the ends' no-member-record guard; if not both, prove the exclusion and
 generalize it. The guard is the installed sentence's own condition (row 562: "families that keep no record of their
 members", not defined there). Built on the tied grid (APFPaper6.TiedGrid) and the hop words (row 1595).
status: SUPPLIED definitions; no claim.
statement: ticksWord (ticks of either way as a word of the tied grid); tickOne (one way's tick on a joint field);
 fieldAfter (the joint field the ticks leave); KeepsAWaysRecord (a state in which some way's record is drawn);
 OnLaunchBook (a state reached from the occupant by a word, at a given context, whose records are the occupant's
 own); OnTickSector (a state reached from the occupant by ticks alone, at a given context); OnTickSectorTwo (the
 same in the one world at gTwo, the grid's ticks carried beside the marks).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheOccupantWhereTheCoupledStepLives
import Definitions.Def_APFOne_ATicksWayAndItsMakingAsAHopOfTheTiedGridARunOfHopsOfBothWaysAsAWordEachMakingWhereItsWayIsAndThatEveryMakingAlongItHasItsSideOpen

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6 APFOne.TiedHops

namespace APFOne.TickSector

/-- 1. Ticks of either way as a word of the tied grid from context `c`, given which way ticks each time. -/
def ticksWord : (c : TiedGrid.Ctx) → List Bool → WordFrom TiedGrid.Fr c
  | c, [] => ⟨c, Word.nil c⟩
  | c, w :: ws => ⟨(ticksWord (nextCtx w c) ws).1, Word.cons (tickOf w c) (ticksWord (nextCtx w c) ws).2⟩

/-- 2. One way's tick on a joint field, from context `c`. -/
def tickOne : Bool → TiedGrid.Ctx → TwoWaysGrid.JField → TwoWaysGrid.JField
  | true, c, F => TwoWaysGrid.tickFirst (c.1 + 1) F
  | false, c, F => TwoWaysGrid.tickSecond (c.2 + 1) F

/-- 3. The joint field the ticks leave. -/
def fieldAfter : TiedGrid.Ctx → List Bool → TwoWaysGrid.JField → TwoWaysGrid.JField
  | _, [], F => F
  | c, w :: ws, F => fieldAfter (nextCtx w c) ws (tickOne w c F)

/-- 4. A state in which some way's record is drawn. -/
def KeepsAWaysRecord (y : TiedGrid.St) : Prop :=
  ∃ (w : Bool) (c : TiedGrid.Ctx) (p : V3) (s : Bool), y.1 (TiedGrid.wayRec w c p s) = true

/-- 5. The occupant's launch-book sector at context `g`: states reached from the occupant by a word ending at `g`,
whose records are the occupant's own. -/
def OnLaunchBook (p0 : V3) (g : TiedGrid.Ctx) (y : TiedGrid.St) : Prop :=
  (∃ W : WordFrom TiedGrid.Fr (0, 0), W.1 = g ∧ Executes TiedGrid.step W.2 (TiedGrid.occ p0) y) ∧
    y.1 = (TiedGrid.occ p0).1

/-- 6. The occupant's tick sector at context `g`: states reached from the occupant by ticks alone, ending at `g`. -/
def OnTickSector (p0 : V3) (g : TiedGrid.Ctx) (y : TiedGrid.St) : Prop :=
  ∃ ws : List Bool, (ticksWord (0, 0) ws).1 = g ∧ Executes TiedGrid.step (ticksWord (0, 0) ws).2 (TiedGrid.occ p0) y

/-- 7. The occupant's tick sector in the one world at `gTwo`, at grid context `gc`: states reached from the occupant
by the grid's ticks alone, carried beside the marks. -/
def OnTickSectorTwo (p0 : V3) (gc : TiedGrid.Ctx) (Z : APFOne.St (gc, APFOne.gTwo.2)) : Prop :=
  ∃ ws : List Bool, (ticksWord (0, 0) ws).1 = gc ∧
    Executes APFOne.step (APFOne.liftGrid APFOne.gTwo.2 (ticksWord (0, 0) ws).2) (APFOne.occTwo p0) Z

end APFOne.TickSector
