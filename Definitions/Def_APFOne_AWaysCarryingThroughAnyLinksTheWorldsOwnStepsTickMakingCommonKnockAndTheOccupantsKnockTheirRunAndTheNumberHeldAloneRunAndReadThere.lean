/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_AWaysCarryingThroughAnyLinksTheWorldsOwnStepsTickMakingCommonKnockAndTheOccupantsKnockTheirRunAndTheNumberHeldAloneRunAndReadThere
title: A way's carrying through any links: the world's own steps (the tick along an axis through links, a making at a place
 on a side, the common knock, and the occupant's knock at a point), a run of them, and a way's carrying at a place:
 the number held alone there, run, and read there
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 10:06 Pacific: "Let's integrate sibs work on the hand next
 and then revisit the seeker's progress". A direction; not a ruling. Sib's MSG 240 (Derive1328/TheHand.lean,
 d622fce3…7e26) and MSG 241 (Derive1328/TheHandOnTheTree.lean, fa5b8ef3…a9aa7), built at this seat with her
 results. Her carryOne (241) is the reading the author confirmed to her at 10:01, relayed in her MSG 242: a way's
 carrying is a run of the world's own steps. Relayed words are not a ruling here until the author confirms them to
 this seat. Her steps run through any links, as here; the making is added: makeW is the one world's making at a
 place (the field there wholly on one side, nought elsewhere). At nought links the tick is the grid's tick (Sib's
 at_even_links_the_tick_through_links_is_the_grids_tick), so row 486's setting is the case of nought links.
status: SUPPLIED definitions. WorldStep and runW are names of the one world's own steps through links L (Sib's
 tickThrough, the making, row 478's common knock and its knock at a point). The links are a parameter, so nothing is
 chosen. carryOne is the reading named above.
statement: definitions only, and no claim.
 1. WorldStep: the tick along an axis, a making at a place on a side, the common knock, the occupant's knock at
    a point.
 2. makeW q s ψ: the field at q wholly on side s, nought elsewhere.
 3. knockAtW q ψ: the number at q turned by the unit, every other place as it was.
 4. runW L l ψ: the steps of l done in turn through links L, the first first.
 5. carryOne L l p v: a way's carrying at p through links L, the number v held alone at p, run, and read at p.
note: Beside the chain. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_MarksOnTheGrid
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFOne.AWaysCarrying

/-- 1. The world's own steps. -/
inductive WorldStep
  | tick (k : Fin 3)
  | make (q : V3) (s : Bool)
  | knock
  | knockAt (q : V3)

/-- 2. A making at `q` on side `s`: the field there wholly on that side, nought elsewhere. -/
def makeW (q : V3) (s : Bool) (ψ : V3 → Num4) : V3 → Num4 := onlyAt q (APFPaper6.MarkWorld.partOn s (ψ q))

/-- 3. The occupant's knock at `q`. -/
def knockAtW (q : V3) (ψ : V3 → Num4) : V3 → Num4 := fun p =>
  if p.x = q.x ∧ p.y = q.y ∧ p.z = q.z then iTurn (ψ p) else ψ p

/-- 4. A run of steps through links `L`, the first first. -/
def runW (L : Fin 3 → V3 → ZMod 4) : List WorldStep → (V3 → Num4) → V3 → Num4
  | [], ψ => ψ
  | .tick k :: l, ψ => runW L l (tickThrough k (L k) ψ)
  | .make q s :: l, ψ => runW L l (makeW q s ψ)
  | .knock :: l, ψ => runW L l (fun p => iTurn (ψ p))
  | .knockAt q :: l, ψ => runW L l (knockAtW q ψ)

/-- 5. A way's carrying at `p` through links `L`: the number held alone at `p`, run, and read at `p`. -/
def carryOne (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (p : V3) (v : Num4) : Num4 := runW L l (onlyAt p v) p

end APFOne.AWaysCarrying
