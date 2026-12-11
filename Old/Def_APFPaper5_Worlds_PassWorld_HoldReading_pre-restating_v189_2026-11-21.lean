/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_Worlds_PassWorld_HoldReading
title: In the pass world: where the pass runs, the region in which it moves the mark, and the readings of that region and of the joint region
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: supplied data (Def_APFPaper5_Worlds_PassWorld). The author, 2026-11-14 17:21 HST ("It sounds like we
 should be able to derive that!"). The second hold reading (RULING_hold_readings_2026-11-14).
 FOUNDATION_INPUTS is not consumed.
standing: supplied data only.
statement: passRuns ret x says the pass word of some context is admitted at the state x. PoolHeld is the set
 of states where the pool is held, flipP the pass on them, and markAtA the one distinction it moves there.
 readsJoint reads the two distinctions of the two contexts taken as one region: true is "the mark is at A",
 false is "the pool is held".
-/
import Definitions.Def_APFPaper5_Worlds_PassWorld

set_option autoImplicit false
open APFPaper1.Continuation

namespace APFPaper5.Worlds.PassWorld

/-- The pass runs at a state when the pass word of some context is admitted there. -/
def passRuns (ret : Bool) (x : G) : Prop := ∃ g : Ctx, K ret g x (wPass g)

/-- The states where the pool is held. -/
abbrev PoolHeld : Type := {x : G // x.2 = true}

/-- The pass on those states: the mark goes to the other context. -/
def flipP : PoolHeld → PoolHeld := fun x => ⟨flip x.1, x.2⟩

/-- The one distinction the pass moves there: "the mark is at A". -/
def markAtA : Unit → PoolHeld → Bool := fun _ x => x.1.1

/-- The two contexts taken as one region: true reads "the mark is at A", false reads "the pool is held". -/
def readsJoint : Bool → G → Bool := fun d x => cond d x.1 x.2

end APFPaper5.Worlds.PassWorld
