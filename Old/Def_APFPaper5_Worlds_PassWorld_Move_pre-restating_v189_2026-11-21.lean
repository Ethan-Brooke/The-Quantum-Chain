/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_Worlds_PassWorld_Move
title: The pass of the pass world as a move on places
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: supplied data (Def_APFPaper5_Worlds_PassWorld). The author's ruling of 2026-11-14 16:52 HST
 (RULING_loses_nothing_across_contexts_2026-11-14). FOUNDATION_INPUTS is not consumed.
standing: supplied data only.
statement: a place is a context with a raw state. passMove ret u v says the one-fragment pass word is a
 continuation at u and takes it to v: the other context, with the mark moved across.
-/
import Definitions.Def_APFPaper5_Worlds_PassWorld

set_option autoImplicit false
namespace APFPaper5.Worlds.PassWorld

/-- The pass as a move on places. -/
def passMove (ret : Bool) : Ctx × G → Ctx × G → Prop :=
  fun u v => K ret u.1 u.2 (wPass u.1) ∧ v = (other u.1, flip u.2)

end APFPaper5.Worlds.PassWorld
