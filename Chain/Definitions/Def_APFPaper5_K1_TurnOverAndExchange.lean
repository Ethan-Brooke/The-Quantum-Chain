/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-25; not gated, not reviewed)
name: APFPaper5_K1_TurnOverAndExchange
title: Two steps on the records of a region: one distinction turned over, and two distinctions exchanged
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper5_K1_PairParity (holdStep: rearrange the distinctions, then read those marked the other
 way) and Def_APFPaper5_K1_Moves (quarterOn, which is defined there as the exchange of two distinctions
 followed by turning the first over). The two parts of that definition are named here so that each can be
 spoken of alone. FOUNDATION_INPUTS is not consumed. The files imported are headed at earlier revisions of
 the inputs and consume none.
standing: two definitions. Each is a map on records, not a claim. Neither says that any process makes the
 step.
statement: two definitions and no claim.
contents: turnOver d: the distinction d is read the other way and every other distinction is as it was.
 exchange d1 d2: d1 comes to read what d2 read and d2 what d1 read; nothing is turned over.
-/
import Definitions.Def_APFPaper5_K1_Moves

set_option autoImplicit false
namespace APFPaper5.K1

/-- One distinction read the other way; every other distinction as it was. -/
def turnOver {D : Type*} [DecidableEq D] (d : D) : (D → Bool) → D → Bool :=
  holdStep (Function.update (fun _ => false) d true) (Equiv.refl D)

/-- Two distinctions exchanged; none read the other way. -/
def exchange {D : Type*} [DecidableEq D] (d1 d2 : D) : (D → Bool) → D → Bool :=
  holdStep (fun _ => false) (Equiv.swap d1 d2)

end APFPaper5.K1
