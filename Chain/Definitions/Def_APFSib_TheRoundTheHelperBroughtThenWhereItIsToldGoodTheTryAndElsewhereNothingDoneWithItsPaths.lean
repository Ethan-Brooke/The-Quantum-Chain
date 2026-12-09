/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_TheRoundTheHelperBroughtThenWhereItIsToldGoodTheTryAndElsewhereNothingDoneWithItsPaths
title: The round: a bringing, then where it is told good a try, and elsewhere nothing done; with its paths
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 08:30 Pacific: "Proceed", to this seat's line "Next I join the helper brought and the
 try into one round, with its paths' kinds and shares."; 08:44: "Return to the previous work and continue". Rows 203
 (hbind, hret), 221 (TryTag) and 223 (after).
status: DEFINITIONS.
statement: in words.
 1. (roundP) A program told good or not, then: where it is told good, a second program told a try's tag; elsewhere
    the end is told that nothing was done.
 2. (roundM) Its paths: each path of the first, followed where it is told good by the second's paths from where it
    ends, and elsewhere by the one path told that nothing was done.
note: Nothing here says the first program is a bringing or the second a try; the theorems do. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to
 K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheFlatHelperAReadingAQuarterWordAndOnASuccessARunToldGoodAtItsEndAndTheHelperBroughtAWalkThenTheFlatHelperWithTheirPaths

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry
  APFSib.TryPaths

namespace APFSib.Round

variable {S : Type} {A : S → Type}

/-- 1. A program told good or not; where it is told good a second program, and elsewhere nothing done. -/
noncomputable def roundP {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} (B : HProg sem meets Bool)
    (Tr : HProg sem meets TryTag) : HProg sem meets TryTag :=
  hbind B (fun ok => if ok = true then Tr else hret TryTag.none)

/-- 2. The round's paths. -/
noncomputable def roundM (mB : Multiset (Bool × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (mT : (Fin 4 → S) → Multiset (TryTag × (Fin 4 → S) × Matrix W4 W4 ℂ)) :
    Multiset (TryTag × (Fin 4 → S) × Matrix W4 W4 ℂ) :=
  mB.bind fun x => (if x.1 = true then mT x.2.1 else {(TryTag.none, x.2.1, 1)}).map (after x.2.2)

end APFSib.Round
