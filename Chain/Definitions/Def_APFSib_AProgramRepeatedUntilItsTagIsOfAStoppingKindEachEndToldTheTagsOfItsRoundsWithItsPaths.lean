/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_AProgramRepeatedUntilItsTagIsOfAStoppingKindEachEndToldTheTagsOfItsRoundsWithItsPaths
title: A program repeated until its tag is of a stopping kind, each end told the tags of its rounds; with its paths
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 08:58 Pacific: "proceed", to this seat's line on the builder's rows 232 and 233 and
 the round repeated. Rows 203 (hbind, hret) and 223 (after).
status: DEFINITIONS.
statement: in words.
 1. (repP) A program R run at most N times. After a round whose tag is of the stopping kind the end is told that
    tag alone; after any other round the rest follows, and the end is told the round's tag before the rest's.
    With no rounds left the end is told no tags.
 2. (repM) Its paths, from the paths of R at each situation.
note: Nothing here says what R is. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheRoundTheHelperBroughtThenWhereItIsToldGoodTheTryAndElsewhereNothingDoneWithItsPaths

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry
  APFSib.TryPaths

namespace APFSib.Repeat

variable {S : Type} {A : S → Type}

/-- 1. A program run at most `N` times, until its tag is of the stopping kind. -/
noncomputable def repP {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {T : Type} (stop : T → Bool)
    (R : HProg sem meets T) : ℕ → HProg sem meets (List T)
  | 0 => hret []
  | N + 1 => hbind R (fun t => if stop t = true then hret [t]
      else hbind (repP stop R N) (fun l => hret (t :: l)))

/-- 2. Its paths. -/
noncomputable def repM {T : Type} (stop : T → Bool)
    (mR : (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) :
    ℕ → (Fin 4 → S) → Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ)
  | 0, s => {([], s, 1)}
  | N + 1, s => (mR s).bind fun x =>
      (if stop x.1 = true then ({([x.1], x.2.1, 1)} : Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ))
        else (repM stop mR N x.2.1).bind fun y =>
          ({(x.1 :: y.1, y.2.1, 1)} : Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ)).map
            (after y.2.2)).map (after x.2.2)

end APFSib.Repeat
