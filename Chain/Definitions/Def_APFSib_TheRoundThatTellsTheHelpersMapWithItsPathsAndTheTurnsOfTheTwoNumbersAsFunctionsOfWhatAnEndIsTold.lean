/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_TheRoundThatTellsTheHelpersMapWithItsPathsAndTheTurnsOfTheTwoNumbersAsFunctionsOfWhatAnEndIsTold
title: The round that tells the helper's map, with its paths; and the turns of the two numbers as functions of
 what an end is told
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 10:18 Pacific: "proceed", to this seat's line on the builder's row 239 and a round
 on the bringing that tells, with the turns it leaves as functions of what is told. Row 234's Def (roundP,
 roundM), which the round here follows; row 240's Def (retag, bringT); row 221's Def (TryTag, pathMap); met.
status: DEFINITIONS.
statement: in words.
 1. (roundT) A first program told a thing or nothing. Where it is told a thing, a second program follows and the
    end is told that thing and the second's tag. Elsewhere nothing is done, and the end is told nothing and t0.
 2. (roundTM) Its paths, from the paths of the two.
 3. (sideP) The map on one number that keeps one side and kills the other.
 4. (thru2, thru1) What the helper has had done to it on a path with both meetings, or with one, when the
    numbers met sit at given sides: the told maps with a side kept at each meeting.
 5. (frob, turnOf) The sum over the entries of one map times the conjugate of another's; and the ratio by which
    a map is a multiple of another, set to one where the other is nought.
 6. (tagTurnU, tagTurnV) The turn of the first number, and of the second, read from what an end is told.
note: Nothing here says the turns are of size one, or that a path is CZ after them; that is for the Thm rows. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheRoundTheHelperBroughtThenWhereItIsToldGoodTheTryAndElsewhereNothingDoneWithItsPaths
import Definitions.Def_APFSib_TheHelperBroughtWithAGoodEndToldTheHelpersMapSinceBeforeTheReadingWithItsPathsAndAPathWithItsTagChanged

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry
  APFSib.TryPaths APFSib.TellBring

namespace APFSib.TellRound

variable {S : Type} {A : S → Type}

/-- 1. A first program told a thing or nothing; where a thing, the second program follows and the end is told
both. -/
noncomputable def roundT {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {α T : Type}
    (B : HProg sem meets (Option α)) (Tr : HProg sem meets T) (t0 : T) : HProg sem meets (Option α × T) :=
  hbind B (fun o => o.elim (hret (none, t0)) (fun a => hbind Tr (fun t => hret (some a, t))))

/-- 2. Its paths. -/
noncomputable def roundTM {α T : Type} (mB : Multiset (Option α × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (mT : (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) (t0 : T) :
    Multiset ((Option α × T) × (Fin 4 → S) × Matrix W4 W4 ℂ) :=
  mB.bind fun x =>
    (x.1.elim ({((none, t0), x.2.1, 1)} : Multiset ((Option α × T) × (Fin 4 → S) × Matrix W4 W4 ℂ))
      (fun a => (mT x.2.1).bind fun y =>
        ({((some a, y.1), y.2.1, 1)} : Multiset ((Option α × T) × (Fin 4 → S) × Matrix W4 W4 ℂ)).map
          (after y.2.2))).map (after x.2.2)

/-- 3. The map on one number that keeps side `a` and kills the other. -/
def sideP (a : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun k => if k = a then 1 else 0

/-- 4. What the helper has had done on a path with both meetings, the numbers met at sides `x` and `b`. -/
def thru2 (r1 r2 : Bool) (G R X : Matrix (Fin 2) (Fin 2) ℂ) (x b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  R * sideP (met r2 b) * G * sideP (met r1 x) * X

/-- 4. What the helper has had done on a path with one meeting, the number met at side `x`. -/
def thru1 (r1 : Bool) (G R X : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  R * G * sideP (met r1 x) * X

/-- 5. The sum over the entries of `M` times the conjugate of `N`'s. -/
def frob (M N : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := ∑ a, ∑ k, M a k * star (N a k)

open Classical in
/-- 5. The ratio by which `M` is a multiple of `N`; one where `N` is nought. -/
noncomputable def turnOf (M N : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := if frob N N = 0 then 1 else frob M N / frob N N

/-- 6. The turn of the first number, read from what an end is told. -/
noncomputable def tagTurnU : Option (Matrix (Fin 2) (Fin 2) ℂ) × TryTag → Fin 2 → ℂ
  | (some X, .gate r1 r2 G R) => fun x => turnOf (thru2 r1 r2 G R X x 0) (thru2 r1 r2 G R X 0 0)
  | (some X, .undo r1 G R) => fun x => turnOf (thru1 r1 G R X x) (thru1 r1 G R X 0)
  | _ => fun _ => 1

/-- 6. The turn of the second number, read from what an end is told. -/
noncomputable def tagTurnV : Option (Matrix (Fin 2) (Fin 2) ℂ) × TryTag → Fin 2 → ℂ
  | (some X, .gate r1 r2 G R) => fun b => turnOf (thru2 r1 r2 G R X 0 b) (thru2 r1 r2 G R X 0 0)
  | _ => fun _ => 1

end APFSib.TellRound
