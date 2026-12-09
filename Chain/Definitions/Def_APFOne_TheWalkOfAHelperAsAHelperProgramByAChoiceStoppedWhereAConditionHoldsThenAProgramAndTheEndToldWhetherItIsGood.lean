/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 316, 2026-11-30; not gated, not reviewed)
name: APFOne_TheWalkOfAHelperAsAHelperProgramByAChoiceStoppedWhereAConditionHoldsThenAProgramAndTheEndToldWhetherItIsGood
title: The walk of a helper as a helper program, by a choice of act at each situation, stopped where a condition
 holds, then a program; the end told whether it is good; and a map on one helper of the pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 17:08 Pacific: "proceed". This seat's plan for the walk home (NOTE of
 15:57), step W1, and its pass 315 (numWalk, holdPol, stopExp). Sib's helper programs (row 203: HProg, hact) and her
 world of two carriers and two helpers (onWay4, jsem4). Sib's MSG_313 (16:55): the walk home stands as planned.
status: DEFINITIONS.
statement: in words.
 1. (walkThen) The walk of helper i by a choice pol, stopped where stop holds, for at most n steps, then Q: with no
    steps left or where helper i's situation stops, Q; elsewhere, on helper i, the quarter word (instrument 2) where
    pol says and the x-reading (instrument 1) elsewhere, then the walk with one step fewer, whatever the branch.
 2. (tellGood) Nothing more done; the end told whether helper i's situation is good.
 3. (onHelper) A map on helper i of the pair of helpers: on the first factor for helper 2, on the second for 3.
note: The acts are the one world's instruments by index (1 the x-reading, 2 the quarter word), as in row 173's sem.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_AWalkOnStatesItsExpectationStoppedWhereAConditionHoldsAndANumbersWalkInTheOneWorldTakingTheQuarterWordWhereAChoiceSaysAndTheXReadingElsewhere
import Definitions.Def_APFSib_HelperProgramsTreesOnTheHelpersWithAContinuationAtEachEndToldATagTheirActsMeetingsAndBindsAndTheirFormAtASituation

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.WorldInst

namespace APFOne.WalkProg

/-- 1. The walk of helper `i` by `pol`, stopped where `stop` holds, for at most `n` steps, then `Q`. -/
noncomputable def walkThen (sem : (s : Sit) → Fin 4 → Inst Sit) (meets : Sit → Sit → Bool) (pol stop : Sit → Bool)
    (i : Fin 4) (Q : HProg sem meets Bool) (n : ℕ) : HProg sem meets Bool :=
  Nat.rec Q (fun _ P => fun kc s => if stop (s i) = true then Q kc s else
    if pol (s i) = true then hact i (fun _ => (2 : Fin 4)) (fun _ _ => P) kc s
    else hact i (fun _ => (1 : Fin 4)) (fun _ _ => P) kc s) n

/-- 2. Nothing more done; the end told whether helper `i`'s situation is good. -/
def tellGood (sem : (s : Sit) → Fin 4 → Inst Sit) (meets : Sit → Sit → Bool) (good : Sit → Bool) (i : Fin 4) :
    HProg sem meets Bool :=
  fun kc s => kc (good (s i)) s

/-- 3. A map on helper `i` of the pair of helpers: the first factor for helper 2, the second for helper 3. -/
noncomputable def onHelper (i : Fin 4) (K : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  if i = 2 then APFTarget.kron K 1 else APFTarget.kron 1 K

end APFOne.WalkProg
