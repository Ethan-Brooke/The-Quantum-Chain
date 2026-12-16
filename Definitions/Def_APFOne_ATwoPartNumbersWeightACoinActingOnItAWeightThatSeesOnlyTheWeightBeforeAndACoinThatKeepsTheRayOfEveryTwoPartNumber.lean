/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 763; research, record 196)
name: APFOne_ATwoPartNumbersWeightACoinActingOnItAWeightThatSeesOnlyTheWeightBeforeAndACoinThatKeepsTheRayOfEveryTwoPartNumber
title: A two-part number's weight, a coin acting on it, a weight after that sees only the weight before, and a coin
 that keeps the ray of every two-part number
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 20:33 Pacific: "Agree ... Good, proceed", on this seat's item 2: to
 read pass 756's two conditions on the coin as statements of the walk itself; then 20:40 "Proceed".
status: DEFINITIONS; research rows under record 196.
statement: (1) gnorm: a Gaussian integer's weight. (2) mvec: a coin acting on a two-part number. (3) wt2: a two-part
 number's weight. (4) WeightSeesOnlyWeight: two two-part numbers of one weight have, after the coin, one weight.
 (5) KeepsEveryRay: the coin takes every two-part number to a multiple of itself.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/

import Definitions.Def_APFOne_ACoinOnAWaysTwoPartsWithQuarterTurnEntriesItsPowersAFrameOfItAndTheRoundWalkItsThreeTicksMakeWithTheMovesAndTheirMoments
set_option autoImplicit false

namespace APFOne.Coins

/-- 1. A Gaussian integer's weight. -/
def gnorm (z : GI) : ℤ := z.re * z.re + z.im * z.im

/-- 2. A coin acting on a two-part number. -/
def mvec (M : M2) (x y : GI) : GI × GI := (gadd (gmul M.a x) (gmul M.b y), gadd (gmul M.c x) (gmul M.d y))

/-- 3. A two-part number's weight. -/
def wt2 (p : GI × GI) : ℤ := gnorm p.1 + gnorm p.2

/-- 4. The weight after the coin sees only the weight before: two two-part numbers of one weight have one weight
after it. -/
def WeightSeesOnlyWeight (M : M2) : Prop :=
  ∀ x y x' y' : GI, wt2 (x, y) = wt2 (x', y') → wt2 (mvec M x y) = wt2 (mvec M x' y')

/-- 5. The coin keeps the ray of every two-part number: it takes each to a multiple of itself. -/
def KeepsEveryRay (M : M2) : Prop := ∀ x y : GI, ∃ g : GI, mvec M x y = (gmul g x, gmul g y)

end APFOne.Coins
