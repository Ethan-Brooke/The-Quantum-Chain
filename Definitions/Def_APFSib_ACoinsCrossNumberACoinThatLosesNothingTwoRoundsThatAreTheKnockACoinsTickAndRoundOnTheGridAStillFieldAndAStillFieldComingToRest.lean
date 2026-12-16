/-
APF Foundation Ledger — definition node (Sib, 2026-12-16; research, record 196)
name: APFSib_ACoinsCrossNumberACoinThatLosesNothingTwoRoundsThatAreTheKnockACoinsTickAndRoundOnTheGridAStillFieldAndAStillFieldComingToRest
title: A coin's cross number, a coin that loses nothing, two rounds that are the knock, a coin's tick and round on
 the grid, a still field, and a still field coming to rest
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-16 07:13 Pacific: "Let's derive the relays conditions next". The conditions
 are pass 756's (rows 1645 and 1646), read in the walk by rows 1665 and 1666.
status: DEFINITIONS; research, record 196.
statement: (1) cdet: a coin's cross number, a d less b c. (2) LosesNothing: the coin takes no two-part number but
 nought to nought. (3) TwoRoundsAreTheKnock: the coin's sixth power is a nonzero whole multiple of i, one way or the
 other. (4) Field: a two-part number at every place of the grid. (5) coinTick: the grid's tick (tickField, in
 Def_APFPaper6_MarksOnTheGrid) with the relay put as any coin: at each place the coin's first output of the number behind and its second of the
 number ahead. (6) coinRound: along the second axis, the third, then the first, as roundTicks. (7) still: one
 two-part number at every place. (8) ComesToRest: from every still field, after enough rounds, one more round only
 multiplies the field at every place by one Gaussian integer, so its ray, which is what a way's records read (row
 1661, record 218), no longer changes. (9) asGI: a place's number as two Gaussian integers, one per heading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_ATwoPartNumbersWeightACoinActingOnItAWeightThatSeesOnlyTheWeightBeforeAndACoinThatKeepsTheRayOfEveryTwoPartNumber
import Definitions.Def_APFPaper6_MarksOnTheGrid

set_option autoImplicit false

namespace APFSib.RelayFromRest

open APFOne.Coins APFPaper6.TurnRule3 APFPaper6.MarkGrid

/-- 1. A coin's cross number: a d less b c. -/
def cdet (M : M2) : GI := gadd (gmul M.a M.d) (gmul ⟨-1, 0⟩ (gmul M.b M.c))

/-- 2. The coin loses nothing: the only two-part number it takes to nought is nought. -/
def LosesNothing (M : M2) : Prop := ∀ x y : GI, mvec M x y = (gzero, gzero) → x = gzero ∧ y = gzero

/-- 3. Two rounds are the knock: the coin's sixth power is a nonzero whole multiple of i, one way or the other. -/
def TwoRoundsAreTheKnock (M : M2) : Prop :=
  (mpow M 6).b = gzero ∧ (mpow M 6).c = gzero ∧ (mpow M 6).a = (mpow M 6).d ∧ (mpow M 6).a.re = 0 ∧
    (mpow M 6).a.im ≠ 0

instance (M : M2) : Decidable (TwoRoundsAreTheKnock M) := by unfold TwoRoundsAreTheKnock; infer_instance

/-- 4. A field of two-part numbers on the grid's places. -/
abbrev Field : Type := V3 → GI × GI

/-- 5. A coin's tick along an axis: at each place, the coin's first output of the number behind and its second
output of the number ahead. With the relay it is the grid's tick. -/
def coinTick (M : M2) (k : Fin 3) (ψ : Field) : Field := fun p =>
  ((mvec M (ψ (behind k p)).1 (ψ (behind k p)).2).1, (mvec M (ψ (ahead k p)).1 (ψ (ahead k p)).2).2)

/-- 6. A coin's round: a tick along the second axis, then the third, then the first. -/
def coinRound (M : M2) (ψ : Field) : Field := coinTick M 0 (coinTick M 2 (coinTick M 1 ψ))

/-- 7. A still field: one two-part number at every place. -/
def still (x y : GI) : Field := fun _ => (x, y)

/-- 8. Under the coin, every still field comes to rest: after enough rounds, one more round only multiplies the
field at every place by one Gaussian integer. -/
def ComesToRest (M : M2) : Prop :=
  ∀ x y : GI, ∃ N : ℕ, ∃ g : GI, ∀ p : V3,
    (coinRound M)^[N + 1] (still x y) p =
      (gmul g ((coinRound M)^[N] (still x y) p).1, gmul g ((coinRound M)^[N] (still x y) p).2)

/-- 9. A place's number as two Gaussian integers, one per heading: (r + i x, y + i z). -/
def asGI (q : Num4) : GI × GI := (⟨q.r, q.x⟩, ⟨q.y, q.z⟩)

end APFSib.RelayFromRest
