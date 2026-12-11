/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-02;
 not gated, not reviewed, not released, not a live node)
name: APFOne_TheTieRuleATieIsADistinctionWhoseSidesATurnOfEachWayExchangesAndAMemberOneWhoseSidesOnlyItsOwnWaysTurnExchanges
title: The tie rule, in gauge form, on the world of record's own turns and makings: a candidate distinction of the grid is a tie when a turn of each of the two ways exchanges which of its sides can be made, and a member of one way when that way's turn does and no turn of the other way does
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-02 19:54 Pacific: "lets derive it", of the tie rule named open in the
 ruling record of call 80 (ruled (b1) at 19:47: the pair's side is a distinction for B06 and a tie, not a member, for
 BW (a)). The one world's turn of a way at a place, turnWayAt (Def_APFOne_ATurnOfAWayAtAPlaceAndTheLinkReadOffTheLedger
 AndTheJoint), a map of its states no distinction sees. The tied grid's own makings, Fr.mk and Fr.mkPair, and when
 they can run, TiedGrid.runs (Def_APFPaper6_TheTieAsAWord). The candidate distinctions' keys, TiedGrid.Dn.
status: SUPPLIED names. The rule is a definition offered by this seat in gauge form: on a lattice a link variable
 changes under a change of frame at either of its ends, and a site variable only at its own site. Nothing in it
 names a price, a record or BW. Which keys it makes ties is a theorem, not part of the rule.
statement: mkOf c d: the making of the candidate distinction keyed d. otherSide d: the same distinction, the other
 side. CanMake d x: d's making can run at x. Exchanges T d: after T, d can be made exactly where its other side could
 be made before. TurnedBy w d: a turn of way w at some place exchanges d. IsTie d: a turn of each way exchanges d.
 IsMemberOf w d: a turn of way w exchanges d and no turn of the other way does.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_ATurnOfAWayAtAPlaceAndTheLinkReadOffTheLedgerAndTheJoint

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFOne.TieRule

open APFOne.TheLink

/-- 1. The making of the candidate distinction keyed `d`: a way's side by that way's making at its place, the
pair's side by the making of the pair at its place. -/
def mkOf (c : GCtx) : APFPaper6.TiedGrid.Dn → APFPaper6.TiedGrid.Fr c c
  | Sum.inl d => APFPaper6.TiedGrid.Fr.mk c d.1 d.2.1 d.2.2
  | Sum.inr d => APFPaper6.TiedGrid.Fr.mkPair c d.1 d.2

/-- 2. The same candidate distinction, its other side. -/
def otherSide : APFPaper6.TiedGrid.Dn → APFPaper6.TiedGrid.Dn
  | Sum.inl d => Sum.inl (d.1, d.2.1, !d.2.2)
  | Sum.inr d => Sum.inr (d.1, !d.2)

/-- 3. The making of `d` can run at a state of the one world. -/
def CanMake {g : Ctx} (d : APFPaper6.TiedGrid.Dn) (x : St g) : Prop :=
  APFPaper6.TiedGrid.runs (mkOf g.1 d) x.1

/-- 4. A map of states exchanges the sides of `d`: after it, `d` can be made exactly where its other side could
be made before. -/
def Exchanges {g : Ctx} (T : St g → St g) (d : APFPaper6.TiedGrid.Dn) : Prop :=
  ∀ x : St g, CanMake d (T x) ↔ CanMake (otherSide d) x

/-- 5. A turn of way `w` (true: the first) at some place exchanges the sides of `d`. -/
def TurnedBy {g : Ctx} (w : Bool) (d : APFPaper6.TiedGrid.Dn) : Prop :=
  ∃ p : V3, Exchanges (turnWayAt (g := g) w p) d

/-- 6. The tie rule: `d` is a tie when a turn of each of the two ways exchanges its sides. -/
def IsTie {g : Ctx} (d : APFPaper6.TiedGrid.Dn) : Prop :=
  TurnedBy (g := g) true d ∧ TurnedBy (g := g) false d

/-- 7. `d` is a member of way `w` when a turn of `w` exchanges its sides and no turn of the other way does. -/
def IsMemberOf {g : Ctx} (w : Bool) (d : APFPaper6.TiedGrid.Dn) : Prop :=
  TurnedBy (g := g) w d ∧ ¬ TurnedBy (g := g) (!w) d

end APFOne.TieRule
