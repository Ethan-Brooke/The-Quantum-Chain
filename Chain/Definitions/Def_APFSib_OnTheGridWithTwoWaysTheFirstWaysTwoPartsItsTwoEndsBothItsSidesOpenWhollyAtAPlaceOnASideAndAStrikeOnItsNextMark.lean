/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-02; not gated, not reviewed)
name: APFSib_OnTheGridWithTwoWaysTheFirstWaysTwoPartsItsTwoEndsBothItsSidesOpenWhollyAtAPlaceOnASideAndAStrikeOnItsNextMark
title: On the grid with two ways and the mark of the pair: the first way's two parts along its next axis, its far
 end and its near end, both its sides open somewhere, the first way wholly at a place on a side, and a strike on
 its next mark
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-02 13:20 Pacific: "proceed", on this seat's line before it: "carry this to
 one way of the pair in the one world, with the other way left alone; then type the pair's own side and see
 whether the two way-makings really hold it." The builder's grid with the tie (Def_APFPaper6_TheTieAsAWord), the
 grid's half of his one world, which these definitions follow, and this seat's row 290 for one way.
status: SUPPLIED definitions, and typing choices of this seat. That what is held is the first way wholly at a place
 on a side, with nothing said of the second, and that the perturbations are the first way's makings on its next
 mark, are CHOICES and are not ruled.
statement: in words.
 1. (cWith, cAgainst) Of a joint at a pair of places: the first way's part with its next axis and its part
    against it. Its record of the rule sends the one a place ahead and the other a place behind.
 2. (FarEnd1, NearEnd1, HasEnds1) The far end and the near end of what is held, for the first way.
 3. (BothOpen1) Both sides of the first way's present mark are open somewhere.
 4. (WhollyAt1, isWhollyAt1) The first way is wholly at a place on a side, and the same as a reading.
 5. (afterAStrike1, strikes1) A strike on the first way's next mark, and the two such at a held place.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TiedGridSourceData
import Definitions.Def_APFSib_OnTheGridTheTwoEndsOfWhatIsHeldBothSidesOpenAWayWhollyAtAPlaceOnASideAStrikeOnTheNextMarkAndAnAnswer

set_option autoImplicit false

namespace APFSib.PairHinge

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6 APFSib.GridHinge

/-- The first way's part with its next axis: what its record of the rule sends one place ahead. -/
def cWith (J : TwoWays.Joint2) : Num4 :=
  ⟨J.1.r - J.2.x, J.1.x + J.2.r, J.1.y - J.2.z, J.1.z + J.2.y⟩

/-- The first way's part against its next axis: what its record of the rule sends one place behind. -/
def cAgainst (J : TwoWays.Joint2) : Num4 :=
  ⟨J.1.r + J.2.x, J.1.x - J.2.r, J.1.y + J.2.z, J.1.z - J.2.y⟩

/-- Nothing is held with the first way above level `M`, and at that level the first way has a part with its next
axis. -/
def FarEnd1 (Ψ : TwoWaysGrid.JField) (M : ℤ) : Prop :=
  (∀ p q : V3, M < level p → Ψ p q = TwoWaysGrid.zeroJ) ∧
    ∃ p q : V3, level p = M ∧ cWith (Ψ p q) ≠ ⟨0, 0, 0, 0⟩

/-- Nothing is held with the first way below level `m`, and at that level it has a part against its next axis. -/
def NearEnd1 (Ψ : TwoWaysGrid.JField) (m : ℤ) : Prop :=
  (∀ p q : V3, level p < m → Ψ p q = TwoWaysGrid.zeroJ) ∧
    ∃ p q : V3, level p = m ∧ cAgainst (Ψ p q) ≠ ⟨0, 0, 0, 0⟩

/-- The field has both ends for the first way. -/
def HasEnds1 (Ψ : TwoWaysGrid.JField) : Prop := ∃ M m : ℤ, FarEnd1 Ψ M ∧ NearEnd1 Ψ m

/-- Both sides of the first way's present mark are open somewhere. -/
def BothOpen1 (Ψ : TwoWaysGrid.JField) : Prop :=
  (∃ p : V3, TwoWaysGrid.openFirstAt p true Ψ) ∧ ∃ p : V3, TwoWaysGrid.openFirstAt p false Ψ

/-- The first way is wholly at place `p` on side `s`: it can be found there on that side, not there on the other,
and nowhere else on either. Nothing is said of the second way. -/
def WhollyAt1 (p : V3) (s : Bool) (Ψ : TwoWaysGrid.JField) : Prop :=
  TwoWaysGrid.openFirstAt p s Ψ ∧ ¬ TwoWaysGrid.openFirstAt p (!s) Ψ ∧
    ∀ p' : V3, p' ≠ p → ∀ t : Bool, ¬ TwoWaysGrid.openFirstAt p' t Ψ

/-- The same, as a reading. -/
noncomputable def isWhollyAt1 (p : V3) (s : Bool) (x : TiedGrid.St) : Bool :=
  @decide (WhollyAt1 p s x.2) (Classical.propDecidable _)

/-- What a strike on the first way leaves: its record of the rule, a making by it of side `t` of its next mark at
place `p'`, and two more of its records of the rule. -/
def afterAStrike1 (c : TiedGrid.Ctx) (p' : V3) (t : Bool) (x : TiedGrid.St) : TiedGrid.St :=
  TiedGrid.act (TiedGrid.Fr.tick1 (c.1 + 1 + 1, c.2))
    (TiedGrid.act (TiedGrid.Fr.tick1 (c.1 + 1, c.2))
      (TiedGrid.made (c.1 + 1, c.2) true p' t (TiedGrid.act (TiedGrid.Fr.tick1 c) x)))

/-- The two strikes at a held place: one place ahead on the side with the axis, one place behind on the side
against it. -/
def strikes1 (c : TiedGrid.Ctx) (p : V3) : Set (TiedGrid.St → TiedGrid.St) :=
  {afterAStrike1 c (MarkGrid.ahead (c.1 + 1) p) true, afterAStrike1 c (MarkGrid.behind (c.1 + 1) p) false}

end APFSib.PairHinge
