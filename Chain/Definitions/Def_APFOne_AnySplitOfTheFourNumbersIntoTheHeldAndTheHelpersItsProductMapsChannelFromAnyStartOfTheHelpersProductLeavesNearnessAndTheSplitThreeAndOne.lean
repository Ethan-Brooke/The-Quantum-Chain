/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 324, 2026-12-01; not gated, not reviewed)
name: APFOne_AnySplitOfTheFourNumbersIntoTheHeldAndTheHelpersItsProductMapsChannelFromAnyStartOfTheHelpersProductLeavesNearnessAndTheSplitThreeAndOne
title: Any split of the four numbers into the held and the helpers: its product maps, the channel of a tree from any
 start of the helpers, product leaves, nearness on rank-one inputs, and the split of three held and one helper
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-01 08:09 Pacific: "Proceed". Sib's scoping NOTE of 2026-11-30 21:11,
 item 4 ("three numbers held and one helper: the channel, nearness and the chaining"), and her MSG_330, ask 3; this
 seat's MSG_332 ("ProductLeaves3"). Pass 311's Def (chanW, ProductLeaves, NearR, EndsIn), which this generalizes from
 the split two and two to any split. Sib's process trees (TreeM, leafKM, leafNM, leafEndM) and W4.
status: DEFINITIONS.
statement: in words. X is the corners of the numbers held, Y those of the helpers, and σ a bijection of the four
 numbers' sixteen corners with pairs of a corner of X and a corner of Y.
 1. (kronS) The map on the sixteen corners that is A on the held beside B on the helpers.
 2. (resInS, readOutS) The helpers set to w beside the held; the helpers read at the corner y.
 3. (wtF) A vector's weight: the sum of its entries' squared sizes, on any finite set of corners.
 4. (chanS) The held numbers' channel of a tree from the helpers' start w: over its leaves and the helpers' last
    corners, each map on the held times the input times its adjoint.
 5. (ProductLeavesS) Every leaf's map is a map on the held beside a map on the helpers.
 6. (NearS) Near the map g on rank-one inputs from every start of the helpers, with δ: each entry of the channel on
    v vᴴ from w is at most δ times w's weight times v's from w's weight times g v vᴴ gᴴ.
 7. (W8, split3) The corners of three numbers held, the two carriers and helper 2; and the split of the sixteen
    corners into those and helper 3's.
note: The split two and two is pass 311's, with σ the identity. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFOne_TheCarriersChannelOfATreeFromAnyStartOfTheHelpersProductLeavesNearnessOnRankOneInputsWhereATreeEndsAndTheGatesOneCarrierTurnsAndCZ
import Definitions.Def_APFSib_FormsOnTheFourNumbersCornersAMeetingOfTwoNumbersAsAProgramARunFollowedWithTheHelpersMapKeptTheUndoAndTheTryThroughOneHelperWithItsTagsAndTheirMaps

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource

namespace APFOne.Split

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- 1. A on the held beside B on the helpers. -/
def kronS (σ : W4 ≃ X × Y) (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) : Matrix W4 W4 ℂ :=
  Matrix.of fun p q => A (σ p).1 (σ q).1 * B (σ p).2 (σ q).2

/-- 2. The helpers set to `w` beside the held. -/
def resInS (σ : W4 ≃ X × Y) (w : Y → ℂ) : Matrix W4 X ℂ :=
  Matrix.of fun p x => if (σ p).1 = x then w (σ p).2 else 0

/-- 2. The helpers read at the corner `y`. -/
def readOutS (σ : W4 ≃ X × Y) (y : Y) : Matrix X W4 ℂ :=
  Matrix.of fun x p => if σ p = (x, y) then 1 else 0

/-- 3. A vector's weight. -/
def wtF {Z : Type} [Fintype Z] (w : Z → ℂ) : ℝ := ∑ z, Complex.normSq (w z)

variable {J : Type} {Bt : J → Type} {isem : ∀ s, Bt s → InstM W4 J}

/-- 4. The held numbers' channel of a tree from the helpers' start `w`. -/
noncomputable def chanS (σ : W4 ≃ X × Y) {s : J} (t : TreeM Bt isem s) (w : Y → ℂ) (ρ : Matrix X X ℂ) :
    Matrix X X ℂ :=
  ∑ q : Fin (leafNM t) × Y,
    (readOutS σ q.2 * leafKM t q.1 * resInS σ w) * ρ * (readOutS σ q.2 * leafKM t q.1 * resInS σ w)ᴴ

/-- 5. Every leaf's map is a map on the held beside a map on the helpers. -/
def ProductLeavesS (σ : W4 ≃ X × Y) {s : J} (t : TreeM Bt isem s) : Prop :=
  ∀ l, ∃ (A : Matrix X X ℂ) (B : Matrix Y Y ℂ), leafKM t l = kronS σ A B

/-- 6. Near `g` on rank-one inputs from every start of the helpers, with `δ`. -/
def NearS (σ : W4 ≃ X × Y) (δ : ℝ) {s : J} (t : TreeM Bt isem s) (g : Matrix X X ℂ) : Prop :=
  ∀ (w : Y → ℂ) (v : X → ℂ) (i j : X),
    ‖(chanS σ t w (vecMulVec v (star v)) - ((wtF w : ℝ) : ℂ) • (g * vecMulVec v (star v) * gᴴ)) i j‖ ≤
      δ * wtF w * wtF v

/-- 7. The corners of three numbers held: the two carriers' and helper 2's. -/
abbrev W8 : Type := (Fin 2 × Fin 2) × Fin 2

/-- 7. The split of the sixteen corners into the three held and helper 3. -/
def split3 : W4 ≃ W8 × Fin 2 where
  toFun p := ((p.1, p.2.1), p.2.2)
  invFun q := (q.1.1, (q.1.2, q.2))
  left_inv _ := rfl
  right_inv _ := rfl

end APFOne.Split
