/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_AScoreOnWhatIsHeldAtAPlaceAndWhatK1SaysOfIt
title: A score on what is held at a place, as a symmetric bilinear form on a way's number and on a joint of two ways, and the conditions that say it extends K1's ruled score: kept by the common quarter turn, nought between states on opposite sides of a distinction, and K1's score of a record at the unit of each side
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 08:02 Pacific: "Proceed", to the hinge of
 NOTE_from_Sib_what_remains_for_K2_…_2026-11-27: K1's score on the grid's records set beside the weight, at one
 place. K1's table is APFPaper5.K1.atomTable (ruling B); the common quarter turn is TwoWays.quarter.
status: SUPPLIED definitions on the grid's numbers at one place. Nothing is derived from the inputs.
statement: in words.
 1. coords4 q, form4 G q q': a way's number as four real coordinates, and K1's tableForm of a table G on
    them: the bilinear form with Gram matrix G. coords8 J, form8 G J J': the same for a joint of two ways (eight coordinates: the
    first way's side with the axis in J.1, against it in J.2; in each, the second way's side with the axis in
    the first two parts, against it in the last two).
 2. Symm4 G, Symm8 G: the form is symmetric.
 3. KeptByTheQuarterTurn4 G, KeptByTheCommonQuarterTurn8 G: the common quarter turn, which no distinction
    sees, leaves the form as it was.
 4. WhollyOn s q: a way's number wholly on side s. WhollyAt c J: a joint wholly at corner c, the first way on
    side c.1 and the second on side c.2.
 5. ApartAsK1_4 G: between a way's number wholly on one side and one wholly on the other the form is nought,
    where K1's score of the two sides' records, kept apart, is nought. CornersApart8 G: between joints wholly at
    two different corners the form is nought. This is the product rule for two ways; K1's ruled score does not
    give it (two corners that share one way's side share that way's record).
 6. UnitsAsK1_4 G eps: at the unit of each side the form is K1's score eps of that side's record with itself.
    CornerUnits8 G c: at the unit of each corner the form is c.
 7. sideTable eps: K1's table (atomTable) of a way's two sides, each with a record of its own of cost eps.
    fourTable eps and cornerClass s t: K1's table of the four side-distinctions of two ways at a place (way,
    side), each recorded apart at cost eps, and the recorded class of a joint at corner (s, t): the first
    way's side s and the second way's side t.
 8. gNoTurn and gNoApart: two tables on a way's number, each meeting all but one of the conditions.
 9. admits s q: 1 where a making of side s can run on q (its side is open), 0 where it cannot.
 10. ofCoords8 v: the joint with coordinates v; quarterCoords v: the coordinates of its common quarter turn;
    cornerOf i: the corner of the joint that coordinate i lies in.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. A form here is a score on supplied numbers; nothing says it is a probability.
-/
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace
import Definitions.Def_APFPaper5_K1_MarkTable

set_option autoImplicit false

namespace APFSib.Score

open APFPaper6.TurnRule3 APFSib.Links

/-- 1. A way's number as four real coordinates. -/
def coords4 (q : Num4) : Fin 4 → ℝ := ![(q.r : ℝ), (q.x : ℝ), (q.y : ℝ), (q.z : ℝ)]

/-- 1. The bilinear form with Gram matrix `G` on a way's number. -/
def form4 (G : Fin 4 → Fin 4 → ℝ) (q q' : Num4) : ℝ :=
  APFPaper5.K1.tableForm G (coords4 q) (coords4 q')

/-- 1. A joint of two ways as eight real coordinates. -/
def coords8 (J : APFPaper6.TwoWays.Joint2) : Fin 8 → ℝ :=
  ![(J.1.r : ℝ), (J.1.x : ℝ), (J.1.y : ℝ), (J.1.z : ℝ), (J.2.r : ℝ), (J.2.x : ℝ), (J.2.y : ℝ), (J.2.z : ℝ)]

/-- 1. The bilinear form with Gram matrix `G` on a joint. -/
def form8 (G : Fin 8 → Fin 8 → ℝ) (J J' : APFPaper6.TwoWays.Joint2) : ℝ :=
  APFPaper5.K1.tableForm G (coords8 J) (coords8 J')

/-- 2. The form is symmetric. -/
def Symm4 (G : Fin 4 → Fin 4 → ℝ) : Prop := ∀ i j, G i j = G j i

/-- 2. The form is symmetric. -/
def Symm8 (G : Fin 8 → Fin 8 → ℝ) : Prop := ∀ i j, G i j = G j i

/-- 3. The common quarter turn leaves the form as it was. -/
def KeptByTheQuarterTurn4 (G : Fin 4 → Fin 4 → ℝ) : Prop :=
  ∀ q q' : Num4, form4 G (iTurn q) (iTurn q') = form4 G q q'

/-- 3. The common quarter turn of a joint leaves the form as it was. -/
def KeptByTheCommonQuarterTurn8 (G : Fin 8 → Fin 8 → ℝ) : Prop :=
  ∀ J J' : APFPaper6.TwoWays.Joint2,
    form8 G (APFPaper6.TwoWays.jquarter J) (APFPaper6.TwoWays.jquarter J') = form8 G J J'

/-- 4. A way's number wholly on one side. -/
def WhollyOn : Bool → Num4 → Prop
  | true, q => q.y = 0 ∧ q.z = 0
  | false, q => q.r = 0 ∧ q.x = 0

/-- 4. A joint wholly at one corner: the first way on side `c.1`, the second on side `c.2`. -/
def WhollyAt (c : Bool × Bool) (J : APFPaper6.TwoWays.Joint2) : Prop :=
  (if c.1 then J.2 = ⟨0, 0, 0, 0⟩ else J.1 = ⟨0, 0, 0, 0⟩) ∧ WhollyOn c.2 J.1 ∧ WhollyOn c.2 J.2

/-- 5. Nought between a number wholly on one side and a number wholly on the other. -/
def ApartAsK1_4 (G : Fin 4 → Fin 4 → ℝ) : Prop :=
  ∀ q q' : Num4, WhollyOn true q → WhollyOn false q' → form4 G q q' = 0

/-- 5. Nought between joints wholly at two different corners: the product rule for two ways. -/
def CornersApart8 (G : Fin 8 → Fin 8 → ℝ) : Prop :=
  ∀ (c c' : Bool × Bool) (J J' : APFPaper6.TwoWays.Joint2), c ≠ c' → WhollyAt c J → WhollyAt c' J' →
    form8 G J J' = 0

/-- 6. At the unit of each side, K1's score of that side's record. -/
def UnitsAsK1_4 (G : Fin 4 → Fin 4 → ℝ) (eps : ℝ) : Prop :=
  form4 G ⟨1, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ = eps ∧ form4 G ⟨0, 0, 1, 0⟩ ⟨0, 0, 1, 0⟩ = eps

/-- 6. At the unit of each corner, the score `c`. -/
def CornerUnits8 (G : Fin 8 → Fin 8 → ℝ) (c : ℝ) : Prop :=
  form8 G (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) = c ∧
    form8 G (⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩) (⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩) = c ∧
    form8 G (⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩) (⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩) = c ∧
    form8 G (⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩) (⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩) = c

/-- 7. K1's table of a way's two sides, each with a record of its own of cost `eps`. -/
def sideTable (eps : ℝ) : Bool → Bool → ℝ :=
  APFPaper5.K1.atomTable (fun _ : Bool => eps) (fun (i a : Bool) => decide (i = a))

/-- 7. K1's table of the four side-distinctions of two ways (way, side), each recorded apart at cost `eps`. -/
def fourTable (eps : ℝ) : Bool × Bool → Bool × Bool → ℝ :=
  APFPaper5.K1.atomTable (fun _ : Bool × Bool => eps) (fun (i a : Bool × Bool) => decide (i = a))

/-- 7. The recorded class of a joint at corner `(s, t)`: the first way's side `s` and the second's side `t`
(the first way is `true` in the first slot). -/
def cornerClass (s t : Bool) : Bool × Bool → ℝ := fun d =>
  if d = (true, s) ∨ d = (false, t) then 1 else 0

/-- 8. A table meeting every condition but the quarter turn. -/
def gNoTurn : Fin 4 → Fin 4 → ℝ := ![![2, 1, 0, 0], ![1, 2, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]]

/-- 8. A table meeting every condition but nought between the sides. -/
def gNoApart : Fin 4 → Fin 4 → ℝ := ![![2, 0, 0, 1], ![0, 2, -1, 0], ![0, -1, 2, 0], ![1, 0, 0, 2]]

/-- 9. 1 where a making of side `s` can run on `q`, 0 where it cannot. -/
noncomputable def admits (s : Bool) (q : Num4) : ℝ :=
  haveI := Classical.propDecidable (APFPaper6.MarkWorld.SideOpen s q)
  if APFPaper6.MarkWorld.SideOpen s q then 1 else 0

/-- 10. The joint with coordinates `v`. -/
def ofCoords8 (v : Fin 8 → ℤ) : APFPaper6.TwoWays.Joint2 := (⟨v 0, v 1, v 2, v 3⟩, ⟨v 4, v 5, v 6, v 7⟩)

/-- 10. The coordinates of the common quarter turn of the joint with coordinates `v`. -/
def quarterCoords (v : Fin 8 → ℤ) : Fin 8 → ℤ := ![-v 1, v 0, -v 3, v 2, -v 5, v 4, -v 7, v 6]

/-- 10. The corner of the joint that coordinate `i` lies in. -/
def cornerOf : Fin 8 → Bool × Bool :=
  ![(true, true), (true, true), (true, false), (true, false), (false, true), (false, true), (false, false),
    (false, false)]

end APFSib.Score
