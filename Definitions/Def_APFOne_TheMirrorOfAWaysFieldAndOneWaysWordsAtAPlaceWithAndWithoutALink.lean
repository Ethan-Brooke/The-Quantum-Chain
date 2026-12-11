/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheMirrorOfAWaysFieldAndOneWaysWordsAtAPlaceWithAndWithoutALink
title: The mirror of a way's field, conjugating each number, turning the part against the axis over, and turning the whole by a quarter turn for each step from the origin; one way's words of ticks, makings and the common quarter turn, and what they leave held at the origin; and, with one link of count one, six ticks, the word with a making partway, and four record weights at the origin
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 11:06 Pacific: "can we import the new stuff to the one world? why have two... lets
 build a single one that holds all the rules". This seat's script, outside Lean, which found the mirror.
 Def_APFOne_AWordsActionAtAPlaceTheWordThenAMakingThereAndTwoWordsFromTheOrigin; Sib's tick through links;
 Def_APFOne_TheLoopCountOfAWaysLinksAroundASquareOfPlaces (witnessLinks).
status: SUPPLIED definition. Nothing is derived from the inputs.
statement: in words.
 1. mirrorNum q: the number with each part conjugated and the part against the axis turned over.
 2. conjNum q: the number with each part conjugated.
 3. mirror n ψ: at each place p, mirrorNum of what is held there, turned by n plus the sum of p's coordinates
    quarter turns.
 4. OneStep, runOne, shiftOf: one way's steps (a tick along an axis, a making at a place on a side, the common
    quarter turn), a list of them run in order, and the count of quarter turns by which a list moves the mirror.
 5. recordWeight l s v: the weight a list leaves at the origin, read by the making there on side s, from v held
    at the origin alone.
 6. sixTicksThrough L ψ and partwayThrough L ψ: six ticks through the links L, and the word with a making
    partway through them.
 7. fluxNum v and fluxPartNum v: what those leave at the origin from v, with the one link of count one.
 8. fourWeights v: the four record weights at the origin with that link: the making with the axis, the making
    against it, six ticks then the making with the axis, and the word with a making partway then the making with
    the axis.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_AWordsActionAtAPlaceTheWordThenAMakingThereAndTwoWordsFromTheOrigin
import Definitions.Def_APFOne_TheLoopCountOfAWaysLinksAroundASquareOfPlaces

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFOne.Mirror

def mirrorNum (q : Num4) : Num4 := ⟨q.r, -q.x, -q.y, q.z⟩
def conjNum (q : Num4) : Num4 := ⟨q.r, -q.x, q.y, -q.z⟩
def mirror (n : ZMod 4) (ψ : V3 → Num4) : V3 → Num4 := fun p =>
  iPow (n + ((p.x + p.y + p.z : ℤ) : ZMod 4)) (mirrorNum (ψ p))
inductive OneStep
  | tick (k : Fin 3)
  | make (q : V3) (s : Bool)
  | knock
def runOne : List OneStep → (V3 → Num4) → V3 → Num4
  | [], ψ => ψ
  | .tick k :: l, ψ => runOne l (tickField k ψ)
  | .make q s :: l, ψ => runOne l (APFOne.AtAPlace.makeAt q s ψ)
  | .knock :: l, ψ => runOne l (fun p => iTurn (ψ p))
def shiftOf : List OneStep → ZMod 4
  | [] => 0
  | .tick _ :: l => shiftOf l - 1
  | .make _ _ :: l => shiftOf l
  | .knock :: l => shiftOf l + 2
def recordWeight (l : List OneStep) (s : Bool) (v : Num4) : ℤ :=
  weight (APFPaper6.MarkWorld.partOn s (runOne l (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩))

def sixTicksThrough (L : APFOne.Quarter.LinksQ) (ψ : V3 → Num4) : V3 → Num4 :=
  tickThrough 0 (L 0) (tickThrough 2 (L 2) (tickThrough 1 (L 1) (tickThrough 0 (L 0) (tickThrough 2 (L 2)
    (tickThrough 1 (L 1) ψ)))))
def fluxNum (v : Num4) : Num4 :=
  ⟨2 * (v.r - v.y) + 2 * (v.x - v.z), 2 * (v.x - v.z) - 2 * (v.r - v.y),
    2 * (v.r + v.y) + 2 * (v.x + v.z), 2 * (v.x + v.z) - 2 * (v.r + v.y)⟩
def partwayThrough (L : APFOne.Quarter.LinksQ) (ψ : V3 → Num4) : V3 → Num4 :=
  tickThrough 0 (L 0) (tickThrough 2 (L 2) (tickThrough 1 (L 1) (tickThrough 0 (L 0) (tickThrough 2 (L 2)
    (APFOne.AtAPlace.makeAt ⟨0, 1, 0⟩ true (tickThrough 1 (L 1) ψ))))))
def fluxPartNum (v : Num4) : Num4 :=
  ⟨2 * v.r - 2 * v.z, 2 * v.x + 2 * v.y, 2 * v.x + 2 * v.y, -2 * v.r + 2 * v.z⟩
/-- 8. The four record weights at the origin, with one link of count one. -/
def fourWeights (v : Num4) : Fin 4 → ℤ := ![weight (APFPaper6.MarkWorld.partOn true v),
  weight (APFPaper6.MarkWorld.partOn false v),
  weight (APFPaper6.MarkWorld.partOn true
    (sixTicksThrough (APFOne.Quarter.witnessLinks 1) (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩)),
  weight (APFPaper6.MarkWorld.partOn true
    (partwayThrough (APFOne.Quarter.witnessLinks 1) (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩))]

end APFOne.Mirror
