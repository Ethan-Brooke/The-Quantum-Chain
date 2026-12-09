/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_ARampOfANumber
title: Data for long waves of the model: a ramp of one number along a direction; the number turned about a direction; a number's weight and its own direction; and a wave written to first order in its wave number, with the part left over
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 19:55 HST, to this seat's question "Shall I type the long-wave match
 next: that to first order in the wave number, one cycle turns the two-part number about the wave's
 direction?": "Yes". A direction; no ruling. Def_APFPaper6_TheModelLaidOnTheHeadings (pass 139).
 Def_APFPaper6_OneAxisRule (pass 74), whose ramp along a number's own direction this widens to any
 direction. SUPPLIED by this seat: every definition here.
consumes_inputs: none.
standing: SUPPLIED. Bare data. It meets no declared form. No definition on file is changed.
statement: rampOf β n q is the number q at every place with a strength that rises along the
 direction n, one for each unit of it, from the level β. rampPlus s β n q c is s times that ramp with
 the number c added at every place. axisPart a n is the part of n along the axis a. aboutDir n q is
 q turned about the direction n: the sum over the three axes of n's part along the axis times
 sideOf of the axis. weightOf q is the sum of the squares of q's four parts. ownDir q is q's own
 direction: the three numbers r r + x x - y y - z z, twice x y + r z, twice x z - r y.
 firstOrderWave n q is q plus, at each place, the strength along n times q times the unit of the
 first part on the far side: a wave of wave number n written to first order. secondOrderPart n q is
 what is left over after a cycle, written out: it has n in it twice.
not_claimed: that there is a wave of every wave number in whole numbers. Nothing here is derived
 from the inputs.
-/
import Definitions.Def_APFPaper6_AStartAtTwoPlaces

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- A number at every place with a strength that rises along a direction. -/
def rampOf (β : ℤ) (n : V3) (q : Num4) (x : V3) : Num4 := nscale (β + dot n x) q

/-- A whole number times a ramp with one more number added at every place. -/
def rampPlus (s β : ℤ) (n : V3) (q c : Num4) (x : V3) : Num4 :=
  nscale s (numPlus (nscale (β + dot n x) q) c)

/-- The part of a direction along an axis. -/
def axisPart (a : ℕ) (n : V3) : ℤ :=
  match a with
  | 0 => n.x
  | 1 => n.y
  | _ => n.z

/-- A number turned about a direction. -/
def aboutDir (n : V3) (q : Num4) : Num4 :=
  numPlus (numPlus (nscale n.x (sideOf 0 q)) (nscale n.y (sideOf 1 q))) (nscale n.z (sideOf 2 q))

/-- The weight of a number. -/
def weightOf (q : Num4) : ℤ := q.r * q.r + q.x * q.x + q.y * q.y + q.z * q.z

/-- A number's own direction. -/
def ownDir (q : Num4) : V3 :=
  ⟨q.r * q.r + q.x * q.x - q.y * q.y - q.z * q.z, 2 * (q.x * q.y + q.r * q.z),
    2 * (q.x * q.z - q.r * q.y)⟩

/-- A wave of a set wave number, written to first order. -/
def firstOrderWave (n : V3) (q : Num4) (x : V3) : Num4 :=
  numPlus q (nscale (dot n x) (qmul q ⟨0, 1, 0, 0⟩))

/-- What a cycle leaves over on a first-order wave: it has the wave number in it twice. -/
def secondOrderPart (n : V3) (q : Num4) (x : V3) : Num4 :=
  nscale (2 * dot n x) (qmul (qmul ⟨0, n.x, n.y, n.z⟩ q) ⟨0, 1, 0, 0⟩)

end APFPaper6.TurnRule3
