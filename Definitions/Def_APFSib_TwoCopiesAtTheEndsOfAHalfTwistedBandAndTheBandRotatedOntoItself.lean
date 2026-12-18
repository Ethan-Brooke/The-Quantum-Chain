/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_TwoCopiesAtTheEndsOfAHalfTwistedBandAndTheBandRotatedOntoItself
title: Two copies at the ends of a half-twisted band, and the band rotated onto itself
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 04:17: "Yes, then let's try the Möbius strip". The author's pictures on file:
 the strip's twisted circuit, the knock as the twist, "its the occupant" (12 December); the run of knocks as the
 twisted double cover of the clock's cycle (master row of 11 December). Closet b45caa3: the heading turn J,
 taken twice, is minus one.
status: SUPPLIED definitions, this seat's. Nothing is derived from the inputs. A copy is a place with a frame, the
 frame being a way's number; the heading turn J is b45caa3's headTurn, read by hand as a half turn of space (Sib
 575, P8). A band with one half twist joins a frame f at one end to J f at the other.
statement: in words.
 1. neg4 f: a way's number negated.
 2. band x1 x2 f: two copies, the first at x1 with frame f, the second at x2 with frame J f: the two ends of a band
    with one half twist.
 3. rigidHalfTurn c: the pair turned a half turn as one body about the band's middle. Each copy goes to the other's
    place, its frame turned by J; the copies keep their names.
 4. antiAmp: an amplitude of two copies that reads only their frames, f.r g.y - f.y g.r: odd in each frame and
    negated by exchanging the copies. A witness that the hypotheses of the spin-statistics statement can all hold.
 5. evenAmp: the product of the two frames' weights: unchanged by negating a frame or by exchanging the copies. A
    witness for the control.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheHeadingTurnOfAWayItsFullTurnOnTheFirstWayOfAJointAndTheJointNegated

set_option autoImplicit false

namespace APFSib.TheBand

open APFPaper6.TurnRule3 APFSib.Exclusion

/-- 1. A way's number negated. -/
def neg4 (f : Num4) : Num4 := ⟨-f.r, -f.x, -f.y, -f.z⟩

/-- 2. Two copies at the ends of a band with one half twist. -/
def band {P : Type} (x1 x2 : P) (f : Num4) : (P × Num4) × (P × Num4) := ((x1, f), (x2, headTurn f))

/-- 3. The pair turned a half turn as one body: each copy to the other's place, its frame turned by J. -/
def rigidHalfTurn {P : Type} (c : (P × Num4) × (P × Num4)) : (P × Num4) × (P × Num4) :=
  ((c.2.1, headTurn c.1.2), (c.1.1, headTurn c.2.2))

/-- 4. An amplitude reading only the frames, odd in each and negated by the exchange. -/
def antiAmp {P : Type} (c d : P × Num4) : ℤ := c.2.r * d.2.y - c.2.y * d.2.r

/-- 5. An amplitude reading only the frames' weights, kept by negating a frame and by the exchange. -/
def evenAmp {P : Type} (c d : P × Num4) : ℤ :=
  (c.2.r ^ 2 + c.2.x ^ 2 + c.2.y ^ 2 + c.2.z ^ 2) * (d.2.r ^ 2 + d.2.x ^ 2 + d.2.y ^ 2 + d.2.z ^ 2)

end APFSib.TheBand
