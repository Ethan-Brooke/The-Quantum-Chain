/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_MapsOfAWaysTwoGaussianPartsTheCommonKnockTheQuarterTurnAboutAnAxisAndTheMirror
title: Maps of a way's two Gaussian parts by Gaussian coefficients; the common knock; the quarter turn about an
 axis; and the mirror that reads a product from the other side
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 07:31: "1", to "P8 and P9 from the marks" (07:27: "How are we doing on the
 rest of our seam [atoms] any progress on the horizon here?"). Sib 561 (16 December): P8 and P9 are built into
 the linked one world's definitions, not derived. P9 (19 Nov 13:31): "At a place with three directions, a way
 holds one two-part number, read along each of the three axes, and nothing more"; under D0 the two parts are
 one whole Gaussian number on each heading. P8 (call 27): "At a corner between any two axes, the quarter turn of
 what a way holds is about an axis square to both."
status: SUPPLIED definitions, this seat's. Nothing is derived from the inputs. A way's number at a place is read
 as two Gaussian parts, u = (r, x) and v = (y, z), as numOfTwo reads two modulators (APFMark, 26 November) and
 as D0 reads the two headings.
statement: in words.
 1. gmap: the map of the two parts with Gaussian coefficients a, b, c, d, taking (u, v) to (a u + b v,
    c u + d v). Each coefficient is two whole numbers.
 2. commonKnock: both parts turned by i, (u, v) to (i u, i v): what a knock of both modulators reads as
    (APFMark, 26 November: the turn in place by the unit (0, 1, 0, 0)).
 3. quarterAbout F q: q plus F q; for F a half turn about an axis, twice the quarter turn about it over the root
    of two.
 4. eightRoots: the coefficients of eight maps, listed.
 5. conjQ: a number with its last three parts negated; it reads a product from the other side.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheWholeWorldTurnedThreeHalfTurnsAndAThirdTurnOfTwoCopiesInSpace
import Definitions.Def_APFPaper6_ATurnInPlace

set_option autoImplicit false

namespace APFSib.ThreeAxes

open APFPaper6.TurnRule3

/-- 1. The map of the two parts with Gaussian coefficients: (u, v) to (a u + b v, c u + d v). -/
def gmap (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ) (q : Num4) : Num4 :=
  ⟨a1 * q.r - a2 * q.x + b1 * q.y - b2 * q.z, a1 * q.x + a2 * q.r + b1 * q.z + b2 * q.y,
    c1 * q.r - c2 * q.x + d1 * q.y - d2 * q.z, c1 * q.x + c2 * q.r + d1 * q.z + d2 * q.y⟩

/-- 2. Both parts turned by i. -/
def commonKnock (q : Num4) : Num4 := ⟨-q.x, q.r, -q.z, q.y⟩

/-- 3. q plus F q. -/
def quarterAbout (F : Num4 → Num4) (q : Num4) : Num4 :=
  ⟨q.r + (F q).r, q.x + (F q).x, q.y + (F q).y, q.z + (F q).z⟩

/-- 4. Eight lists of coefficients (a1, a2, b1, b2, c1, c2, d1, d2). -/
def eightRoots : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(0, 1, 0, 0, 0, 0, 0, 1), (0, -1, 0, 0, 0, 0, 0, -1),
    (0, 0, 0, -1, 0, -1, 0, 0), (0, 0, 0, 1, 0, 1, 0, 0),
    (0, 0, -1, 0, 1, 0, 0, 0), (0, 0, 1, 0, -1, 0, 0, 0),
    (0, -1, 0, 0, 0, 0, 0, 1), (0, 1, 0, 0, 0, 0, 0, -1)]

/-- 5. A number with its last three parts negated. -/
def conjQ (q : Num4) : Num4 := ⟨q.r, -q.x, -q.y, -q.z⟩

end APFSib.ThreeAxes
