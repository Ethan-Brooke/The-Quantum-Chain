/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-13, pass 671; research, record 196)
name: APFOne_AFieldCarriedByAMapOfPlacesWithAMapAtEachPlaceAndTheFourMapsOfACountedSquareThatTakeACornerToAnAdjacentCorner
title: A field carried by a map of places with a map at each place; and the four maps of the counted square at the origin
 that take a corner to an adjacent corner: the two quarter turns about its centre and the two mirrors through it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-13 14:00 Pacific: "Let's proceed", after ledger 404's open item for this seat,
 B5's adjacent corners. NOTE pass 649 found by script that no point map with the parts kept or exchanged carries the
 tube form's origin class to an adjacent class; pass 650 typed the diagonal class. Built on Sib's tick through links.
status: SUPPLIED definitions. Nothing is derived from the inputs.
statement: in words.
 1. mapF σ f ψ: the field whose number at p is f p applied to ψ's number at σ p.
 2. turnQ p: (1 - y, x, z), the quarter turn about the centre (1/2, 1/2) of the counted square at the origin; it takes
    the origin to (1, 0, 0).
 3. turnQ' p: (y, 1 - x, z), the other quarter turn about that centre; it takes the origin to (0, 1, 0).
 4. mirX p: (1 - x, y, z), the mirror through the centre across the first axis; it takes the origin to (1, 0, 0).
 5. mirY p: (x, 1 - y, z), the mirror through the centre across the second axis; it takes the origin to (0, 1, 0).
note: Research row: not an installed count change (record 196). No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFOne_TheHandOfThreeTablesAPlaceReadsAPlaceMovedLinksTurnedOverAndReadFromMovedPlacesAFieldsMirrorTheCheckerboardHandsAndTheTubeForm

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFOne.AdjacentCorners

/-- 1. A field carried by a map of places with a map at each place. -/
def mapF (σ : V3 → V3) (f : V3 → Num4 → Num4) (ψ : V3 → Num4) : V3 → Num4 := fun p => f p (ψ (σ p))

/-- 2. The quarter turn about the centre of the counted square at the origin. -/
def turnQ (p : V3) : V3 := ⟨1 - p.y, p.x, p.z⟩

/-- 3. The other quarter turn about that centre. -/
def turnQ' (p : V3) : V3 := ⟨p.y, 1 - p.x, p.z⟩

/-- 4. The mirror through the centre across the first axis. -/
def mirX (p : V3) : V3 := ⟨1 - p.x, p.y, p.z⟩

/-- 5. The mirror through the centre across the second axis. -/
def mirY (p : V3) : V3 := ⟨p.x, 1 - p.y, p.z⟩

end APFOne.AdjacentCorners
