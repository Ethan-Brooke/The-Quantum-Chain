/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 139
name: APFSeeker_AlternateColumnsOfTurnedSquares
title: A pattern of alternating columns meets the flat-predecessor test with two incident squares at each place
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 139 at 87a9ab9d8ee7f31488adacdef21f203220aca9e7; original declarations in Stripe139; Builder pass 608, section 3.
statement: A pattern of alternating columns meets the flat-predecessor test with two incident squares at each place.
-/
import Definitions.Def_APFSeeker_LinksWithPrescribedPlanarSquareFlux

set_option autoImplicit false

namespace Seeker.Stripe139

open Seeker.Incidence139 Seeker.Patterns139
open APFOne.SibsFluxClosure (LinksQ)
open APFOne.TubesInSpace (corner3 closure K3)

def stripes : Set (ℤ × ℤ) := {p | p.1 % 2 = 0}

def leftEdge (x : ℤ) := x - x % 2

end Seeker.Stripe139
