/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 139
name: APFSeeker_LinksWithPrescribedPlanarSquareFlux
title: A signed discrete primitive supplies links for any specified subset of planar squares at every height
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 139 at 87a9ab9d8ee7f31488adacdef21f203220aca9e7; original declarations in Patterns139; Builder pass 608, section 3.
statement: A signed discrete primitive supplies links for any specified subset of planar squares at every height.
-/
import Definitions.Def_APFSeeker_OrientedSquareFluxAndTwoLinkFields

set_option autoImplicit false

namespace Seeker.Patterns139

open Seeker.Incidence139
open APFPaper6.TurnRule3 (V3)
open APFPaper6.MarkGrid (ahead)
open APFOne.SibsFluxClosure (LinksQ loopCount)
open APFOne.TubesInSpace (K3 closure up)

/-- Discrete primitive anchored at zero, counting backwards on the negative half-axis. -/
def primitive (f : ℤ → ZMod 4) : ℤ → ZMod 4
  | .ofNat n => ∑ j ∈ Finset.range n, f (.ofNat j)
  | .negSucc n => -(∑ j ∈ Finset.range (n + 1), f (.negSucc j))

def links (pattern : ℤ → ℤ → ZMod 4) : LinksQ :=
  fun k p => if k = 1 then primitive (fun x => pattern x p.y) p.x else 0

end Seeker.Patterns139
