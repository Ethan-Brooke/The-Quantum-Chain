/-
APF Foundation Ledger — Seeker 099 reconstruction.
name: APFSeeker_TheSupportAndFullReturnOfTheNamedKnock
title: The original field, its two emitted port cells and the complete return history
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original Seeker 099, the named trial 091, and Sib 325 item 4.
status: A result on the supplied original two-place world.
statement: The spatial support comes from the original tick. The return word inserts the coupled knock between the prepared cut and the second original service.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheFourFieldEntriesAndASingleFragment
import Definitions.Def_APFSeeker_TheReachedCutsAndServingWordOfTrial091
import Definitions.Def_APFSeeker_SharedWordsFromPorts93
import Definitions.Def_APFSeeker_SharedWordsFromWriterBoundary
import Definitions.Def_APFSeeker_TrialNineOneTheHomeAndReturnWordsAndTheWordsTheirProofsUse

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (site)
open APFOne.TurnWriter (knock)
open APFOne.WriterBoundary (addField)
open Seeker.Ports093 (port93)
open Seeker.Derivation (zeroGain sameWord)
open Seeker.Lineage091 (wholeHome91)
open Seeker.Dispatch (Room)

namespace Seeker.Whole099
/-- Read the four Gaussian coordinates of the original field at the given pair of sites. -/
def fieldRead99 (F : JField) (p q : V3) := four99 (F p q)
end Seeker.Whole099

namespace Seeker.Support099
/-- A complete spatial address of the joint field. -/
abbrev Place99 := V3 × V3
/-- The original service's localized field. -/
def origin99 : JField := onlyAtJ site site (APFOne.CornerScalar.joint zeroGain TwoWays.singlet)
/-- The actual field after six ticks from the original finish. -/
def six99 : JField := fly (fly origin99)
/-- Extend the possible support along the tick's second-site axis. -/
def grow99 (k : Fin 3) (s : Finset Place99) : Finset Place99 :=
  s.image (fun z => (z.1,MarkGrid.ahead k z.2)) ∪ s.image (fun z => (z.1,MarkGrid.behind k z.2))
/-- Three ticks give one original flight. -/
def lap99 (s : Finset Place99) := grow99 0 (grow99 2 (grow99 1 s))
/-- The whole joint field vanishes at every address outside the set. -/
def covers99 (F : JField) (s : Finset Place99) : Prop :=
  ∀ p q, (p,q) ∉ s → F p q = zeroJ
/-- The finite set of places six ticks can reach from the original single site. -/
def stencil99 := lap99 (lap99 {(site,site)})
/-- The addresses with a nonzero joint in the actual field. -/
def occupied99 := stencil99.filter (fun z => six99 z.1 z.2 ≠ zeroJ)
/-- The two emitted port addresses. -/
def ports99 : Finset Place99 := {(site,port93 false),(site,port93 true)}
/-- The occupied addresses other than the two emitted ports. -/
def complement99 := occupied99 \ ports99
end Seeker.Support099

namespace Seeker.Note156
/-- The whole joint present at each emitted port of the actual trial. -/
def portCell : TwoWays.Joint2 := (⟨0,-4,4,0⟩,⟨-4,0,0,-4⟩)
end Seeker.Note156

namespace Seeker.Lineage092
/-- The stored joint read at the original writer's home address. -/
def homeJoint92 (y : Room) := y.1.2 site site
end Seeker.Lineage092

namespace Seeker.Return099
open Seeker.Support099 (six99)
open Seeker.Note156 (portCell)
/-- The field restricted to the two complete port cells. -/
def two99 : JField := addField (onlyAtJ site (port93 false) portCell) (onlyAtJ site (port93 true) portCell)
/-- The entire actual six-tick field restricted to the complement of the ports. -/
def other99 : JField := fun p q =>
  if p = site ∧ (q = port93 false ∨ q = port93 true) then zeroJ else six99 p q
/-- The return joint after the field's native turn. -/
def afterTurn99 := CornerScalar.joint (0,1) wholeHome91
/-- The original named prefix, the actual knock and the complete second serving word. -/
def turnedWord99 := prefix99.append (.cons knock sameWord.val.2)
end Seeker.Return099
