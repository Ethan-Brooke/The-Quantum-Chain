/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 144
name: APFSeeker_the_field_frame_statements_for_field_readings_on_the_two_link_sources
title: Field frame in the field readings on the two link sources
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 144, FieldFrame144.lean and its original source and build records.
statement: Comparing the two complex components in the same frame is independent of the local frame at every site, including at both endpoints.
-/
import Definitions.Def_APFSeeker_TheFieldFrameForFieldReadingsOnTheTwoLinkSources

set_option autoImplicit false

namespace Seeker.FieldFrame144

open APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFSib.Links

open APFOne.TicksBeforePair (site)

open APFPaper6.MarkWorld (partOn)

theorem shift (g : V3 → ZMod 4) (L : LinksQ) :
    path (turnLinksAll g L) = path L + g right - g left := by
  simp [path,turnLinksAll,turnLinks,APFPaper6.MarkGrid.ahead,left,right]
  abel

theorem anchored (A : PlanarTrial142.Flux) : path (Patterns139.links A) = 0 := by
  simp [path,Patterns139.links,Patterns139.primitive]

private theorem turned (g : V3 → ZMod 4) (F : JField) (p : V3) :
    component (turnWay true g F) p = iPow (g p) (component F p) := by
  rw [turnWay_true]
  change partOn true (iPow (g p) (F p site).2) = iPow (g p) (partOn true (F p site).2)
  exact (iPow_partOn ..).symm

private theorem cancel (n : ZMod 4) (a b : Num4) :
    iPow n a = iPow n b ↔ a = b := by
  constructor
  · intro h
    have e := congrArg (iPow (-n)) h
    simpa only [← iPow_add,neg_add_cancel,iPow_zero] using e
  · exact congrArg _

/-- Comparing the two complex components in the same frame is independent
    of the local frame at every site, including at both endpoints. -/
theorem covariant (g : V3 → ZMod 4) (L : LinksQ) (F : JField) :
    aligned (turnLinksAll g L) (turnWay true g F) ↔ aligned L F := by
  unfold aligned
  rw [shift,turned,turned,← iPow_add]
  have e : path L + g right - g left + g left = g right + path L := by abel
  rw [e,iPow_add,cancel]

theorem atAnchor (A : PlanarTrial142.Flux) (F : JField) :
    aligned (Patterns139.links A) F ↔ component F left = component F right := by
  rw [aligned,anchored,iPow_zero]

end Seeker.FieldFrame144
