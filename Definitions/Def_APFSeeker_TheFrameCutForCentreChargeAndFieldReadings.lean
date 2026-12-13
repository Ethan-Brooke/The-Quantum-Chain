/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 155
name: APFSeeker_TheFrameCutForCentreChargeAndFieldReadings
title: Frame cut in the centre charge and field readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 155, FrameCut155.lean and its original source and build records.
statement: Paper 2 applies its centre-charge map to each oriented edge label before taking the signed sum. Test a single pointwise calibration by that prescription.
-/
import Theorems.Thm_APFSeeker_the_frame_statements_for_local_frames_and_port_readings
import Theorems.Thm_APFOne_in_the_quarter_turn_one_world_no_turn_changes_a_loop_count_and_a_loop_of_any_count_but_nought_is_seen_by_what_can_follow

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.Quarter APFPaper6.TurnRule3

open APFPaper6.MarkGrid (ahead behind)

open APFOne.TicksBeforePair (site)

open Seeker.Frame154 (present)

namespace Seeker.FrameCut155

/-- Signed sum on the six links crossing the singleton {p}, using the stored
positive-axis orientation. This tests the direct identification of the
connection labels with Paper 2's oriented centre-flux labels. -/
def rawCut (L : LinksQ) (p : V3) : ZMod 4 :=
  L 0 p - L 0 (behind 0 p) + (L 1 p - L 1 (behind 1 p)) +
    (L 2 p - L 2 (behind 2 p))

/-- Only the local reference one step beyond the original home changes. -/
def neighbor (a : ZMod 4) (p : V3) : ZMod 4 :=
  if p = ahead 0 site then a else 0

/-- Paper 2 applies its centre-charge map to each oriented edge label before
taking the signed sum. Test a single pointwise calibration by that prescription. -/
def codedCut {A : Type*} [AddCommGroup A] (f : ZMod 4 → A) (L : LinksQ) : A :=
  f (L 0 site) - f (L 0 (behind 0 site)) +
    (f (L 1 site) - f (L 1 (behind 1 site))) +
    (f (L 2 site) - f (L 2 (behind 2 site)))

end Seeker.FrameCut155
