/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_AKnockOfTheFirstModulatorInTheContextWithTheOutputsOnTheListItsFeedBackThenFourStepsOfItsRing
title: A knock of the first modulator in the context with the outputs on the list: the feed-back of its mark,
 then four steps of its ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 00:24 Pacific: "Proceed as advised", to this seat's
 next step of about 00:19: to check a whole knock from settled states with the outputs listed. A direction;
 not a ruling. The definition is the builder's knockFirst (Def_APFMark_TwoModulatorsInOneContext, 2026-11-26:
 one step of the first place's feed-back, then four steps of its ring), said of this seat's context of
 2026-12-04, with this seat's wire firstRingStepListed for the ring's step and the builder's feedBack for the
 feed-back.
status: SUPPLIED. A TYPING CHOICE: the builder's, carried to this seat's context. Not ruled as typed. That a
 knock is the feed-back and then four steps of the ring is supplied; so is the number four.
statement: definitions only, and no claim.
contents: knockFirstListed z: the state after a knock of the first modulator.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoModulatorsInOneContextWithTheirFourOutputsOnTheListEachAPlaceThatReadsItsOutputCellAndTheBuildersContextUnderneath
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false

namespace APFSib.OutputsOnTheList

open LawsOfForm APFMark.Inside

/-- A knock of the first modulator in the context with the outputs on the list: one step of the feed-back of
its mark, then four steps of its ring. -/
def knockFirstListed (z : APFMark.Listed.St (5, 17)) : APFMark.Listed.St (5, 17) :=
  (runWire (5, 17) firstRingStepListed)^[4]
    (runWire (5, 17) (feedBack twoModulatorsWithOutputsListed 0 0) z)

end APFSib.OutputsOnTheList
