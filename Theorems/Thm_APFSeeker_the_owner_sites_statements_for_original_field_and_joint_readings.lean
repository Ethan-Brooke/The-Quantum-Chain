/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_the_owner_sites_statements_for_original_field_and_joint_readings
title: Owner sites in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, OwnerSites141.lean and its original source and build records.
statement: Moving the two candidate home labels separately still gives the same actual alignment if each is to carry the original word as its own full-task protocol.
-/
import Theorems.Thm_APFSeeker_distinct_anchored_homes_have_separate_full_tasks_and_native_writer_keeper_histories
import Theorems.Thm_APFSeeker_the_original_occupant_set_identifies_one_home_and_one_actual_alignment

set_option autoImplicit false

open APFOne APFPaper6.TurnRule3 Seeker.Derivation

open APFOne.TicksBeforePair (site)

namespace Seeker.OwnerSites141

/-- Moving the two candidate home labels separately still gives the same actual
    alignment if each is to carry the original word as its own full-task protocol. -/
theorem uniqueForOriginalWord (C : NNReal) (hr : Respects C) (p q : V3)
    {a b : Sigma fun g : Ctx => APFB06.OriginalAlignment (InClass C g)
      (APFB06.physicalDomain (InClass C g) (Delta g) (hr g))}
    (aAt : a ∈ actualJointTwo C hr p) (bAt : b ∈ actualJointTwo C hr q)
    (servesP : sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr p).carried)
    (servesQ : sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr q).carried) :
    p = site ∧ q = site ∧ a = b := by
  have hp := (Anchored130.originalWordFullAt C hr p).mp servesP
  have hq := (Anchored130.originalWordFullAt C hr q).mp servesQ
  exact ⟨hp,hq,OriginalOwner130.sameActual C hr site (hp ▸ aAt) (hq ▸ bAt)⟩

end Seeker.OwnerSites141
