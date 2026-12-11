/-
CUT 2026-11-17 by the seat that wrote this file, on the author's word of 03:12 HST, "then let's bolt k2 to spine"
(RULING_K2s_recorded_side_goes_on_the_spine_2026-11-17), read as covering the cut on the precedent of K1 (his "Yes" of 2026-11-16 11:20 HST).
Only this block is new. The original header below it is unchanged. The code is unchanged except as this
block says. Where the original header differs from this block, this block governs. Pre-cut copy:
Old/Def_APFPaper5_K2_StateClass_pre-cut_2026-11-17.lean, sha256
0b92addd71027347a462e16e4d2483c4b94b1a093fd8e39cf8c9315e79099b89 (the file released on 2026-11-15 and reported
uploaded).
 - MOVED OUT, unchanged: keptClass, partyClass, recordForm and markLift, to
   Definitions/Def_APFPaper5_K2_RecordedClass. They carry the ruling of 2026-11-15 13:54 HST. This file
   imports that one, so everything the original header lists is still in scope here.
 - Import line added: Def_APFPaper5_K2_RecordedClass.
 - Left here, unchanged: activeClass (candidate A) and sideClass (candidate B), which the author did NOT
   choose. This file is a reference record. It is not part of what goes on the spine.
 - Still a DRAFT at this hash: not gated, not reviewed, not released, not built in the ledger repo, not
   built on the build machine.
 - Unchanged: no lane; no claim that the transfer is forced, that the carrier gap is closed or narrowed, or
   that Born is derived.

APF Foundation Ledger — definition node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-15; not
 gated, not reviewed, not released, not built in the ledger repo)
name: APFPaper5_K2_StateClass
title: What a state holds, as a class. RULED for what is recorded: the records its held family keeps. Two other candidates, not chosen, are kept as typed
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
ruling: the author, 2026-11-15 13:52 HST, "Seems like this is ok as it's about records which are not ever in
 superposition?", and 13:54 HST, "Yes", to this seat's "Shall I record this as your ruling: C for what is
 recorded, records are never in superposition, and the unrecorded part is left to K3?"
 (RULING_C_for_what_is_recorded_2026-11-15).
source: TEE_UP_K2_what_a_state_holds_2026-11-15 (the author, 2026-11-15 13:34 HST: "Yes", to "Shall I tee
 that up?"). Paper 1 Supplement v9.28:1829-1843 (a structural alignment is a carrier and a finite family of
 distinctions each reading 1 on it; "what the substrate is actually holding"), 1852-1860 (its cost: the sum
 of the costs of the carried distinctions plus an interface residue). FOUNDATION_INPUTS revision
 2026-11-14.1, B02, second sentence (every combination of sides is held). The builder seat's
 Def_APFPaper5_K1_MarkTable (ind, atomTable, tableForm) and Def_APFPaper5_K1_PartyScore (keptCost).
standing: keptClass, partyClass, recordForm and markLift carry the ruling: for what is RECORDED, the class of
 a held family is the list of records it keeps. activeClass (A) and sideClass (B) were NOT chosen; they are
 kept so that Thm_APFPaper5_K2_state_class_candidates still states what each costs. Nothing here is an
 input. What a state holds that is not recorded is not typed; it is left to K3.
definitions:
 - activeClass (candidate A, not chosen): on each listed distinction, 1 if the state reads it true and 0 if not.
 - sideClass (candidate B, not chosen): on each listed distinction, 1 if the state reads it true and -1 if not.
 - keptClass (C, ruled for what is recorded): on each record, 1 if the family keeps it and 0 if not. A class of records, not of
   distinctions.
 - partyClass: on each record, 1 if the distinction is listed against it and 0 if not.
 - recordForm: the weighted overlap of two classes of records.
 - markLift: the class of records a class of distinctions stands for: each distinction's list, added up.
no structure, no class, no Prop-valued field.
-/
import Definitions.Def_APFPaper5_K1_MarkTable
import Definitions.Def_APFPaper5_K1_PartyScore
import Definitions.Def_APFPaper5_K2_RecordedClass

set_option autoImplicit false
open APFPaper5.K1

namespace APFPaper5.K2

universe uI uX uD uW
variable {ι : Type uI} {X : Type uX} {D : Type uD} {W : Type uW}

/-- Candidate A (not chosen): the distinctions that read true, added up. -/
def activeClass (reads : D → X → Bool) (dist : ι → D) (x : X) : ι → ℝ :=
  fun i => ind (reads (dist i) x)

/-- Candidate B (not chosen): the side of each listed distinction. -/
def sideClass (reads : D → X → Bool) (dist : ι → D) (x : X) : ι → ℝ :=
  fun i => if reads (dist i) x then 1 else -1

end APFPaper5.K2
