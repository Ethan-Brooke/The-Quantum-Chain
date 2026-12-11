/-
APF Foundation Ledger — definition node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-17; not
 gated, not reviewed, not released, not built in the ledger repo, not built on the build machine)
name: APFPaper5_K2_RecordedClass
title: What is recorded of a state: the list of records its held family keeps, as a class of records, with the weighted overlap of two such classes
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
ruling: the author, 2026-11-15 13:52 HST, "Seems like this is ok as it's about records which are not ever in
 superposition?", and 13:54 HST, "Yes" (RULING_C_for_what_is_recorded_2026-11-15): C for what is recorded;
 records are never in superposition; the unrecorded part is left to K3.
source: the author, 2026-11-17 03:12 HST: "then let's bolt k2 to spine" (RULING_K2s_recorded_side_goes_on_the_spine_2026-11-17).
 MOVED, NOT NEW. The six definitions below were typed on 2026-11-15. keptClass, partyClass, recordForm and
 markLift were in Def_APFPaper5_K2_StateClass (pre-cut sha256
 0b92addd71027347a462e16e4d2483c4b94b1a093fd8e39cf8c9315e79099b89, kept in Old/). heldFamily and recordedClass
 were in Thm_APFPaper5_K2_recorded_classes (pre-cut sha256
 7b838b50b1566bc7bd9006c2d2840d9424bf5e9bb2adceae18b87e8d3e911c2b, kept in Old/). Each is unchanged, character
 for character. They were moved so that the definition node of the recorded class does not carry the two
 candidates the author did not choose, and so that its definitions sit in a definition file.
 Paper 1 Supplement v9.28:1829-1843 (a structural alignment is a carrier and a finite family of
 distinctions each reading 1 on it; "what the substrate is actually holding"), 1852-1860 (its cost).
 The builder seat's Def_APFPaper5_K1_MarkTable (ind).
standing: DEFINITIONS, carrying the ruling of 2026-11-15 13:54 HST: for what is RECORDED, the class of a held
 family is the list of records it keeps. Nothing here is an input. What a state holds that is not
 recorded is not typed; it is left to K3.
definitions:
 - keptClass (C, ruled for what is recorded): on each record, 1 if the family keeps it and 0 if not. A class
   of records, not of distinctions.
 - partyClass: on each record, 1 if the distinction is listed against it and 0 if not.
 - recordForm: the weighted overlap of two classes of records.
 - markLift: the class of records a class of distinctions stands for: each distinction's list, added up.
 - heldFamily: among listed distinctions, those that read true on the state.
 - recordedClass: the list of records the held family keeps.
not claimed: anything about what a state holds that is not recorded; any action of a hold or a test on
 recorded classes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed,
 or that Born is derived.
no structure, no class, no Prop-valued field.
-/
import Definitions.Def_APFPaper5_K1_MarkTable

set_option autoImplicit false
open APFPaper5.K1

namespace APFPaper5.K2

universe uI uX uD uW
variable {ι : Type uI} {X : Type uX} {D : Type uD} {W : Type uW}

/-- C, ruled for what is recorded: the records a family keeps, as a class of records. -/
def keptClass (keeps : Finset D → W → Bool) (S : Finset D) : W → ℝ :=
  fun a => ind (keeps S a)

/-- The records a distinction is listed against, as a class of records. -/
def partyClass (mark : ι → W → Bool) (i : ι) : W → ℝ :=
  fun a => ind (mark i a)

/-- The weighted overlap of two classes of records. -/
def recordForm [Fintype W] (w : W → ℝ) (u v : W → ℝ) : ℝ :=
  ∑ a, w a * (u a * v a)

/-- The class of records a class of distinctions stands for. -/
def markLift [Fintype ι] (mark : ι → W → Bool) (x : ι → ℝ) : W → ℝ :=
  fun a => ∑ i, x i * ind (mark i a)

/-- The held family of a state: among the listed distinctions, those that read true on it. -/
def heldFamily (reads : D → X → Bool) (S : Finset D) (x : X) : Finset D :=
  S.filter (fun d => reads d x = true)

/-- What is recorded of a state: the list of records its held family keeps. -/
def recordedClass (keeps : Finset D → W → Bool) (reads : D → X → Bool) (S : Finset D) (x : X) :
    W → ℝ :=
  keptClass keeps (heldFamily reads S x)

end APFPaper5.K2
