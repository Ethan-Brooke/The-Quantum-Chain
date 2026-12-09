/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_TheOriginalObjectOfARawPossibilityItsB01ClassAndTheReadingOfEachOriginalWordOffItsProfile
title: The original object of a raw possibility, its B01 class, and the reading of each original word off its profile
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The Auditor's 020 and 021 (the author's priority, relayed: "we need to tie the ends to the
 acual occupant per your 020 note"), confirmed to this seat by the author at 13:40 Pacific: "Yes, proceed. Let's get
 this on our tree." Imported: Paper 1's continuation words (Cont, the whole-word budgeted class of record, author
 ruling of 2026-11-12) and B01's declared input (PhysicalState, physicalClass: the source quotient by equality of
 full admissible continuation profiles, Supplement v9.27 1220-1254 and 1303-1309).
status: SUPPLIED definitions. Nothing here is an input.
statement: in words. Fix one original context g, its fragments, step relation, resource, calibration and capacity.
 1. (Obj) The original object of a raw possibility of g: its B01 class, under the original profile Cont g.
 2. (profileReading) For each original word w of g, the reading of an object: whether w is in its profile. It is
    well defined on classes, since objects of one class have one profile.
note: These pin statement 13's free object type and record reading to the original B01 objects of one context. The
 reading uses the full profile, which B01 says the object is. It is not B06's kept records. Raw possibilities are
 admitted inputs of g; nothing here identifies one with the carrier (Paper 1 v9.27 line 1874 allows them to differ).
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper1_ContinuationWords
import Definitions.Def_APF_B01_DeclaredInput

set_option autoImplicit false

namespace APFOccupant.OnTheOriginal

open APFPaper1.Continuation

universe uC uF uX uR

variable {Context : Type uC} {Frag : Context → Context → Type uF} {Raw : Context → Type uX}
  {R : Context → Type uR}

/-- 1. The original object of a raw possibility of `g`: its B01 class under the original profile. -/
abbrev Obj (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g) (calibration : (g : Context) → R g → NNReal)
    (C : Context → NNReal) (g : Context) : Type uX :=
  APFB01.PhysicalState (Cont step resource calibration C g)

/-- 2. The reading of an object by an original word: whether the word is in its profile. -/
noncomputable def profileReading (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g) (calibration : (g : Context) → R g → NNReal)
    (C : Context → NNReal) (g : Context) (w : WordFrom Frag g) : Obj step resource calibration C g → Bool :=
  Quot.lift (fun x => @decide (Cont step resource calibration C g x w) (Classical.propDecidable _))
    (fun _ _ h => congrArg (fun P : WordFrom Frag g → Prop => @decide (P w) (Classical.propDecidable _)) h)

end APFOccupant.OnTheOriginal
