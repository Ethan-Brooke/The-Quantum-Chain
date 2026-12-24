/-
name: APFBuilder_TheSentencesOfB06SaidOfObjectsTakenInAnyWayAndAContextOfHeldRingsForANotionOfObject
title: The sentences of B06 said of objects taken in any way and a context of held rings for a notion of object
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, B01 for merged families, for K1 and for K3 (Closet builder/667), 23 December 2026. Research, carried under record 196. Definitions are placed apart from theorems.
status: definitions only.
statement: in words.
 Defined here: TaskOn, AlignmentOn, CarriesAll, HeldRingsFor, Sentences1To4, Sentence5, Sentence6, Sentence8, Sentence9, formOfRings. A distinction, an alignment, sentences 1 to 6, 8 and 9, and the form of the rings as an object.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFBuilder_on_every_occupant_of_B06_in_held_rings_K1s_classes_are_the_original_objects_and_each_score_is_the_bill_of_a_protocol_that_draws_what_two_objects_have_alike
import Definitions.Def_APFBuilder_TheFormOfAStateOfHeldRingsDrawnInMarksWithASideLeftOpenBesideEachOutputReadAgainstRing0
import Theorems.Thm_APFBuilder_Drawn_in_marks_with_a_side_left_open_beside_each_reading_two_states_with_no_record_kept_are_one_object_by_B01_exactly_when_the_algebra_makes_their_forms_one

set_option autoImplicit false

namespace APFBuilder.AnyObject

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.K1FromTheTable

open APFSib.HeldRingWorld (Rd)

open APFBuilder.K1Closed APFBuilder.K1Families APFSib.K1Experiments APFAuditor.Direct279 APFAuditor.List273 APFBuilder.K1Bound

section Said

/-- a yes or no said of objects, one of those the context makes -/
abbrev TaskOn {O : Type*} (D : Set (O → Bool)) := {d : O → Bool // d ∈ D}

/-- an object, with the whole finite family of distinctions it carries, each of them marked there -/
structure AlignmentOn {O : Type*} (D : Set (O → Bool)) where
  carrier : O
  carried : Finset (TaskOn D)
  active : ∀ d ∈ carried, d.val carrier = true

/-- the family an occupant carries leaves out none of the tested distinctions -/
def CarriesAll {O : Type*} {D : Set (O → Bool)} (test : TaskOn D → Prop) (a : AlignmentOn D) : Prop := ∀ t, test t → t ∈ a.carried

/-- a context is held rings, for a notion of object: all that it distinguishes is told by the rings' outputs, and all the rings knocked once is the same object -/
structure HeldRingsFor {X O : Type*} (ob : X → O) (D : Set (O → Bool)) {N : ℕ} (rings : X → Outs N) : Prop where
  told : ∀ x y, rings x = rings y → ∀ t ∈ D, t (ob x) = t (ob y)
  common : ∀ x, ∃ y, rings y = cknock (rings x) ∧ ob y = ob x

end Said

section Sentences

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}

variable [∀ g, DecidableEq (Record g)]

variable (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)

variable (resource : (g : Context) → WordFrom Frag g → R g)

variable (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)

variable {Obj : Context → Type*} (D : (g : Context) → Set (Obj g → Bool))

variable (protocols : (g : Context) → Set (WordFrom Frag g))

variable (J : (g : Context) → Finset (TaskOn (D g)) → Set {p // p ∈ protocols g})

variable (actualJoint : Set (Sigma fun g => AlignmentOn (D g)))

variable (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))

variable (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) → TaskOn (D g) → Prop)

variable (usesToRealize : (g : Context) → {p // p ∈ protocols g} → TaskOn (D g) → Set (Record g) → Prop)

variable (tested : (g : Context) → TaskOn (D g) → Prop)

/-- Sentences 1 to 4: an actually instantiated joint alignment `o`, its entire nonempty carried family inside the
context's capacity, and a whole protocol `p` of the original joint class that can follow some raw input. -/
def Sentences1To4 (o : Sigma fun g => AlignmentOn (D g))
    (p : {p // p ∈ protocols o.1}) : Prop :=
  o ∈ actualJoint ∧ o.2.carried.Nonempty ∧
    originalCost (J o.1) (fun q : {p // p ∈ protocols o.1} => resource o.1 q.val) (calibration o.1)
      o.2.carried ≤ (C o.1 : ENNReal) ∧
    p ∈ J o.1 o.2.carried ∧ ∃ x : Raw o.1, Cont step resource calibration C o.1 x p.val

/-- Sentence 5: each distinction has one record, the same in every protocol, and a protocol draws it exactly when it
keeps that record. -/
def Sentence5 : Prop :=
  ∀ g : Context, OneRecordEach (keptByProtocol protocols keptFrag g) (sufficient g) (usesToRealize g)

/-- Sentence 6: every record a protocol keeps is the record of some tested family it draws. -/
def Sentence6 : Prop :=
  ∀ g : Context, EveryRecordIsDrawn (keptByProtocol protocols keptFrag g) (sufficient g) (usesToRealize g) (tested g)

/-- Sentence 8: in every context some protocol draws no distinction. -/
def Sentence8 : Prop :=
  ∀ g : Context, ∃ q₀ : {p // p ∈ protocols g},
    DrawsExactly (keptByProtocol protocols keptFrag g) (sufficient g) (usesToRealize g) (tested g) q₀ ∅

/-- Sentence 9: the occupant draws exactly its family, and every part of that family is drawn alone. -/
def Sentence9 (o : Sigma fun g => AlignmentOn (D g))
    (p : {p // p ∈ protocols o.1}) : Prop :=
  DrawsExactly (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) (tested o.1) p o.2.carried ∧
    EveryPartDrawnAlone (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) (tested o.1)
      o.2.carried

end Sentences

section Notions

open LawsOfForm APFBuilder.StatesAsForms

/-- a state's form, and the forms that the algebra of the mark makes one with it -/
def formOfRings {n : ℕ} (z : Outs (n + 1)) : Quot fun a b : Outs (n + 1) => Algebra (formOf a) (formOf b) := Quot.mk _ z

end Notions

end APFBuilder.AnyObject
