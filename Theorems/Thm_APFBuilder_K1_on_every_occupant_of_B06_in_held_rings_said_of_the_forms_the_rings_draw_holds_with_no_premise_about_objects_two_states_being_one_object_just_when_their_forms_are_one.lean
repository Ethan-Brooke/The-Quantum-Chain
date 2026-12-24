/-
name: APFBuilder_K1_on_every_occupant_of_B06_in_held_rings_said_of_the_forms_the_rings_draw_holds_with_no_premise_about_objects_two_states_being_one_object_just_when_their_forms_are_one
title: K1 on every occupant of B06 in held rings, said of the forms the rings draw, holds with no premise about objects, two states being one object just when their forms are one
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, K1 of the forms themselves (Closet builder/669), 23 December 2026, on the advice of Auditor 313 and after her Object313, which stays private. Carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 K1_of_the_forms, same_object_exactly_when_one_form, every_object_is_drawn.
note: An object is here a form that a state draws, by record 270. Nothing is said of an object given in some other way. B01 is not derived and stays installed. The author approved the scope on 23 December, 20:52 (record 272). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheFormsTheStatesOfAContextDrawAsItsObjects

set_option autoImplicit false

namespace APFBuilder.OfTheForms

open APFBuilder.AnyObject

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.K1FromTheTable

open APFSib.HeldRingWorld (Rd)

open APFBuilder.K1Closed APFBuilder.K1Families APFSib.K1Experiments APFAuditor.Direct279 APFAuditor.List273 APFBuilder.K1Bound

open LawsOfForm APFBuilder.StatesAsForms

variable {X : Type*} {N : ℕ}

/-- **Record 270.** Two states are the same object exactly when the calculus makes their forms equal. -/
theorem same_object_exactly_when_one_form (rings : X → Outs (N + 1)) (x y : X) :
    drawn rings x = drawn rings y ↔ Algebra (formOf (rings x)) (formOf (rings y)) :=
  Equivalence.quot_mk_eq_iff (r := OneForm rings) ⟨fun _ => AlgebraBy.refl _, fun h => AlgebraBy.symm h, fun h h' => AlgebraBy.trans h h'⟩ x y

/-- Every object is drawn by some state. -/
theorem every_object_is_drawn (rings : X → Outs (N + 1)) (q : Object rings) : ∃ x, drawn rings x = q := Quot.inductionOn q fun x => ⟨x, rfl⟩

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
  [∀ g, DecidableEq (Record g)]

/-- **K1 of the forms themselves.** K1's end as it stood, with no premise about objects. Every context has its number of held rings, and its distinctions are said of the forms its
states draw. -/
theorem K1_of_the_forms
    (size : Context → ℕ) (view : (g : Context) → Raw g → Outs (size g + 1))
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g) (calibration : (g : Context) → R g → NNReal)
    (C : Context → NNReal) (D : (g : Context) → Set (Object (view g) → Bool))
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (J : (g : Context) → Finset (TaskOn (D g)) → Set {p // p ∈ protocols g})
    (actualJoint : Set (Sigma fun g => AlignmentOn (D g)))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      TaskOn (D g) → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
      TaskOn (D g) → Set (Record g) → Prop)
    (tested : (g : Context) → TaskOn (D g) → Prop) (epsilon : Context → ℝ)
    (h5 : Sentence5 D protocols keptFrag sufficient usesToRealize)
    (h6 : Sentence6 D protocols keptFrag sufficient usesToRealize tested)
    (h7 : Sentence7 resource calibration keptFrag epsilon)
    (h8 : Sentence8 D protocols keptFrag sufficient usesToRealize tested)
    (o : Sigma fun g => AlignmentOn (D g)) (p : {p // p ∈ protocols o.1})
    (h14 : Sentences1To4 step resource calibration C D protocols J actualJoint o p)
    (h9 : Sentence9 D protocols keptFrag sufficient usesToRealize tested o p)
    [DecidableEq (TaskOn (D o.1))]
    (knocks : ∀ r x, ∃ y, view o.1 y = APFAuditor.Home275.one r (view o.1 x))
    (out : Fin (size o.1) × Bool → TaskOn (D o.1)) (s : Fin (size o.1) × Bool → Bool)
    (listed : ∀ i x, view o.1 x (0, false) = false → view o.1 x (0, true) = false →
      (out i).1 (drawn (view o.1) x) = xor (view o.1 x (i.1.succ, i.2)) (s i))
    (tst : ∀ i, tested o.1 (out i)) (whole : CarriesAll (tested o.1) o.2)
    (keeps : HoldsKeep (partyScore (fun _ : ↥(keptByFragments keptFrag o.1 p.val.2) => epsilon o.1)
      (outKeeps (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) out
        (keptByFragments keptFrag o.1 p.val.2)))) :
    let read := readOf (fun (t : TaskOn (D o.1)) q => t.1 q) out s
    let score := completedScore (fun (t : TaskOn (D o.1)) q => t.1 q) out s
      (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1)
      (keptByFragments keptFrag o.1 p.val.2) (epsilon o.1)
    let bill := fun r : {p // p ∈ protocols o.1} => (calibration o.1 (resource o.1 r.val) : ℝ)
    K1Holds score ∧
    -- the completed classes are the original objects, as far as anything in the context tells them apart
    (∀ q q', (prepClass score q = prepClass score q' ↔ ∀ t ∈ D o.1, t q = t q') ∧
      (testClass score q = testClass score q' ↔ ∀ t ∈ D o.1, t q = t q')) ∧
    (∀ v : Outs (size o.1), ∃ q, read q = v) ∧
    -- each score is the bill of a protocol that draws alone what the two objects have alike, less half of the bill of one
    -- that draws alone all the listed outputs
    (∀ e q, let A := (Finset.univ.filter fun i => (out i).1 e = (out i).1 q).image out
      (∃ r, DrawsExactly (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) (tested o.1) r A) ∧
      ∀ r r', DrawsExactly (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) (tested o.1) r A →
        DrawsExactly (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) (tested o.1) r'
          (Finset.univ.image out) → bill r ≤ C o.1 ∧ score e q = bill r - bill r' / 2) ∧
    ∃ c : ℝ, 0 < c ∧ c * (2 * (size o.1 : ℝ)) ≤ C o.1 ∧ (o.2.carried = Finset.univ.image out → bill p = c * (2 * (size o.1 : ℝ))) ∧
      (∀ (T : Finset (Fin (size o.1) × Bool)) r, DrawsExactly (keptByProtocol protocols keptFrag o.1) (sufficient o.1)
        (usesToRealize o.1) (tested o.1) r (T.image out) → bill r = c * T.card) ∧
      -- families side by side: one score, off their joint counts alone
      ∀ S, ReadsSideBySide score S →
      (∀ E P, S E P = joint c (oriented (E.map read)) (oriented (P.map read))) ∧ K1Holds S ∧
      ∀ P P', (prepClass S P = prepClass S P' ↔ ∀ i, oriented (P.map read) i = oriented (P'.map read) i) ∧
        (testClass S P = testClass S P' ↔ ∀ i, oriented (P.map read) i = oriented (P'.map read) i) :=
  K1_where_one_form_is_one_object (fun g => drawn (view g)) (fun g => every_object_is_drawn (view g)) step resource calibration C D protocols J actualJoint keptFrag sufficient
    usesToRealize tested epsilon h5 h6 h7 h8 o p h14 h9 (size o.1) (view o.1) (fun x y h => (same_object_exactly_when_one_form (view o.1) x y).2 h) knocks out s listed tst whole keeps

end APFBuilder.OfTheForms
