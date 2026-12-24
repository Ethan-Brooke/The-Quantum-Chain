/-
name: APFBuilder_K1_on_every_occupant_of_B06_in_held_rings_holds_with_one_premise_about_objects_that_what_the_algebra_of_the_mark_makes_one_form_is_one_object_and_B01_nowhere_in_it
title: K1 on every occupant of B06 in held rings holds with one premise about objects, that what the algebra of the mark makes one form is one object, and B01 nowhere in it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, K1 where what is one form is one object (Closet builder/667), 23 December 2026. Research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 K1_where_one_form_is_one_object, held_rings_where_one_form_is_one_object.
note: That premise is before the author and is not shown. On the tree its work was done by B01. B01 stays installed, and in the count until the Auditor and the author say otherwise. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheSentencesOfB06SaidOfObjectsTakenInAnyWayAndAContextOfHeldRingsForANotionOfObject
import Theorems.Thm_APFBuilder_K1_on_every_occupant_of_B06_in_held_rings_holds_for_any_notion_of_object_that_of_B01_gives_the_end_on_the_tree_again_and_the_form_of_the_rings_is_such_a_notion

set_option autoImplicit false

namespace APFBuilder.AnyObject

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.K1FromTheTable

open APFSib.HeldRingWorld (Rd)

open APFBuilder.K1Closed APFBuilder.K1Families APFSib.K1Experiments APFAuditor.Direct279 APFAuditor.List273 APFBuilder.K1Bound

open LawsOfForm APFBuilder.StatesAsForms

/-- A context whose states are drawn as held rings is held rings for any notion of object on which what is one form is one object. -/
theorem held_rings_where_one_form_is_one_object {X O : Type*} {n : ℕ} (ob : X → O) (D : Set (O → Bool)) (rings : X → Outs (n + 1))
    (knocks : ∀ r x, ∃ y, rings y = APFAuditor.Home275.one r (rings x))
    (asForm : ∀ x y, Algebra (formOf (rings x)) (formOf (rings y)) → ob x = ob y) : HeldRingsFor ob D rings where
  told x y e t _ := by rw [asForm x y (by rw [e]; exact AlgebraBy.refl _)]
  common x := by
    obtain ⟨y, hy⟩ := every_outputs_are_shown rings knocks x (cknock (rings x))
    exact ⟨y, hy, asForm y x (by rw [hy]; exact (all_knocked_once_the_form_is_drawn_otherwise_and_is_the_same _).1)⟩

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
  [∀ g, DecidableEq (Record g)]

/-- **K1 where what is one form is one object.** K1's end as it stood, with B01's object nowhere in it, and one premise about objects: `asForm`. -/
theorem K1_where_one_form_is_one_object
    {Obj : Context → Type*} (ob : (g : Context) → Raw g → Obj g) (each : ∀ g q, ∃ x, ob g x = q)
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g) (calibration : (g : Context) → R g → NNReal)
    (C : Context → NNReal) (D : (g : Context) → Set (Obj g → Bool))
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
    [DecidableEq (TaskOn (D o.1))] (n : ℕ) (rings : Raw o.1 → Outs (n + 1))
    (asForm : ∀ x y, Algebra (formOf (rings x)) (formOf (rings y)) → ob o.1 x = ob o.1 y)
    (knocks : ∀ r x, ∃ y, rings y = APFAuditor.Home275.one r (rings x))
    (out : Fin n × Bool → TaskOn (D o.1)) (s : Fin n × Bool → Bool)
    (listed : ∀ i x, rings x (0, false) = false → rings x (0, true) = false →
      (out i).1 (ob o.1 x) = xor (rings x (i.1.succ, i.2)) (s i))
    (tst : ∀ i, tested o.1 (out i)) (whole : CarriesAll (tested o.1) o.2)
    (keeps : HoldsKeep (partyScore (fun _ : ↥(keptByFragments keptFrag o.1 p.val.2) => epsilon o.1)
      (outKeeps (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) out
        (keptByFragments keptFrag o.1 p.val.2)))) :    let read := readOf (fun (t : TaskOn (D o.1)) q => t.1 q) out s
    let score := completedScore (fun (t : TaskOn (D o.1)) q => t.1 q) out s
      (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1)
      (keptByFragments keptFrag o.1 p.val.2) (epsilon o.1)
    let bill := fun r : {p // p ∈ protocols o.1} => (calibration o.1 (resource o.1 r.val) : ℝ)
    K1Holds score ∧
    -- the completed classes are the original objects, as far as anything in the context tells them apart
    (∀ q q', (prepClass score q = prepClass score q' ↔ ∀ t ∈ D o.1, t q = t q') ∧
      (testClass score q = testClass score q' ↔ ∀ t ∈ D o.1, t q = t q')) ∧
    (∀ v : Outs n, ∃ q, read q = v) ∧
    -- each score is the bill of a protocol that draws alone what the two objects have alike, less half of the bill of one
    -- that draws alone all the listed outputs
    (∀ e q, let A := (Finset.univ.filter fun i => (out i).1 e = (out i).1 q).image out
      (∃ r, DrawsExactly (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) (tested o.1) r A) ∧
      ∀ r r', DrawsExactly (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) (tested o.1) r A →
        DrawsExactly (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) (tested o.1) r'
          (Finset.univ.image out) → bill r ≤ C o.1 ∧ score e q = bill r - bill r' / 2) ∧
    ∃ c : ℝ, 0 < c ∧ c * (2 * n) ≤ C o.1 ∧ (o.2.carried = Finset.univ.image out → bill p = c * (2 * n)) ∧
      (∀ (T : Finset (Fin n × Bool)) r, DrawsExactly (keptByProtocol protocols keptFrag o.1) (sufficient o.1)
        (usesToRealize o.1) (tested o.1) r (T.image out) → bill r = c * T.card) ∧
      -- families side by side: one score, off their joint counts alone
      ∀ S, ReadsSideBySide score S →
      (∀ E P, S E P = joint c (oriented (E.map read)) (oriented (P.map read))) ∧ K1Holds S ∧
      ∀ P P', (prepClass S P = prepClass S P' ↔ ∀ i, oriented (P.map read) i = oriented (P'.map read) i) ∧
        (testClass S P = testClass S P' ↔ ∀ i, oriented (P.map read) i = oriented (P'.map read) i) :=
  K1_for_any_notion_of_object ob each step resource calibration C D protocols J actualJoint keptFrag sufficient usesToRealize tested epsilon h5 h6 h7 h8 o p h14 h9 n rings
    (held_rings_where_one_form_is_one_object (ob o.1) (D o.1) rings knocks asForm) knocks out s listed tst whole keeps

end APFBuilder.AnyObject
