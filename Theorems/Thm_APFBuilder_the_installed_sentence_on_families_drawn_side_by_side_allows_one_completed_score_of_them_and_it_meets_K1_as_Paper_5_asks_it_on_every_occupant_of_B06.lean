/-
name: APFBuilder_the_installed_sentence_on_families_drawn_side_by_side_allows_one_completed_score_of_them_and_it_meets_K1_as_Paper_5_asks_it_on_every_occupant_of_B06
title: The installed sentence on families drawn side by side allows one completed score of them, and it meets K1 as Paper 5 asks it on every occupant of B06
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 22 December 2026, on Auditor 278 and the author's word of 08:01 Pacific:
 "No, I want k1 discharged, let's finish this"; research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 The sentence: "A record of a family that keeps no record of its members reads the family's ways ... only through their oriented multiplicity:
 marks of one kind drawn side by side add, and a mark drawn beside its reverse leaves nothing."
 1. Said of a score of families in each role (a member by itself reads as it does; two families side by side add), it allows one score and no other:
    the members' scores added up.
 2. Let o be any occupant that B06 speaks of, and p any whole protocol that draws its family (sentences 1 to 4, 7 and 9). List any of its own
    distinctions. Take as completed alternatives the physical objects of its context (B01), drawn side by side with no record of which is which.
    The one score of them on the records that p keeps meets K1 as Paper 5 asks it. The bill is epsilon times those records, inside the capacity.
 3. That score reads a family, in either role, only through the oriented multiplicity of its ways.
 4. In the spaces built from the score, the class of two families side by side is the sum of their classes, on both sides, and a family's class is
    the sum of its members'.
note: Row 560 types the same two phrases of the sentence for the tally that K2 counts. That Paper 5's "existing disjoint coarse-graining operation" is this drawing side by side is a reading, before the author. P2, P5, B02 and record 250 are not used. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TheInstalledSentenceSaidOfAScoreOfFamiliesDrawnSideBySideTheWaysOfAReadingAndTheTallyOfAFamily
import Theorems.Thm_APFAuditor_K1_as_Paper_5_asks_it_on_the_original_records_of_any_occupant_of_B06_from_its_sentences_1_to_4_7_and_9_and_a_test_for_a_proposed_merge
import Definitions.Def_APFAuditor_AScoreOfListsOfClassesThatAddsInEachRole

set_option autoImplicit false

namespace APFBuilder.K1Families

open APFPaper5.K1 APFBuilder.K1Closed APFSib.K1OnRecords APFSib.K1OnNRings APFAuditor.Paid278 APFOriented

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFOccupant.AnyRings

open APFPaper1.Continuation APFPaper1.Source APFB06 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish

variable {Q : Type*} {n : ℕ}

/-- **5.** The sentence allows one score of families, and no other: the scores of their members added up. -/
theorem one_score (s : Q → Q → ℝ) : ∃! S : List Q → List Q → ℝ, ReadsSideBySide s S := by
  refine ⟨sumScore s, ⟨fun e p => by simp [sumScore], fun L L' M => by simp [sumScore], fun L M M' => ?_⟩, ?_⟩
  · simp [sumScore, List.sum_map_add]
  · intro S h
    have n1 : ∀ M, S [] M = 0 := fun M => by have := h.tests [] [] M; simp at this; exact this
    have n2 : ∀ L, S L [] = 0 := fun L => by have := h.preps L [] []; simp at this; exact this
    have one : ∀ e M, S [e] M = (M.map (s e)).sum := by
      intro e M
      induction M with
      | nil => simpa using n2 [e]
      | cons p M ih => have := h.preps [e] [p] M; simp only [List.singleton_append] at this; rw [this, h.member, ih]; simp
    funext L M
    induction L with
    | nil => simpa [sumScore] using n1 M
    | cons e L ih => have := h.tests [e] L M; simp only [List.singleton_append] at this; rw [this, one, ih]; simp [sumScore]

theorem seen_add {W : Type*} (mark : Fin n × Bool → W → Bool) (z u : Fin n → ℂ) :
    seen mark (z + u) = seen mark z + seen mark u := by
  funext a
  simp only [seen, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold outCoord
  split <;> simp [add_mul]

theorem seen_zero {W : Type*} (mark : Fin n × Bool → W → Bool) : seen mark (0 : Fin n → ℂ) = 0 := by
  have := seen_add mark (0 : Fin n → ℂ) 0
  simpa using this

theorem seen_sum {W : Type*} (mark : Fin n × Bool → W → Bool) (f : Q → Fin n → ℂ) (L : List Q) :
    (L.map fun q => seen mark (f q)).sum = seen mark (L.map f).sum := by
  induction L with
  | nil => simp [seen_zero]
  | cons q L ih => simp [ih, seen_add]

/-- The number of a reading, from the oriented multiplicity of its ways. -/
theorem phase_of_way (o : Outs n) (r : Fin n) :
    phases o r = ((omult oppN (wayRead o) (r, false, false) : ℤ) : ℂ) +
      ((omult oppN (wayRead o) (r, true, false) : ℤ) : ℂ) * Complex.I := by
  unfold phases omult oppN wayRead
  cases h : o (r, false) <;> cases k : o (r, true) <;> simp [ph]

theorem omult_add (c d : WayN n → ℤ) : omult oppN (c + d) = omult oppN c + omult oppN d := by
  funext v; simp [omult]; ring

theorem number_of_family (read : Q → Outs n) (L : List Q) (r : Fin n) :
    (L.map fun q => phases (read q)).sum r = ((omult oppN (tallyRead read L) (r, false, false) : ℤ) : ℂ) +
      ((omult oppN (tallyRead read L) (r, true, false) : ℤ) : ℂ) * Complex.I := by
  induction L with
  | nil => simp [tallyRead, omult]
  | cons q L ih =>
    have e : tallyRead read (q :: L) = wayRead (read q) + tallyRead read L := by simp [tallyRead]
    rw [e, omult_add]
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih, phase_of_way]
    push_cast; ring

theorem side_by_side_classes_add {s : Q → Q → ℝ} {S : List Q → List Q → ℝ} (h : ReadsSideBySide s S) (L L' : List Q) :
    prepClass S (L ++ L') = prepClass S L + prepClass S L' ∧ testClass S (L ++ L') = testClass S L + testClass S L' := by
  constructor
  · unfold prepClass
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq, LinearMap.mem_ker, map_sub, map_add]
    funext e
    simp [prepReads, Finsupp.linearCombination_single, h.preps]
  · unfold testClass
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq, LinearMap.mem_ker, map_sub, map_add]
    funext p
    simp [testReads, Finsupp.linearCombination_single, h.tests]

theorem a_familys_class_is_the_sum_of_its_members {s : Q → Q → ℝ} {S : List Q → List Q → ℝ} (h : ReadsSideBySide s S) :
    ∀ L : List Q, prepClass S L = (L.map fun q => prepClass S [q]).sum ∧ testClass S L = (L.map fun q => testClass S [q]).sum := by
  intro L
  induction L with
  | nil =>
    have a := side_by_side_classes_add h [] []
    simp only [List.append_nil] at a
    exact ⟨by simpa using a.1, by simpa using a.2⟩
  | cons q L ih =>
    have a := side_by_side_classes_add h [q] L
    simp only [List.singleton_append] at a
    exact ⟨by rw [a.1, ih.1]; simp, by rw [a.2, ih.2]; simp⟩

/-- **6. K1 on families drawn side by side.** Take the completed score of an occupant's own kept records, each at one positive
cost. There is one score of families that the installed sentence allows. It meets K1 as Paper 5 asks it. It reads a family,
in either role, only through the oriented multiplicity of its ways. In the spaces built from it the class of two families
side by side is the sum of their classes, and a family's class is the sum of its members'. -/
theorem K1_on_families {T Pr W : Type*} [DecidableEq T] (side : T → Q → Bool)
    (out : Fin n × Bool → T) (s : Fin n × Bool → Bool) (M : Pr → Set W) (A : Pr → Set W → T → Prop)
    (V : Pr → T → Set W → Prop) (K : Finset W) {eps : ℝ} (pos : 0 < eps) (S : List Q → List Q → ℝ)
    (h : ReadsSideBySide (completedScore side out s M A V K eps) S) :
    K1Holds S ∧
    (∀ L L' N, omult oppN (tallyRead (readOf side out s) L) = omult oppN (tallyRead (readOf side out s) L') →
      S L N = S L' N ∧ S N L = S N L') ∧
    (∀ L L', prepClass S (L ++ L') = prepClass S L + prepClass S L' ∧
      testClass S (L ++ L') = testClass S L + testClass S L') ∧
    ∀ L, prepClass S L = (L.map fun q => prepClass S [q]).sum ∧ testClass S L = (L.map fun q => testClass S [q]).sum := by
  classical
  let mk := partyMark (outKeeps M A V out K)
  let v : Q → (↥K) → ℝ := fun q => seen mk (phases (readOf side out s q))
  have base : ∀ e p, completedScore side out s M A V K eps e p = ∑ a, eps * (v e a * v p a) := fun e p => by
    show tableForm (atomTable (fun _ => eps) mk) _ _ = _
    rw [cross]; rfl
  obtain ⟨k1, ones, adds⟩ := families pos v
  have col : ReadsSideBySide (completedScore side out s M A V K eps) (collection eps v) :=
    ⟨fun e p => by rw [ones, base], fun L L' N => (adds L L' N).1, fun L N N' => (adds N N' L).2⟩
  have e : S = collection eps v := (one_score _).unique h col
  subst e
  refine ⟨k1, ?_, side_by_side_classes_add h, a_familys_class_is_the_sum_of_its_members h⟩
  · intro L L' N eq
    have num : (L.map fun q => phases (readOf side out s q)).sum = (L'.map fun q => phases (readOf side out s q)).sum := by
      funext r; rw [number_of_family, number_of_family, eq]
    have vs : (L.map v).sum = (L'.map v).sum := by
      show (L.map fun q => seen mk _).sum = (L'.map fun q => seen mk _).sum
      rw [seen_sum, seen_sum, num]
    simp only [collection, vs, and_self]

section Form

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
  [∀ g, DecidableEq (Record g)]

/-- **7. K1 on every occupant of B06.** Let `o` be any occupant that B06 speaks of and `p` any whole protocol that draws its
family (sentences 1 to 4, 7 and 9), and list any of its own distinctions, two for each ring. The completed alternatives are
the physical objects of its context (B01) drawn side by side, with no record kept of which is which. The installed sentence
allows one score of them on the records that `p` keeps, and that score meets K1 as Paper 5 asks it. -/
theorem K1_on_the_families_of_every_occupant_of_B06
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g) (calibration : (g : Context) → R g → NNReal)
    (C : Context → NNReal) (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) → Set {p // p ∈ protocols g})
    (actualJoint : Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      Task (Cont step resource calibration C g) (D g) → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
      Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
    (tested : (g : Context) → Task (Cont step resource calibration C g) (D g) → Prop) (epsilon : Context → ℝ)
    (h7 : Sentence7 resource calibration keptFrag epsilon)
    (o : Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)) (p : {p // p ∈ protocols o.1})
    (h14 : Sentences1To4 step resource calibration C D protocols J actualJoint o p)
    (h9 : Sentence9 step resource calibration C D protocols keptFrag sufficient usesToRealize tested o p)
    [DecidableEq (Task (Cont step resource calibration C o.1) (D o.1))] (n : ℕ)
    (out : Fin n × Bool → Task (Cont step resource calibration C o.1) (D o.1)) (s : Fin n × Bool → Bool)
    (members : ∀ i, out i ∈ o.2.carried) :
    let K := keptByFragments keptFrag o.1 p.val.2
    let one := completedScore (fun (t : Task (Cont step resource calibration C o.1) (D o.1)) q => t.1 q) out s
      (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) K (epsilon o.1)
    let read := readOf (fun (t : Task (Cont step resource calibration C o.1) (D o.1)) q => t.1 q) out s
    (∃ x y, Executes step p.val.2 x y) ∧ (calibration o.1 (resource o.1 p.val) : ℝ) = epsilon o.1 * K.card ∧
      epsilon o.1 * K.card ≤ (C o.1 : ℝ) ∧ K1Holds one ∧
      ∃! S : List (APFB01.PhysicalState (Cont step resource calibration C o.1)) →
          List (APFB01.PhysicalState (Cont step resource calibration C o.1)) → ℝ, ReadsSideBySide one S ∧
        K1Holds S ∧
        (∀ L L' N, omult oppN (tallyRead read L) = omult oppN (tallyRead read L') → S L N = S L' N ∧ S N L = S N L') ∧
        (∀ L L', prepClass S (L ++ L') = prepClass S L + prepClass S L' ∧
          testClass S (L ++ L') = testClass S L + testClass S L') ∧
        ∀ L, prepClass S L = (L.map fun q => prepClass S [q]).sum ∧ testClass S L = (L.map fun q => testClass S [q]).sum := by
  intro K one read
  obtain ⟨_, _, _, ex, bill, cap, k1⟩ := onOriginal step resource calibration C D protocols J actualJoint keptFrag
    sufficient usesToRealize tested epsilon h7 o p h14 h9 n out s members
  obtain ⟨S, h, u⟩ := one_score one
  exact ⟨ex, bill, cap, k1, S, ⟨h, K1_on_families _ out s _ _ _ K (h7 o.1).1 S h⟩, fun S' h' => u S' h'.1⟩

end Form

end APFBuilder.K1Families
