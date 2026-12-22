/-
name: APFBuilder_on_every_occupant_of_B06_in_held_rings_K1s_classes_are_the_original_objects_and_each_score_is_the_bill_of_a_protocol_that_draws_what_two_objects_have_alike
title: On every occupant of B06 in held rings K1's classes are the original objects, and each score is the bill of a protocol that draws what two objects have alike
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 22 December 2026, on Auditor 279 and the author's words of the day: 08:01 "No, I want k1 discharged,
 let's finish this", and 09:12 "is auditor correct that what is asked is a k1 requirement? Can we comply?"; research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1 to 3. A protocol that draws a part of the family alone keeps the records that the part needs and no others: k for each of its outputs.
 4, 5. Where a score is a positive multiple of the score of the readings, two objects are one completed preparation, and one completed test,
    exactly when they read alike. The one score of families side by side is read off their joint counts alone, and two families are one, in either
    role, exactly when their joint counts are the same.
 6. Let o be any occupant that B06 speaks of, and p any whole protocol that draws its family (sentences 1 to 9). Let its context be held rings, as
    in row 4051. Then, with the score that the records p keeps give:
    a. K1 holds as Paper 5 asks it.
    b. Two objects are one completed preparation, and one completed test, exactly when every distinction of the context reads them alike.
    c. The score of e with q is the bill of a protocol of the same context that draws alone just what e and q have alike, less half of the bill of
       one that draws alone all the listed outputs. Such protocols are there (B06, last sentence), whichever is taken the value is the same, and
       each is inside the capacity. Where the listed outputs are the whole family the second bill is p's own.
    d. Families drawn side by side have one score, off their joint counts alone; it meets K1; and they are one exactly when the counts are the same.
note: What 6 takes beyond row 4051 is B06's sentence 6. B02 is not used. It answers the check that Auditor 279 left for every occupant: the readings are bound to the original objects, the single value to paid protocols, and a merge to the joint counts. That each pair is also run is row 4129's. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFAuditor_the_merged_score_is_read_off_the_two_families_joint_counts_alone_and_at_single_members_it_is_the_completed_bill_less_half_of_the_whole
import Definitions.Def_APFAuditor_TheScoreOfTwoSetsOfNetCounts
import Theorems.Thm_APFAuditor_on_the_occupants_own_protocol_every_kept_record_has_an_output_as_party_so_its_whole_bill_is_exactly_two_n_k_epsilon

set_option autoImplicit false

namespace APFBuilder.K1Bound

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.K1FromTheTable

open APFSib.HeldRingWorld (Rd)

open APFBuilder.K1Closed APFBuilder.K1Families APFSib.K1Experiments APFAuditor.Direct279 APFAuditor.List273

section Accounting

variable {n : ℕ} {Dn Pr R : Type*} [DecidableEq Dn] {M : Pr → Set R} {A : Pr → Set R → Dn → Prop}
  {V : Pr → Dn → Set R → Prop} {test : Dn → Prop}

omit [DecidableEq Dn] in
theorem needs_mono {S T : Finset Dn} (h : S ⊆ T) : sourceNeeds M A V S ⊆ sourceNeeds M A V T :=
  fun _ ha p hp => ha p fun d hd => hp d (h hd)

omit [DecidableEq Dn] in
/-- **1. A protocol that draws a part alone keeps the records that the part needs, and no others** (B06: every record a
protocol keeps is the record of some tested family it draws). -/
theorem drawn_alone_it_keeps_what_it_needs (every : EveryRecordIsDrawn M A V test) {q : Pr} {S : Finset Dn}
    (hq : DrawsExactly M A V test q S) : M q = sourceNeeds M A V S := by
  ext a
  constructor
  · intro ha
    obtain ⟨T, _, tst, sv, need⟩ := every q a ha
    exact needs_mono (fun d hd => hq.2 d (tst d hd) (sv d hd)) need
  · exact fun ha => ha q hq.1

omit [DecidableEq Dn] in
theorem needed_by_nothing (every : EveryRecordIsDrawn M A V test) {q : Pr} (none : DrawsExactly M A V test q ∅) (a : R) :
    a ∉ sourceNeeds M A V ∅ := by
  intro h
  obtain ⟨T, ne, tst, sv, _⟩ := every q a (h q none.1)
  obtain ⟨d, hd⟩ := ne
  exact Finset.notMem_empty d (none.2 d (tst d hd) (sv d hd))

/-- **2.** Where no record has two outputs as party, a part needs a record exactly when one of its outputs is party to it. -/
theorem a_part_needs_its_outputs_records (every : EveryRecordIsDrawn M A V test) {q : Pr}
    (none : DrawsExactly M A V test q ∅) (out : Fin n × Bool → Dn) (K : Finset R)
    (disj : ∀ a o o', o ≠ o' → partyMark (outKeeps M A V out K) o a = true →
      partyMark (outKeeps M A V out K) o' a = true → False) (T : Finset (Fin n × Bool)) (a : ↥K) :
    a.val ∈ sourceNeeds M A V (T.image out) ↔ ∃ i ∈ T, partyMark (outKeeps M A V out K) i a = true := by
  constructor
  · induction T using Finset.induction_on with
    | empty => intro h; exact (needed_by_nothing every none _ (by simpa using h)).elim
    | @insert i T _ ih =>
      intro ht
      by_cases h : a.val ∈ sourceNeeds M A V (T.image out)
      · obtain ⟨j, hj, e⟩ := ih h
        exact ⟨j, Finset.mem_insert_of_mem hj, e⟩
      · exact ⟨i, Finset.mem_insert_self _ _, (party_iff _ _ _ _).2 ⟨T, ht, h⟩⟩
  · rintro ⟨i, hi, e⟩
    have thin : ∀ S : Finset (Fin n × Bool), a.val ∈ sourceNeeds M A V ((insert i S).image out) →
        a.val ∈ sourceNeeds M A V (({i} : Finset (Fin n × Bool)).image out) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro h; simpa using h
      | @insert j S _ ih =>
        intro h
        by_cases hj : j = i
        · subst hj; exact ih (by simpa using h)
        · by_cases h' : a.val ∈ sourceNeeds M A V ((insert i S).image out)
          · exact ih h'
          · refine (disj a i j (Ne.symm hj) e ((party_iff _ _ _ _).2 ⟨insert i S, ?_, h'⟩)).elim
            rwa [Finset.insert_comm]
    obtain ⟨S, h1, _⟩ := (party_iff _ _ _ _).1 e
    exact needs_mono (Finset.image_subset_image (Finset.singleton_subset_iff.2 hi)) (thin S h1)

/-- **3. So a part drawn alone keeps `k` records for each of its outputs.** -/
theorem a_part_drawn_alone_keeps_k_for_each (every : EveryRecordIsDrawn M A V test) {q₀ q : Pr}
    (none : DrawsExactly M A V test q₀ ∅) (out : Fin n × Bool → Dn) (K : Finset R)
    (hK : ∀ T : Finset (Fin n × Bool), sourceNeeds M A V (T.image out) ⊆ (↑K : Set R)) (k : ℕ)
    (disj : ∀ a o o', o ≠ o' → partyMark (outKeeps M A V out K) o a = true →
      partyMark (outKeeps M A V out K) o' a = true → False)
    (each : ∀ o, (Finset.univ.filter fun a => partyMark (outKeeps M A V out K) o a = true).card = k)
    (T : Finset (Fin n × Bool)) (hq : DrawsExactly M A V test q (T.image out)) (L : Finset R)
    (hL : (↑L : Set R) = M q) : L.card = k * T.card := by
  classical
  have key : ∀ a, a ∈ L ↔ a ∈ sourceNeeds M A V (T.image out) := fun a => by
    rw [← drawn_alone_it_keeps_what_it_needs every hq, ← hL]; rfl
  have e : L = (T.biUnion fun i => Finset.univ.filter fun a : ↥K => partyMark (outKeeps M A V out K) i a = true).map
      (Function.Embedding.subtype _) := by
    ext a
    rw [key]
    constructor
    · intro h
      obtain ⟨i, hi, m⟩ := (a_part_needs_its_outputs_records every none out K disj T ⟨a, hK T h⟩).1 h
      exact Finset.mem_map.2 ⟨⟨a, hK T h⟩, Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨Finset.mem_univ _, m⟩⟩, rfl⟩
    · intro h
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 h
      obtain ⟨i, hi, m⟩ := Finset.mem_biUnion.1 hb
      exact (a_part_needs_its_outputs_records every none out K disj T b).2 ⟨i, hi, (Finset.mem_filter.1 m).2⟩
  rw [e, Finset.card_map, Finset.card_biUnion (fun o _ o' _ hne => Finset.disjoint_left.2 fun a h1 h2 =>
    disj a o o' hne (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2)]
  simp only [each, Finset.sum_const, smul_eq_mul]
  ring

end Accounting

section Classes

variable {Q : Type*}

theorem same_class_exactly_when_every_test_scores_alike (s : Q → Q → ℝ) (q q' : Q) :
    (prepClass s q = prepClass s q' ↔ ∀ e, s e q = s e q') ∧ (testClass s q = testClass s q' ↔ ∀ p, s q p = s q' p) := by
  constructor
  · unfold prepClass
    rw [Submodule.Quotient.eq, LinearMap.mem_ker, map_sub, sub_eq_zero]
    simp only [prepReads, Finsupp.linearCombination_single, one_smul]
    exact ⟨fun h e => congrFun h e, fun h => funext h⟩
  · unfold testClass
    rw [Submodule.Quotient.eq, LinearMap.mem_ker, map_sub, sub_eq_zero]
    simp only [testReads, Finsupp.linearCombination_single, one_smul]
    exact ⟨fun h e => congrFun h e, fun h => funext h⟩

variable {n : ℕ}

theorem alike_everywhere_iff (a b : Outs n) : alike a b = 2 * n ↔ a = b := by
  have c : (Finset.univ : Finset (Fin n × Bool)).card = 2 * n := by simp [mul_comm]
  unfold alike
  rw [← c, Finset.card_filter_eq_iff]
  exact ⟨fun h => funext fun i => h i (Finset.mem_univ i), fun h i _ => congrFun h i⟩

/-- **4.** Where a score is `c` times the score of the readings, `c` above nought, two objects are one completed
preparation, and one completed test, exactly when they read alike. -/
theorem one_class_exactly_when_they_read_alike (rd : Q → Outs n) (s : Q → Q → ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ e q, s e q = c * score (phases (rd e)) (phases (rd q))) (q q' : Q) :
    (prepClass s q = prepClass s q' ↔ rd q = rd q') ∧ (testClass s q = testClass s q' ↔ rd q = rd q') := by
  have sym : ∀ a b : Outs n, alike a b = alike b a := fun a b => by unfold alike; simp only [eq_comm]
  have v : ∀ e q, s e q = c * ((alike (rd e) (rd q) : ℝ) - n) := fun e q => by rw [h, the_score_counts_what_is_read_alike]
  have self : ∀ a : Outs n, alike a a = 2 * n := fun a => (alike_everywhere_iff a a).2 rfl
  have go : c * ((alike (rd q) (rd q) : ℝ) - n) = c * ((alike (rd q) (rd q') : ℝ) - n) → rd q = rd q' := fun e => by
    have e' := mul_left_cancel₀ hc.ne' e
    rw [self] at e'
    exact (alike_everywhere_iff _ _).1 (by have : ((2 * n : ℕ) : ℝ) = alike (rd q) (rd q') := by linarith
                                           exact_mod_cast this.symm)
  obtain ⟨a, b⟩ := same_class_exactly_when_every_test_scores_alike s q q'
  refine ⟨a.trans ⟨fun k => go (by rw [← v, ← v]; exact k q), fun k e => by rw [h, h, k]⟩,
    b.trans ⟨fun k => go (by rw [sym (rd q) (rd q'), ← v, ← v]; exact k q), fun k e => by rw [h, h, k]⟩⟩

/-- **5. The one score of families is a reading of their joint counts alone.** Where a score is `c` times the score of the
readings, `c` above nought, and every full reading is met: the one score of families that the installed sentence allows
is `c / 2` times the sum, over the outputs, of the two net counts multiplied; it meets K1; and two families are one, as
preparations or as tests, exactly when their net counts are the same. -/
theorem families_are_their_joint_counts (rd : Q → Outs n) (met : ∀ v, ∃ q, rd q = v) (s : Q → Q → ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ e q, s e q = c * score (phases (rd e)) (phases (rd q))) (S : List Q → List Q → ℝ) (hS : ReadsSideBySide s S) :
    (∀ E P, S E P = joint c (oriented (E.map rd)) (oriented (P.map rd))) ∧ K1Holds S ∧
      ∀ P P', (prepClass S P = prepClass S P' ↔ ∀ i, oriented (P.map rd) i = oriented (P'.map rd) i) ∧
        (testClass S P = testClass S P' ↔ ∀ i, oriented (P.map rd) i = oriented (P'.map rd) i) := by
  have j : ReadsSideBySide s fun E P => joint c (oriented (E.map rd)) (oriented (P.map rd)) := by
    refine ⟨fun e p => ?_, fun L L' M => ?_, fun L M M' => ?_⟩
    · simp only [List.map_singleton]; rw [single, h]
    · simp [joint, oriented, add_mul, mul_add, Finset.sum_add_distrib]
    · simp [joint, oriented, mul_add, Finset.sum_add_distrib]
  have e : S = fun E P => joint c (oriented (E.map rd)) (oriented (P.map rd)) := (one_score s).unique hS j
  have comm : ∀ t u : Rd n → ℤ, joint c t u = joint c u t := fun t u => by
    unfold joint; exact Finset.sum_congr rfl fun i _ => by ring
  have sep : ∀ t u : Rd n → ℤ, (∀ q, joint c (oriented ([q].map rd)) t = joint c (oriented ([q].map rd)) u) → ∀ i, t i = u i := by
    intro t u k
    obtain ⟨q, hq⟩ := met fun i => decide (0 ≤ t i - u i)
    have k' := k q
    have z : ∑ i, c / 2 * |((t i - u i : ℤ) : ℝ)| = 0 := by
      have : ∑ i, c / 2 * |((t i - u i : ℤ) : ℝ)| = joint c (oriented ([q].map rd)) t - joint c (oriented ([q].map rd)) u := by
        unfold joint
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have o : oriented ([q].map rd) i = if 0 ≤ t i - u i then 1 else -1 := by
          simp [oriented, hq]
        rw [o]
        by_cases p : 0 ≤ t i - u i
        · rw [if_pos p, abs_of_nonneg (by exact_mod_cast p)]; push_cast; ring
        · rw [if_neg p, abs_of_neg (by exact_mod_cast (not_le.1 p))]; push_cast; ring
      rw [this, k', sub_self]
    intro i
    have w := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (half_pos hc).le (abs_nonneg _)).1 z i (Finset.mem_univ i)
    have : ((t i - u i : ℤ) : ℝ) = 0 := abs_eq_zero.1 ((mul_eq_zero.1 w).resolve_left (half_pos hc).ne')
    have : t i - u i = 0 := by exact_mod_cast this
    omega
  subst e
  refine ⟨fun _ _ => rfl, (reduced c hc fun L : List Q => oriented (L.map rd)).1, fun P P' => ?_⟩
  obtain ⟨a, b⟩ := same_class_exactly_when_every_test_scores_alike
    (fun E P => joint c (oriented (E.map rd)) (oriented (P.map rd))) P P'
  refine ⟨a.trans ⟨fun k => sep _ _ fun q => k [q], fun k E => ?_⟩, b.trans ⟨fun k => sep _ _ fun q => ?_, fun k E => ?_⟩⟩
  · rw [show oriented (P.map rd) = oriented (P'.map rd) from funext k]
  · rw [comm, k [q], comm]
  · show joint c (oriented (P.map rd)) _ = joint c (oriented (P'.map rd)) _
    rw [show oriented (P.map rd) = oriented (P'.map rd) from funext k]

end Classes

section Form

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
  [∀ g, DecidableEq (Record g)]

/-- **6. K1 bound to the original objects, on every occupant of B06 whose context is held rings.** Let `o` be any occupant
that B06 speaks of and `p` any whole protocol that draws its family (sentences 1 to 9). Its context is held rings (P5),
the state after the common knock is the same object (B01), one ring's knock leads to a state, each output is listed by one
of its sides and the holds keep the table (P2), and the occupant leaves none of its distinctions out (record 250). -/
theorem K1_bound_to_the_original_objects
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
    (h5 : Sentence5 step resource calibration C D protocols keptFrag sufficient usesToRealize)
    (h6 : Sentence6 step resource calibration C D protocols keptFrag sufficient usesToRealize tested)
    (h7 : Sentence7 resource calibration keptFrag epsilon)
    (h8 : Sentence8 step resource calibration C D protocols keptFrag sufficient usesToRealize tested)
    (o : Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)) (p : {p // p ∈ protocols o.1})
    (h14 : Sentences1To4 step resource calibration C D protocols J actualJoint o p)
    (h9 : Sentence9 step resource calibration C D protocols keptFrag sufficient usesToRealize tested o p)
    [DecidableEq (Task (Cont step resource calibration C o.1) (D o.1))] (n : ℕ) (rings : Raw o.1 → Outs (n + 1))
    (held : IsHeldRings (Cont step resource calibration C o.1) (D o.1) rings)
    (knocks : ∀ r x, ∃ y, rings y = APFAuditor.Home275.one r (rings x))
    (out : Fin n × Bool → Task (Cont step resource calibration C o.1) (D o.1)) (s : Fin n × Bool → Bool)
    (listed : ∀ i x, rings x (0, false) = false → rings x (0, true) = false →
      (out i).1 (APFB01.physicalClass _ x) = xor (rings x (i.1.succ, i.2)) (s i))
    (tst : ∀ i, tested o.1 (out i)) (whole : IsEverything (tested o.1) o.2)
    (keeps : HoldsKeep (partyScore (fun _ : ↥(keptByFragments keptFrag o.1 p.val.2) => epsilon o.1)
      (outKeeps (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) out
        (keptByFragments keptFrag o.1 p.val.2)))) :
    let read := readOf (fun (t : Task (Cont step resource calibration C o.1) (D o.1)) q => t.1 q) out s
    let score := completedScore (fun (t : Task (Cont step resource calibration C o.1) (D o.1)) q => t.1 q) out s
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
        (testClass S P = testClass S P' ↔ ∀ i, oriented (P.map read) i = oriented (P'.map read) i) := by
  classical
  intro read score bill
  obtain ⟨q₀, none⟩ := h8 o.1
  obtain ⟨pos, pays⟩ := h7 o.1
  have mem : ∀ i, out i ∈ o.2.carried := fun i => whole _ (tst i)
  have hK : ∀ T : Finset (Fin n × Bool), sourceNeeds (keptByProtocol protocols keptFrag o.1) (sufficient o.1)
      (usesToRealize o.1) (T.image out) ⊆ (↑(keptByFragments keptFrag o.1 p.val.2) : Set (Record o.1)) := fun T =>
    Auditor249.cover h9.1.1 out mem T
  have own : ∀ i, ∃ a, partyMark (outKeeps (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1)
      out (keptByFragments keptFrag o.1 p.val.2)) i a = true := fun i => by
    obtain ⟨a, h1, h0⟩ := each_output_needs_a_record_of_its_own (h5 o.1) none (out i) (tst i)
    exact ⟨⟨a, Finset.mem_coe.1 (hK {i} (by simpa using h1))⟩, (party_iff _ _ _ _).2 ⟨∅, by simpa using h1, by simpa using h0⟩⟩
  obtain ⟨k, hk, disj, each, form⟩ := the_table_on_records_is_the_score_of_the_rings (epsilon o.1) pos _ own keeps
  have hc : 0 < epsilon o.1 * (k : ℝ) := mul_pos pos (by exact_mod_cast hk)
  have sc : ∀ e q, score e q = epsilon o.1 * k * APFSib.K1OnNRings.score (phases (read e)) (phases (read q)) :=
    fun e q => form _ _
  have cost : ∀ (T : Finset (Fin n × Bool)) r, DrawsExactly (keptByProtocol protocols keptFrag o.1) (sufficient o.1)
      (usesToRealize o.1) (tested o.1) r (T.image out) → bill r = epsilon o.1 * k * T.card := fun T r hr => by
    show (calibration o.1 (resource o.1 r.val) : ℝ) = _
    rw [pays r.val, a_part_drawn_alone_keeps_k_for_each (h6 o.1) none out _ hK k disj each T hr
      (keptByFragments keptFrag o.1 r.val.2) rfl]
    push_cast; ring
  have two : ((Finset.univ : Finset (Fin n × Bool)).card : ℝ) = 2 * n := by simp [mul_comm]
  have part : ∀ T : Finset (Fin n × Bool), T.image out ⊆ o.2.carried := fun T t ht => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ht; exact mem i
  have adm : bill p ≤ C o.1 := by obtain ⟨_, _, _, _, x, _, a⟩ := h14; exact_mod_cast a
  have cap : epsilon o.1 * k * (2 * n) ≤ C o.1 := by
    obtain ⟨r, hr⟩ := h9.2 _ (part Finset.univ)
    refine le_trans ?_ adm
    rw [← two, ← cost Finset.univ r hr]
    show (calibration o.1 (resource o.1 r.val) : ℝ) ≤ calibration o.1 (resource o.1 p.val)
    rw [pays r.val, pays p.val]
    refine mul_le_mul_of_nonneg_left ?_ pos.le
    have sub : keptByFragments keptFrag o.1 r.val.2 ⊆ keptByFragments keptFrag o.1 p.val.2 := fun a ha => by
      have := drawn_alone_it_keeps_what_it_needs (h6 o.1) hr
      have ha' : a ∈ keptByProtocol protocols keptFrag o.1 r := ha
      rw [this] at ha'
      exact hK Finset.univ ha'
    exact_mod_cast Finset.card_le_card sub
  have wholeBill : o.2.carried = Finset.univ.image out → bill p = epsilon o.1 * k * (2 * n) := fun e => by
    rw [← two]; exact cost Finset.univ p (by rw [← e]; exact h9.1)
  have rd : ∀ i x, (out i).1 (APFB01.physicalClass _ x) = xor (readAgainst (rings x) i) (s i) := fun i x =>
    a_listed_output_is_the_output_read_against_one_ring held _ i (s i) (listed i) x
  have back : ∀ x, read (APFB01.physicalClass _ x) = readAgainst (rings x) := fun x => funext fun i => by
    show xor ((out i).1 (APFB01.physicalClass _ x)) (s i) = _
    rw [rd, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have met : ∀ v : Outs n, ∃ q, read q = v := fun v => by
    obtain ⟨x₀, _⟩ := Quot.exists_rep o.2.carrier
    obtain ⟨u, hu⟩ := some_outputs_read_as_given v
    obtain ⟨y, hy⟩ := every_outputs_are_shown rings knocks x₀ u
    exact ⟨APFB01.physicalClass _ y, by rw [back, hy, hu]⟩
  have tells : ∀ q q', (read q = read q' ↔ ∀ t ∈ D o.1, t q = t q') := fun q q' => by
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    obtain ⟨x', rfl⟩ := Quot.exists_rep q'
    constructor
    · intro h t ht
      refine every_distinction_is_read_off_the_rings_against_one held x x' ?_ t ht
      rw [← back, ← back]; exact h
    · intro h
      exact funext fun i => congrArg (fun b => xor b (s i)) (h (out i).1 (out i).2)
  refine ⟨APFAuditor.Paid278.exact612 _ _ _ _ _ _ _ pos, fun q q' => ?_, met,
    fun e q => ⟨h9.2 _ (part _), fun r r' hr hr' => ?_⟩, epsilon o.1 * k, hc, cap, wholeBill, cost, fun S hS => families_are_their_joint_counts read met score hc sc S hS⟩
  · obtain ⟨a, b⟩ := one_class_exactly_when_they_read_alike read score hc sc q q'
    exact ⟨a.trans (tells q q'), b.trans (tells q q')⟩
  · have b := cost _ r hr
    have b' := cost _ r' hr'
    rw [two] at b'
    have le : ((Finset.univ.filter fun i => (out i).1 e = (out i).1 q).card : ℝ) ≤ 2 * n := by
      rw [← two]; exact_mod_cast Finset.card_filter_le _ _
    refine ⟨?_, ?_⟩
    · rw [b]
      exact (mul_le_mul_of_nonneg_left le hc.le).trans cap
    · rw [b, b']
      rw [on_any_occupant_the_score_counts_its_distinctions (fun (t : Task (Cont step resource calibration C o.1) (D o.1)) q => t.1 q)
        out s score (epsilon o.1 * k) sc e q]
      ring

end Form

end APFBuilder.K1Bound
