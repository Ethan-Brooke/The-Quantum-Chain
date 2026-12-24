/-
name: APFBuilder_With_the_added_up_score_K1_holds_on_every_occupant_of_B06_in_held_rings_said_of_the_forms_the_rings_draw_and_families_are_told_by_their_joint_counts
title: With the added up score K1 holds on every occupant of B06 in held rings said of the forms the rings draw and families are told by their joint counts
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Results of Sib and the builder already on the tree, said again with a family scored by its members own scores added up (record 276, Auditor 316; after Sibs trial of 23 December and builder/673), 23 December 2026. No landed file is changed. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 families_are_their_joint_counts, K1_for_any_notion_of_object, K1_where_one_form_is_one_object, K1_of_the_forms.
note: A familys score is its members own scores added up (record 276, a disclosed reading on the fixed fragment). It is the older score, number for number. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFBuilder_on_every_occupant_of_B06_in_held_rings_K1s_classes_are_the_original_objects_and_each_score_is_the_bill_of_a_protocol_that_draws_what_two_objects_have_alike
import Theorems.Thm_APFBuilder_K1_on_every_occupant_of_B06_in_held_rings_holds_for_any_notion_of_object_that_of_B01_gives_the_end_on_the_tree_again_and_the_form_of_the_rings_is_such_a_notion
import Theorems.Thm_APFBuilder_K1_on_every_occupant_of_B06_in_held_rings_holds_with_one_premise_about_objects_that_what_the_algebra_of_the_mark_makes_one_form_is_one_object_and_B01_nowhere_in_it
import Theorems.Thm_APFBuilder_K1_on_every_occupant_of_B06_in_held_rings_said_of_the_forms_the_rings_draw_holds_with_no_premise_about_objects_two_states_being_one_object_just_when_their_forms_are_one

set_option autoImplicit false

section

namespace APFBuilder.AddedUp

open APFBuilder.K1Bound

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.K1FromTheTable

open APFSib.HeldRingWorld (Rd)

open APFBuilder.K1Closed APFBuilder.K1Families APFSib.K1Experiments APFAuditor.Direct279 APFAuditor.List273

section Classes

variable {Q : Type*}

variable {n : ℕ}

/-- **5. The members' scores added up are a reading of the joint counts alone.** Where a score is `c` times the score of the
readings, `c` above nought, and every full reading is met: the members' scores
added up are `c / 2` times the sum, over the outputs, of the two net counts multiplied; so scored, families meet K1; and two families are one, as
preparations or as tests, exactly when their net counts are the same. -/
theorem families_are_their_joint_counts (rd : Q → Outs n) (met : ∀ v, ∃ q, rd q = v) (s : Q → Q → ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ e q, s e q = c * score (phases (rd e)) (phases (rd q))) :
    let S := sumScore s
    (∀ E P, S E P = joint c (oriented (E.map rd)) (oriented (P.map rd))) ∧ K1Holds S ∧
      ∀ P P', (prepClass S P = prepClass S P' ↔ ∀ i, oriented (P.map rd) i = oriented (P'.map rd) i) ∧
        (testClass S P = testClass S P' ↔ ∀ i, oriented (P.map rd) i = oriented (P'.map rd) i) := by
  intro S
  have j1 : ∀ e p, joint c (oriented ([e].map rd)) (oriented ([p].map rd)) = s e p := fun e p => by
    simp only [List.map_singleton]; rw [single, h]
  have j2 : ∀ L L' M : List Q, joint c (oriented ((L ++ L').map rd)) (oriented (M.map rd)) =
      joint c (oriented (L.map rd)) (oriented (M.map rd)) + joint c (oriented (L'.map rd)) (oriented (M.map rd)) := fun L L' M => by
    simp [joint, oriented, add_mul, mul_add, Finset.sum_add_distrib]
  have j3 : ∀ L M M' : List Q, joint c (oriented (L.map rd)) (oriented ((M ++ M').map rd)) =
      joint c (oriented (L.map rd)) (oriented (M.map rd)) + joint c (oriented (L.map rd)) (oriented (M'.map rd)) := fun L M M' => by
    simp [joint, oriented, mul_add, Finset.sum_add_distrib]
  have row : ∀ (e : Q) (P : List Q), (P.map (s e)).sum = joint c (oriented ([e].map rd)) (oriented (P.map rd)) := fun e P => by
    induction P with
    | nil => simp [joint, oriented]
    | cons p P ih => rw [List.map_cons, List.sum_cons, ih, ← j1, ← j3, List.singleton_append]
  -- that the members' scores added up are the net counts multiplied is proved, not supposed
  have e : S = fun E P => joint c (oriented (E.map rd)) (oriented (P.map rd)) := by
    funext E P
    show ((E.map fun e => (P.map (s e)).sum).sum : ℝ) = _
    induction E with
    | nil => simp [joint, oriented]
    | cons e E ih => rw [List.map_cons, List.sum_cons, ih, ← List.singleton_append, j2, ← row]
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
  rw [e]
  refine ⟨fun _ _ => rfl, (reduced c hc fun L : List Q => oriented (L.map rd)).1, fun P P' => ?_⟩
  obtain ⟨a, b⟩ := same_class_exactly_when_every_test_scores_alike
    (fun E P => joint c (oriented (E.map rd)) (oriented (P.map rd))) P P'
  refine ⟨a.trans ⟨fun k => sep _ _ fun q => k [q], fun k E => ?_⟩, b.trans ⟨fun k => sep _ _ fun q => ?_, fun k E => ?_⟩⟩
  · rw [show oriented (P.map rd) = oriented (P'.map rd) from funext k]
  · rw [comm, k [q], comm]
  · show joint c (oriented (P.map rd)) _ = joint c (oriented (P'.map rd)) _
    rw [show oriented (P.map rd) = oriented (P'.map rd) from funext k]

end Classes

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFBuilder.AnyObject

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.K1FromTheTable

open APFSib.HeldRingWorld (Rd)

open APFBuilder.K1Closed APFBuilder.K1Families APFSib.K1Experiments APFAuditor.Direct279 APFAuditor.List273 APFBuilder.K1Bound

section Form

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
  [∀ g, DecidableEq (Record g)]

/-- **K1 for any notion of object.** Say in any way at all when two states are one object: by any map `ob` that gives each state its object, each object being some
state's. B06 is then said of those objects (sentences 1 to 9). Let `o` be any occupant so spoken of, and `p` any whole protocol that draws its family. Its context is
held rings, and all of them knocked once is the same object; one ring's knock leads to a state, each output is listed by one of its sides, the holds keep the table, and
the occupant leaves none of its distinctions out. The rest is K1's end as it stood, with B01's object nowhere in it. -/
theorem K1_for_any_notion_of_object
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
    (held : HeldRingsFor (ob o.1) (D o.1) rings)
    (knocks : ∀ r x, ∃ y, rings y = APFAuditor.Home275.one r (rings x))
    (out : Fin n × Bool → TaskOn (D o.1)) (s : Fin n × Bool → Bool)
    (listed : ∀ i x, rings x (0, false) = false → rings x (0, true) = false →
      (out i).1 (ob o.1 x) = xor (rings x (i.1.succ, i.2)) (s i))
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
      -- families side by side: the members' scores added up; that it goes by their joint counts alone is proved
      let S := sumScore score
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
  obtain ⟨k, hk, disj, eachK, form⟩ := the_table_on_records_is_the_score_of_the_rings (epsilon o.1) pos _ own keeps
  have hc : 0 < epsilon o.1 * (k : ℝ) := mul_pos pos (by exact_mod_cast hk)
  have sc : ∀ e q, score e q = epsilon o.1 * k * APFSib.K1OnNRings.score (phases (read e)) (phases (read q)) :=
    fun e q => form _ _
  have cost : ∀ (T : Finset (Fin n × Bool)) r, DrawsExactly (keptByProtocol protocols keptFrag o.1) (sufficient o.1)
      (usesToRealize o.1) (tested o.1) r (T.image out) → bill r = epsilon o.1 * k * T.card := fun T r hr => by
    show (calibration o.1 (resource o.1 r.val) : ℝ) = _
    rw [pays r.val, a_part_drawn_alone_keeps_k_for_each (h6 o.1) none out _ hK k disj eachK T hr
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
  have rd : ∀ i x, (out i).1 (ob o.1 x) = xor (readAgainst (rings x) i) (s i) := fun i x =>
    a_listed_output_is_the_output_read_against_one_ring held _ i (s i) (listed i) x
  have back : ∀ x, read (ob o.1 x) = readAgainst (rings x) := fun x => funext fun i => by
    show xor ((out i).1 (ob o.1 x)) (s i) = _
    rw [rd, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have met : ∀ v : Outs n, ∃ q, read q = v := fun v => by
    obtain ⟨x₀, _⟩ := each _ o.2.carrier
    obtain ⟨u, hu⟩ := some_outputs_read_as_given v
    obtain ⟨y, hy⟩ := every_outputs_are_shown rings knocks x₀ u
    exact ⟨ob o.1 y, by rw [back, hy, hu]⟩
  have tells : ∀ q q', (read q = read q' ↔ ∀ t ∈ D o.1, t q = t q') := fun q q' => by
    obtain ⟨x, rfl⟩ := each _ q
    obtain ⟨x', rfl⟩ := each _ q'
    constructor
    · intro h t ht
      refine every_distinction_is_read_off_the_rings_against_one held x x' ?_ t ht
      rw [← back, ← back]; exact h
    · intro h
      exact funext fun i => congrArg (fun b => xor b (s i)) (h (out i).1 (out i).2)
  refine ⟨APFAuditor.Paid278.exact612 _ _ _ _ _ _ _ pos, fun q q' => ?_, met,
    fun e q => ⟨h9.2 _ (part _), fun r r' hr hr' => ?_⟩, epsilon o.1 * k, hc, cap, wholeBill, cost, families_are_their_joint_counts read met score hc sc⟩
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
      rw [on_any_occupant_the_score_counts_its_distinctions (fun (t : TaskOn (D o.1)) q => t.1 q)
        out s score (epsilon o.1 * k) sc e q]
      ring

end Form

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFBuilder.AnyObject

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.K1FromTheTable

open APFSib.HeldRingWorld (Rd)

open APFBuilder.K1Closed APFBuilder.K1Families APFSib.K1Experiments APFAuditor.Direct279 APFAuditor.List273 APFBuilder.K1Bound

open LawsOfForm APFBuilder.StatesAsForms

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
      -- families side by side: the members' scores added up; that it goes by their joint counts alone is proved
      let S := sumScore score
      (∀ E P, S E P = joint c (oriented (E.map read)) (oriented (P.map read))) ∧ K1Holds S ∧
      ∀ P P', (prepClass S P = prepClass S P' ↔ ∀ i, oriented (P.map read) i = oriented (P'.map read) i) ∧
        (testClass S P = testClass S P' ↔ ∀ i, oriented (P.map read) i = oriented (P'.map read) i) :=
  K1_for_any_notion_of_object ob each step resource calibration C D protocols J actualJoint keptFrag sufficient usesToRealize tested epsilon h5 h6 h7 h8 o p h14 h9 n rings
    (held_rings_where_one_form_is_one_object (ob o.1) (D o.1) rings knocks asForm) knocks out s listed tst whole keeps

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFBuilder.OfTheForms

open APFBuilder.AnyObject

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.K1FromTheTable

open APFSib.HeldRingWorld (Rd)

open APFBuilder.K1Closed APFBuilder.K1Families APFSib.K1Experiments APFAuditor.Direct279 APFAuditor.List273 APFBuilder.K1Bound

open LawsOfForm APFBuilder.StatesAsForms

variable {X : Type*} {N : ℕ}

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
      -- families side by side: the members' scores added up; that it goes by their joint counts alone is proved
      let S := sumScore score
      (∀ E P, S E P = joint c (oriented (E.map read)) (oriented (P.map read))) ∧ K1Holds S ∧
      ∀ P P', (prepClass S P = prepClass S P' ↔ ∀ i, oriented (P.map read) i = oriented (P'.map read) i) ∧
        (testClass S P = testClass S P' ↔ ∀ i, oriented (P.map read) i = oriented (P'.map read) i) :=
  K1_where_one_form_is_one_object (fun g => drawn (view g)) (fun g => every_object_is_drawn (view g)) step resource calibration C D protocols J actualJoint keptFrag sufficient
    usesToRealize tested epsilon h5 h6 h7 h8 o p h14 h9 (size o.1) (view o.1) (fun x y h => (same_object_exactly_when_one_form (view o.1) x y).2 h) knocks out s listed tst whole keeps

end APFBuilder.AddedUp

end
