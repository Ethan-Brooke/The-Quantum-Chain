/-
name: APFBuilder_K1_on_every_occupant_of_B06_in_held_rings_holds_for_any_notion_of_object_that_of_B01_gives_the_end_on_the_tree_again_and_the_form_of_the_rings_is_such_a_notion
title: K1 on every occupant of B06 in held rings holds for any notion of object, that of B01 gives the end on the tree again, and the form of the rings is such a notion
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, B01 for merged families, for K1 and for K3 (Closet builder/667), 23 December 2026. Research, carried under record 196. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. K1_for_any_notion_of_object, with sentences 1 to 9 of B06 said of the objects so taken.
 2. K1_again: the end of the tree, word for word.
 3. the_calculuss_notion_is_one, one_such_object_exactly_when_their_forms_are_one.
 after_any_common_knocks, every_distinction_is_read_off_the_rings_against_one, a_listed_output_is_the_output_read_against_one_ring: for these.
note: That all rings knocked once is the same object is supposed of the notion. B01 stays installed, and in the count until the Auditor and the author say otherwise. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheSentencesOfB06SaidOfObjectsTakenInAnyWayAndAContextOfHeldRingsForANotionOfObject

set_option autoImplicit false

namespace APFBuilder.AnyObject

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.K1FromTheTable

open APFSib.HeldRingWorld (Rd)

open APFBuilder.K1Closed APFBuilder.K1Families APFSib.K1Experiments APFAuditor.Direct279 APFAuditor.List273 APFBuilder.K1Bound

section Rings

variable {X O : Type*} {ob : X → O} {D : Set (O → Bool)} {N n : ℕ}

/-- After any number of common knocks there is a state that is the same object. -/
theorem after_any_common_knocks {rings : X → Outs N} (h : HeldRingsFor ob D rings) (x : X) (m : ℕ) :
    ∃ y, rings y = cknock^[m] (rings x) ∧ ob y = ob x := by
  induction m with
  | zero => exact ⟨x, rfl, rfl⟩
  | succ m ih =>
      obtain ⟨y, h1, h2⟩ := ih
      obtain ⟨z, h3, h4⟩ := h.common y
      exact ⟨z, by rw [h3, h1, Function.iterate_succ_apply'], h4.trans h2⟩

/-- **1. Everything a context of held rings distinguishes is a reading of its rings against one of them.** Two states
whose rings read alike against ring 0 are alike to every distinction of the context. -/
theorem every_distinction_is_read_off_the_rings_against_one {rings : X → Outs (n + 1)} (h : HeldRingsFor ob D rings)
    (x x' : X) (e : readAgainst (rings x) = readAgainst (rings x')) (t) (ht : t ∈ D) :
    t (ob x) = t (ob x') := by
  obtain ⟨m, a0, a1⟩ := some_common_knocks_bring_a_ring_to_its_first_state (rings x)
  obtain ⟨m', b0, b1⟩ := some_common_knocks_bring_a_ring_to_its_first_state (rings x')
  obtain ⟨y, hy, cy⟩ := after_any_common_knocks h x m
  obtain ⟨y', hy', cy'⟩ := after_any_common_knocks h x' m'
  have same : rings y = rings y' := by
    rw [hy, hy']
    funext p
    obtain ⟨r, b⟩ := p
    refine Fin.cases ?_ (fun r => ?_) r
    · cases b
      · rw [a0, b0]
      · rw [a1, b1]
    · have u := (read_against_one_more_ring_the_common_knock_changes_nothing (cknock^[m] (rings x))).2.2 a0 a1 (r, b)
      have v := (read_against_one_more_ring_the_common_knock_changes_nothing (cknock^[m'] (rings x'))).2.2 b0 b1 (r, b)
      rw [reading_after_any_common_knocks] at u v
      rw [← u, ← v, e]
  rw [← cy, ← cy']
  exact h.told y y' same t ht

/-- **3. A listed output, as a distinction, is that output read against ring 0.** A distinction that gives a ring's
output whenever ring 0 is at its first state gives it, at every state, as read against ring 0. It may be listed by
either of its two sides (`s`): which side is the marked one is a name. -/
theorem a_listed_output_is_the_output_read_against_one_ring {rings : X → Outs (n + 1)} (h : HeldRingsFor ob D rings)
    (t : O → Bool) (p : Fin n × Bool) (s : Bool)
    (listed : ∀ x, rings x (0, false) = false → rings x (0, true) = false →
      t (ob x) = xor (rings x (p.1.succ, p.2)) s) (x : X) :
    t (ob x) = xor (readAgainst (rings x) p) s := by
  obtain ⟨m, a0, a1⟩ := some_common_knocks_bring_a_ring_to_its_first_state (rings x)
  obtain ⟨y, hy, cy⟩ := after_any_common_knocks h x m
  rw [← cy, listed y (by rw [hy]; exact a0) (by rw [hy]; exact a1), ← reading_after_any_common_knocks (rings x) m, ← hy]
  rw [(read_against_one_more_ring_the_common_knock_changes_nothing (rings y)).2.2
    (by rw [hy]; exact a0) (by rw [hy]; exact a1) p]

end Rings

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
      rw [on_any_occupant_the_score_counts_its_distinctions (fun (t : TaskOn (D o.1)) q => t.1 q)
        out s score (epsilon o.1 * k) sc e q]
      ring

end Form

section Notions

open LawsOfForm APFBuilder.StatesAsForms

/-- two states have one such object exactly when the algebra makes their forms one -/
theorem one_such_object_exactly_when_their_forms_are_one {n : ℕ} (a b : Outs (n + 1)) : formOfRings a = formOfRings b ↔ Algebra (formOf a) (formOf b) :=
  Equivalence.quot_mk_eq_iff (r := fun a b : Outs (n + 1) => Algebra (formOf a) (formOf b))
    ⟨fun _ => AlgebraBy.refl _, fun h => AlgebraBy.symm h, fun h h' => AlgebraBy.trans h h'⟩ a b

/-- **The calculus's notion of object is one of them:** take the object to be the form of the rings. If every state knocked once at every ring is some state, the context is
held rings for that notion, whatever distinctions of forms it makes. That all rings knocked once is the same object is then a theorem of the calculus. -/
theorem the_calculuss_notion_is_one {X : Type*} {n : ℕ} (rings : X → Outs (n + 1)) (h : ∀ x, ∃ y, rings y = cknock (rings x))
    (D : Set ((Quot fun a b : Outs (n + 1) => Algebra (formOf a) (formOf b)) → Bool)) : HeldRingsFor (fun x => formOfRings (rings x)) D rings where
  told x y e t _ := by show t (formOfRings (rings x)) = t (formOfRings (rings y)); rw [e]
  common x := by
    obtain ⟨y, hy⟩ := h x
    refine ⟨y, hy, (one_such_object_exactly_when_their_forms_are_one _ _).2 ?_⟩
    rw [hy]; exact (all_knocked_once_the_form_is_drawn_otherwise_and_is_the_same _).1

end Notions

section Again

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
  [∀ g, DecidableEq (Record g)]

/-- **B01's notion is one of them,** and it gives K1's end as it stands on the tree. -/
theorem K1_again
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
    (h5 : APFB06.SentenceBySentence.Sentence5 step resource calibration C D protocols keptFrag sufficient usesToRealize)
    (h6 : APFB06.SentenceBySentence.Sentence6 step resource calibration C D protocols keptFrag sufficient usesToRealize tested)
    (h7 : APFB06.SentenceBySentence.Sentence7 resource calibration keptFrag epsilon)
    (h8 : APFB06.SentenceBySentence.Sentence8 step resource calibration C D protocols keptFrag sufficient usesToRealize tested)
    (o : Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)) (p : {p // p ∈ protocols o.1})
    (h14 : APFB06.SentenceBySentence.Sentences1To4 step resource calibration C D protocols J actualJoint o p)
    (h9 : APFB06.SentenceBySentence.Sentence9 step resource calibration C D protocols keptFrag sufficient usesToRealize tested o p)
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
    type_of% (K1_bound_to_the_original_objects step resource calibration C D protocols J actualJoint keptFrag sufficient usesToRealize tested epsilon h5 h6 h7 h8 o p
      h14 h9 n rings held knocks out s listed tst whole keeps) :=
  K1_for_any_notion_of_object (fun g => APFB01.physicalClass (Cont step resource calibration C g)) (fun _ q => Quot.exists_rep q) step resource calibration C D protocols
    J Set.univ keptFrag sufficient usesToRealize tested epsilon h5 h6 h7 h8 ⟨o.1, ⟨o.2.carrier, o.2.carried, o.2.active⟩⟩ p ⟨trivial, h14.2⟩ h9 n rings
    ⟨held.told, held.common⟩ knocks out s listed tst whole keeps

end Again

end APFBuilder.AnyObject
