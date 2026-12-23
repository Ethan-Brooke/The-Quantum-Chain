/-
name: APFBuilder_on_every_occupant_of_B06_in_held_rings_whose_rings_own_knocks_run_and_whose_draws_run_where_all_reads_marked_each_score_is_one_run
title: On every occupant of B06 in held rings, whose rings' own knocks run and whose draws run where all reads marked, each score is one run
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 22 December 2026, on Auditor 279 and the author's words of the day: 08:01 "No, I want k1 discharged,
 let's finish this", and 09:12 "is auditor correct that what is asked is a k1 requirement? Can we comply?"; research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The rings' own knocks bring any reading to any other.
 2. Take an occupant as in row 4127, and two readings more. (own) A ring's own knocks run from every state with no record kept, and keep none.
    (rule) Each part of the family is drawn alone by some protocol that runs from a state with no record kept exactly when that state reads all of
    the part marked. Then:
    a. Every reading is prepared from any such state by a run that keeps no record and costs nothing.
    b. For every object there is a test fixed before any preparation is given: a run of knocks, and a menu of draws, one for each part. On any
       preparation one greatest draw of the menu is admitted, and the score is what that one run pays, less half of the bill of the whole list.
 3. The rebuilt occupant has both.
 4. So all that 2 takes is met together.
note: own reads the basement's "every step of its own re-entry is allowed by those records" of a ring's own knocks, with P2's "keeps no record in any party of having been taken". rule reads B06's last sentence with what a record allows. Both are for the Auditor to test; the statements of row 4127 do not use them. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TheRingsOwnKnocksAsOneHoldAndARunThatKeepsNoRecordAndDoesWhatAHoldDoes
import Theorems.Thm_APFBuilder_on_every_occupant_of_B06_in_held_rings_K1s_classes_are_the_original_objects_and_each_score_is_the_bill_of_a_protocol_that_draws_what_two_objects_have_alike
import Theorems.Thm_APFAuditor_with_the_holds_of_a_test_fixed_before_the_preparation_one_greatest_draw_is_admitted_and_its_bill_is_the_score_less_half_of_the_whole

set_option autoImplicit false

namespace APFBuilder.K1Bound

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.K1FromTheTable

open APFSib.HeldRingWorld (Rd Hold)

open APFBuilder.K1Closed APFBuilder.K1Families APFSib.K1Experiments APFAuditor.List273

variable {n : ℕ}

/-- **1. The rings' own knocks bring any reading to any other.** -/
theorem knocks_bring_any_reading_to_any_other (a t : Outs n) : ∃ b c, (turns b c).act a = t := by
  have one : ∀ a0 a1 t0 t1 : Bool, ∃ b c : Bool,
      xor (if b then a1 else a0) c = t0 ∧ xor (if b then a0 else a1) (xor c b) = t1 := by decide
  choose b c h using fun r => one (a (r, false)) (a (r, true)) (t (r, false)) (t (r, true))
  refine ⟨b, c, funext fun p => ?_⟩
  obtain ⟨r, x⟩ := p
  have := h r
  cases x <;> cases hb : b r <;> cases hc : c r <;> simp_all [turns, Hold.act, mono]

section Form

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
  [∀ g, DecidableEq (Record g)]

/-- **2. Each score is one run, with the menu fixed before the preparation,** on every occupant of B06 whose context is held
rings and where:
* a ring's own knocks run from every state with no record kept, and keep none (`own`: "every step of its own re-entry is
  allowed by those records", and P2's "keeps no record in any party of having been taken");
* each part of the family is drawn alone by some protocol, which runs from a state with no record kept exactly when that
  state reads all of the part marked (`rule`: B06's last sentence, and what a record allows). -/
theorem each_score_is_one_run_on_the_original_objects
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
        (keptByFragments keptFrag o.1 p.val.2))))
    (bare : Raw o.1 → Prop)
    (own : ∀ b c, ∃ W : Word Frag o.1 o.1, DoesAs step keptFrag rings bare W (turns b c))
    (rule : ∀ S : Finset (Task (Cont step resource calibration C o.1) (D o.1)), S ⊆ o.2.carried →
      ∃ r, DrawsExactly (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) (tested o.1) r S ∧
        ∀ x, bare x → ((∃ y, Executes step r.val.2 x y) ↔ ∀ t ∈ S, t.1 (APFB01.physicalClass _ x) = true)) :
    let score := completedScore (fun (t : Task (Cont step resource calibration C o.1) (D o.1)) q => t.1 q) out s
      (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1)
      (keptByFragments keptFrag o.1 p.val.2) (epsilon o.1)
    let bill := fun w : WordFrom Frag o.1 => (calibration o.1 (resource o.1 w) : ℝ)
    -- every reading is prepared from any state with no record kept, by a run that keeps none and costs nothing
    (∀ x, bare x → ∀ v : Outs n, ∃ (W : Word Frag o.1 o.1) (y : Raw o.1), Executes step W x y ∧ bare y ∧
      keptByFragments keptFrag o.1 W = ∅ ∧ bill ⟨o.1, W⟩ = 0 ∧ readAgainst (rings y) = v) ∧
    -- the test of an object is fixed first: a run of knocks, and a menu of draws, one for each part
    ∀ e : APFB01.PhysicalState (Cont step resource calibration C o.1),
      ∃ (W : Word Frag o.1 o.1) (menu : Finset (Fin n × Bool) → {p // p ∈ protocols o.1}),
        keptByFragments keptFrag o.1 W = ∅ ∧
        (∀ T, DrawsExactly (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) (tested o.1)
          (menu T) (T.image out)) ∧
        -- on any preparation, one greatest draw of the menu is admitted, and the score is its bill, less half of the
        -- bill of the menu's whole list
        ∀ x, bare x → ∃! B : Finset (Fin n × Bool),
          (∀ T, Cont step resource calibration C o.1 x ⟨(menu T).val.1, W.append (menu T).val.2⟩ ↔ T ⊆ B) ∧
          Cont step resource calibration C o.1 x ⟨(menu B).val.1, W.append (menu B).val.2⟩ ∧
          score e (APFB01.physicalClass _ x) = bill ⟨(menu B).val.1, W.append (menu B).val.2⟩ -
            bill ⟨(menu Finset.univ).val.1, W.append (menu Finset.univ).val.2⟩ / 2 := by
  classical
  intro score bill
  obtain ⟨_, _, _, singles, u, posu, cap, _, cost, _⟩ := K1_bound_to_the_original_objects step resource calibration C D protocols J actualJoint
    keptFrag sufficient usesToRealize tested epsilon h5 h6 h7 h8 o p h14 h9 n rings held knocks out s listed tst whole keeps
  obtain ⟨pos, pays⟩ := h7 o.1
  have mem : ∀ i, out i ∈ o.2.carried := fun i => whole _ (tst i)
  have rd : ∀ i x, (out i).1 (APFB01.physicalClass _ x) = xor (readAgainst (rings x) i) (s i) := fun i x =>
    a_listed_output_is_the_output_read_against_one_ring held _ i (s i) (listed i) x
  have free : ∀ W : Word Frag o.1 o.1, keptByFragments keptFrag o.1 W = ∅ → bill ⟨o.1, W⟩ = 0 := fun W hW => by
    have := pays ⟨o.1, W⟩
    rw [show keptByFragments keptFrag o.1 (⟨o.1, W⟩ : WordFrom Frag o.1).2 = ∅ from hW] at this
    show (calibration o.1 (resource o.1 _) : ℝ) = 0
    rw [this]; simp
  refine ⟨fun x hx v => ?_, fun e => ?_⟩
  · obtain ⟨b, c, hbc⟩ := knocks_bring_any_reading_to_any_other (readAgainst (rings x)) v
    obtain ⟨W, hW, does⟩ := own b c
    obtain ⟨⟨y, hy⟩, all⟩ := does x hx
    exact ⟨W, y, hy, (all y hy).1, hW, free W hW, by rw [(all y hy).2, hbc]⟩
  · obtain ⟨x₀, rfl⟩ := Quot.exists_rep e
    obtain ⟨b, c, hbc⟩ := knocks_bring_any_reading_to_any_other (readAgainst (rings x₀)) fun i => !(s i)
    obtain ⟨W, hW, does⟩ := own b c
    have part : ∀ T : Finset (Fin n × Bool), T.image out ⊆ o.2.carried := fun T t ht => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ht; exact mem i
    choose menu draws runs using fun T : Finset (Fin n × Bool) => rule (T.image out) (part T)
    have same : ∀ T, bill ⟨(menu T).val.1, W.append (menu T).val.2⟩ = bill (menu T).val := fun T => by
      show (calibration o.1 (resource o.1 _) : ℝ) = calibration o.1 (resource o.1 _)
      rw [pays, pays]
      show epsilon o.1 * ((keptByFragments keptFrag o.1 (W.append (menu T).val.2)).card : ℝ) = _
      rw [APFPaper1.Continuation.keptByFragments_append, hW, Finset.empty_union]
    refine ⟨W, menu, hW, draws, fun x hx => ?_⟩
    obtain ⟨⟨z, hz⟩, all⟩ := does x hx
    let B : Finset (Fin n × Bool) := Finset.univ.filter fun i =>
      (turns b c).act (readAgainst (rings x₀)) i = (turns b c).act (readAgainst (rings x)) i
    let A : Finset (Fin n × Bool) := Finset.univ.filter fun i =>
      (out i).1 (APFB01.physicalClass _ x₀) = (out i).1 (APFB01.physicalClass _ x)
    have inB : ∀ y, Executes step W x y → ∀ i, ((out i).1 (APFB01.physicalClass _ y) = true ↔ i ∈ B) := fun y hy i => by
      have at0 : (turns b c).act (readAgainst (rings x₀)) i = !(s i) := congrFun hbc i
      have k : i ∈ B ↔ (!(s i)) = (turns b c).act (readAgainst (rings x)) i := by
        rw [← at0]; exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
      rw [rd, (all y hy).2, k]
      generalize (turns b c).act (readAgainst (rings x)) i = u
      cases s i <;> cases u <;> simp
    have size : B.card = A.card := by
      have h1 : B.card = alike (readAgainst (rings x₀)) (readAgainst (rings x)) := a_hold_keeps_what_is_alike (turns b c) _ _
      have h2 : A.card = alike (readAgainst (rings x₀)) (readAgainst (rings x)) := by
        show (Finset.univ.filter _).card = (Finset.univ.filter _).card
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, rd]
        cases s i <;> cases readAgainst (rings x₀) i <;> cases readAgainst (rings x) i <;> simp
      rw [h1, h2]
    have value : score (APFB01.physicalClass _ x₀) (APFB01.physicalClass _ x) =
        bill ⟨(menu B).val.1, W.append (menu B).val.2⟩ -
          bill ⟨(menu Finset.univ).val.1, W.append (menu Finset.univ).val.2⟩ / 2 := by
      obtain ⟨⟨r, hr⟩, each⟩ := singles (APFB01.physicalClass _ x₀) (APFB01.physicalClass _ x)
      refine (each r (menu Finset.univ) hr (draws Finset.univ)).2.trans ?_
      have e1 := cost A r hr
      have e2 := (same B).trans (cost B (menu B) (draws B))
      rw [size] at e2
      rw [same Finset.univ]
      exact congrArg (fun t => t - bill (menu Finset.univ).val / 2) (e1.trans e2.symm)
    have admitted : ∀ T, Cont step resource calibration C o.1 x ⟨(menu T).val.1, W.append (menu T).val.2⟩ ↔ T ⊆ B := fun T => by
      constructor
      · rintro ⟨⟨y, hy⟩, _⟩ i hi
        obtain ⟨w, h1, h2⟩ := (executes_append step W (menu T).val.2 x y).1 hy
        exact (inB w h1 i).1 (((runs T w (all w h1).1).1 ⟨y, h2⟩) _ (Finset.mem_image_of_mem out hi))
      · intro sub
        obtain ⟨y, hy⟩ := (runs T z (all z hz).1).2 fun t ht => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
          exact (inB z hz i).2 (sub hi)
        refine ⟨⟨y, (executes_append step W (menu T).val.2 x y).2 ⟨z, hz, hy⟩⟩, ?_⟩
        have le : (T.card : ℝ) ≤ 2 * n := by
          have : T.card ≤ 2 * n := (Finset.card_le_univ T).trans (by simp [mul_comm])
          exact_mod_cast this
        have b : bill ⟨(menu T).val.1, W.append (menu T).val.2⟩ ≤ C o.1 := by
          refine ((same T).trans (cost T (menu T) (draws T))).le.trans ?_
          exact (mul_le_mul_of_nonneg_left le posu.le).trans cap
        exact_mod_cast b
    refine ⟨B, ⟨admitted, (admitted B).2 subset_rfl, value⟩, fun B' h => ?_⟩
    exact Finset.Subset.antisymm ((admitted B').1 h.2.1) ((h.1 B).1 ((admitted B).2 subset_rfl))

end Form

section Rebuilt

open APFSib.HeldRingWorld APFBuilder.OccupantRebuilt APFAuditor.Home275

variable (m : Made) (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

/-- **3. On the rebuilt occupant the two readings of 2 are met:** the rings' knocks run from every state with an empty book
and keep none, and each part of the family has a protocol that draws it alone and runs from such a state exactly when it
reads all of the part marked. -/
theorem the_rebuilt_occupant_has_the_runs (n : ℕ) :
    (∀ b c, ∃ W : Word Fr n n, DoesAs (Record := Rec) (stepM m) keptFrag (fun x : StM m n => m.outs n x.1)
      (fun x => x.2 = ∅) W (turns b c)) ∧
    ∀ S : Finset (TkM m eps C hC n), S ⊆ (occupantM m eps C hC n).carried →
      ∃ r, DrawsExactly (kept n) (sufficientM m eps C hC n) (usesM m eps C hC n) (fun _ => True) r S ∧
        ∀ x : StM m n, x.2 = ∅ → ((∃ y, Executes (stepM m) r.val.2 x y) ↔
          ∀ t ∈ S, t.1 (APFB01.physicalClass (CtM m eps C n) x) = true) := by
  refine ⟨fun b c => ⟨Word.cons (Fr.hold (lift (turns b c))) (Word.nil n), ?_, fun x hx =>
      ⟨⟨(m.act n (lift (turns b c)) x.1, x.2), _, ⟨rfl, fun o ho => ?_⟩, rfl⟩, ?_⟩⟩,
    fun S _ => ⟨_, drawsM_exactly m eps C hC S, fun x hx => ⟨?_, fun h => ?_⟩⟩⟩
  · rw [kept_is_drawn]; rfl
  · rw [hx] at ho; exact absurd ho (Finset.notMem_empty o)
  · rintro y ⟨z, ⟨hz, _⟩, hy⟩
    subst hz
    have hy' : _ = y := hy
    subst hy'
    refine ⟨hx, ?_⟩
    show readAgainst (m.outs n (m.act n (lift (turns b c)) x.1)) = _
    rw [m.acts, a_lifted_hold_acts_on_the_readings]
  · rintro ⟨y, hy⟩ t ht
    have k := APFAuditor.Fixed279.necessary m [] (S.image (nmM m eps C hC)).toList x y hy (nmM m eps C hC t)
      (Finset.mem_toList.2 (Finset.mem_image_of_mem _ ht))
    have e := tkM_reads m eps C hC n (nmM m eps C hC t) x
    rw [tkM_nmM] at e
    rw [e]; exact k
  · obtain ⟨y, hy, _⟩ := drawings_run m (S.image (nmM m eps C hC)).toList x fun o ho => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 ho)
      have e := tkM_reads m eps C hC n (nmM m eps C hC t) x
      rw [tkM_nmM] at e
      rw [← e]; exact h t ht
    exact ⟨y, hy⟩

include hC in
/-- **4. So everything that 2 takes is met together,** on the rebuilt occupant, whatever its held rings are made of and with
any number of rings read against one more. Shown by using 2 there: every reading is prepared from the occupant's seat. -/
theorem what_the_runs_take_is_met_together (heps : 0 < eps) (n : ℕ) (hn : 1 ≤ n) (v : Outs n) :
    ∃ (W : Word Fr n n) (y : StM m n), Executes (stepM m) W (seatM m n) y ∧ y.2 = ∅ ∧
      keptByFragments (Rec := Rec) keptFrag n W = ∅ ∧ (calibration eps n (resource n ⟨n, W⟩) : ℝ) = 0 ∧
      readAgainst (m.outs n y.1) = v := by
  obtain ⟨_, h5, h6, h7, h8⟩ := it_meets_B06 m eps C hC heps n hn
  obtain ⟨own, rule⟩ := the_rebuilt_occupant_has_the_runs m eps C hC n
  exact (each_score_is_one_run_on_the_original_objects (stepM m) resource (calibration eps) C (DM m eps C hC) protocols
    (JM m eps C hC) (actualJointM m eps C hC) keptFrag (sufficientM m eps C hC) (usesM m eps C hC) (fun _ _ => True)
    (fun _ => (eps : ℝ)) h5 h6 h7 h8 ⟨n, occupantM m eps C hC n⟩ (whole n) (sentences_1_to_4M m eps C hC n hn)
    (sentence_9M m eps C hC n) n (fun x => m.outs n x.1) (APFBuilder.OccupantRebuilt.each_context_is_held_rings m eps C hC n)
    (fun r x => ⟨(m.act n (oneKnock r) x.1, x.2), (m.acts _ _ _).trans (one_knock_is_one r _)⟩)
    (tkM m eps C hC n) (fun _ => false)
    (fun i x h0 h1 => by
      rw [Bool.xor_false]
      exact (read_against_one_more_ring_the_common_knock_changes_nothing (m.outs n x.1)).2.2 h0 h1 i)
    (fun _ => trivial) (fun t _ => (none_is_left_out m eps C hC n).1 t)
    (the_holds_keep_the_table m eps C hC n _ (by
      rw [kept_is_drawn]
      change _ ⊆ (drawn (drawAll _)).image recOf
      rw [drawn_drawAll, Finset.toList_toFinset]
      exact subset_rfl)) (fun x => x.2 = ∅) own rule).1 (seatM m n) rfl v

end Rebuilt

end APFBuilder.K1Bound
