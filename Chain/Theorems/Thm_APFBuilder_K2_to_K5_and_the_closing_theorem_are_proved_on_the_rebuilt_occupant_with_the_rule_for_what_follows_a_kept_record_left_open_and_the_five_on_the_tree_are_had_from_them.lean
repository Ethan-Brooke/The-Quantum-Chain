/-
name: APFBuilder_K2_to_K5_and_the_closing_theorem_are_proved_on_the_rebuilt_occupant_with_the_rule_for_what_follows_a_kept_record_left_open_and_the_five_on_the_tree_are_had_from_them
title: K2 to K5 and the closing theorem are proved on the rebuilt occupant with the rule for what follows a kept record left open, and the five on the tree are had from them
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, the kept record, the five results proved with the rule left open (Closet builder/664), 23 December 2026. Research, carried under record 196. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. K2_for_any_rule, K3_for_any_rule, K4_for_any_rule, K5_for_any_rule, the_closing_theorem_for_any_rule.
 2. the_trees_rule_is_one_of_them, on_the_trees_rule_what_is_drawn_stays.
 3. K2_again, K3_again, K4_again, K5_again, the_closing_theorem_again: the five of the tree, word for word.
note: The proofs do not go through the step of the tree. That with nothing kept a hold may be done and keeps nothing is supposed, and that a drawing leaves the rings as they are. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_WhatMayBeDoneAndWhatIsLeftOnTheBookOnceARecordIsKeptLeftOpenAndTheStepsBySuchARule

set_option autoImplicit false

namespace APFBuilder.AnyRule

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

section

open APFSib.HeldRingWorld

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish

variable (eps : NNReal) (C : ℕ → NNReal)

theorem a_word_runs_alike_after_the_common_knock : ∀ {g h : ℕ} (w : Word Fr g h) (x : St g) (y : St h),
    Executes stepSeen w x y → Executes stepSeen w (cknock x.1, x.2) (cknock y.1, y.2)
  | _, _, Word.nil _, x, y, e => by
      have e : x = y := e
      subst e; rfl
  | _, _, Word.cons (Fr.hold h) w, x, y, e => by
      obtain ⟨z, ⟨hz, hk⟩, hw⟩ := e
      have k : readAgainst (cknock x.1) = readAgainst x.1 := (read_against_one_more_ring_the_common_knock_changes_nothing x.1).1
      refine ⟨(cknock z.1, z.2), ⟨?_, ?_⟩, a_word_runs_alike_after_the_common_knock w z y hw⟩
      · rw [hz]
        exact Prod.ext (holds_respect_the_common_knock h x.1).symm (by show ru.left x.2 h (readAgainst x.1) = ru.left x.2 h (readAgainst (cknock x.1)); rw [k])
      · show ru.runs x.2 h (readAgainst (cknock x.1)); rw [k]; exact hk
  | _, _, Word.cons (Fr.draw o) w, x, y, e => by
      obtain ⟨z, ⟨hz, hk⟩, hw⟩ := e
      have k : readAgainst (cknock x.1) = readAgainst x.1 := (read_against_one_more_ring_the_common_knock_changes_nothing x.1).1
      refine ⟨(cknock z.1, z.2), ⟨?_, ?_⟩, a_word_runs_alike_after_the_common_knock w z y hw⟩
      · rw [hz]
        exact Prod.ext rfl (by show ru.drew x.2 o (readAgainst x.1) = ru.drew x.2 o (readAgainst (cknock x.1)); rw [k])
      · show readAgainst (cknock x.1) o = true
        rw [k]; exact hk

/-- **After the common knock the state is the same object:** the same words can follow it. -/
theorem the_common_knock_is_not_told (g : ℕ) (x : St g) :
    APFB01.physicalClass (CtSeen eps C g) (cknock x.1, x.2) = APFB01.physicalClass (CtSeen eps C g) x := by
  apply Quot.sound
  funext w
  refine propext ⟨?_, ?_⟩
  · rintro ⟨⟨y, hy⟩, hb⟩
    refine ⟨⟨(cknock (cknock (cknock y.1)), y.2), ?_⟩, hb⟩
    have := a_word_runs_alike_after_the_common_knock w.2 _ _ (a_word_runs_alike_after_the_common_knock w.2 _ _
      (a_word_runs_alike_after_the_common_knock w.2 _ _ hy))
    simp only [four_common_knocks_are_none] at this
    exact this
  · rintro ⟨⟨y, hy⟩, hb⟩
    exact ⟨⟨_, a_word_runs_alike_after_the_common_knock w.2 _ _ hy⟩, hb⟩

variable (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

end

section

open APFBuilder.OccupantRebuilt

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

variable (m : Made) (eps : NNReal) (C : ℕ → NNReal)

theorem a_run_is_seen_as_a_run : ∀ {g h : ℕ} (w : Word Fr g h) (x : StM m g) (y : StM m h),
    Executes (stepAny m) w x y → Executes stepSeen w (seen m x) (seen m y)
  | _, _, Word.nil _, x, y, e => by
      have e : x = y := e
      subst e; rfl
  | _, _, Word.cons (Fr.hold h) w, x, y, e => by
      obtain ⟨z, ⟨hz, hk⟩, hw⟩ := e
      refine ⟨seen m z, ⟨?_, hk⟩, a_run_is_seen_as_a_run w z y hw⟩
      rw [hz]; exact Prod.ext (m.acts _ h x.1) rfl
  | _, _, Word.cons (Fr.draw o) w, x, y, e => by
      obtain ⟨z, ⟨hz, hk⟩, hw⟩ := e
      refine ⟨seen m z, ⟨?_, hk⟩, a_run_is_seen_as_a_run w z y hw⟩
      rw [hz]; rfl

theorem a_run_seen_is_the_sight_of_a_run : ∀ {g h : ℕ} (w : Word Fr g h) (x : StM m g) (y : St h),
    Executes stepSeen w (seen m x) y → ∃ z : StM m h, Executes (stepAny m) w x z ∧ seen m z = y
  | _, _, Word.nil _, x, y, e => ⟨x, rfl, e⟩
  | _, _, Word.cons (Fr.hold h) w, x, y, e => by
      obtain ⟨z, ⟨hz, hk⟩, hw⟩ := e
      have s : seen m ((m.act _ h x.1, ru.left x.2 h (readAgainst (m.outs _ x.1))) : StM m _) = z := by
        rw [hz]; exact Prod.ext (m.acts _ h x.1) rfl
      obtain ⟨y', hy, e⟩ := a_run_seen_is_the_sight_of_a_run w (m.act _ h x.1, ru.left x.2 h (readAgainst (m.outs _ x.1))) y (by rw [s]; exact hw)
      exact ⟨y', ⟨_, ⟨rfl, hk⟩, hy⟩, e⟩
  | _, _, Word.cons (Fr.draw o) w, x, y, e => by
      obtain ⟨z, ⟨hz, hk⟩, hw⟩ := e
      have s : seen m ((x.1, ru.drew x.2 o (readAgainst (m.outs _ x.1))) : StM m _) = z := by rw [hz]; rfl
      obtain ⟨y', hy, e⟩ := a_run_seen_is_the_sight_of_a_run w (x.1, ru.drew x.2 o (readAgainst (m.outs _ x.1))) y (by rw [s]; exact hw)
      exact ⟨y', ⟨_, ⟨rfl, hk⟩, hy⟩, e⟩

/-- **1. What can follow a state is read off the outputs of its rings,** whatever the rings are made of. -/
theorem what_can_follow_is_read_off_the_outputs (g : ℕ) (x : StM m g) : CtAny m eps C g x = CtSeen eps C g (seen m x) := by
  funext w
  refine propext ⟨?_, ?_⟩
  · rintro ⟨⟨y, hy⟩, hb⟩; exact ⟨⟨_, a_run_is_seen_as_a_run m w.2 x y hy⟩, hb⟩
  · rintro ⟨⟨y, hy⟩, hb⟩
    obtain ⟨z, hz, _⟩ := a_run_seen_is_the_sight_of_a_run m w.2 x y hy
    exact ⟨⟨z, hz⟩, hb⟩

/-- **2. So two states are the same object exactly when they are so with only their outputs in view.** -/
theorem same_object_iff (g : ℕ) (x y : StM m g) :
    APFB01.physicalClass (CtAny m eps C g) x = APFB01.physicalClass (CtAny m eps C g) y ↔
      APFB01.physicalClass (CtSeen eps C g) (seen m x) = APFB01.physicalClass (CtSeen eps C g) (seen m y) := by
  have a : ∀ (X Q : Type) (R : X → Q → Prop) (x y : X),
      APFB01.physicalClass R x = APFB01.physicalClass R y ↔ R x = R y := fun X Q R x y =>
    ⟨fun h => by
      have := congrArg (Quot.lift (fun z => R z) fun _ _ h => h) h
      exact this, fun h => Quot.sound h⟩
  rw [a, a, what_can_follow_is_read_off_the_outputs, what_can_follow_is_read_off_the_outputs]

/-- **3. Two states whose rings have the same outputs, with the same records kept, are the same object.** What else the
rings are made of is told by nothing. -/
theorem the_outputs_and_the_records_are_all_there_is (g : ℕ) (x y : StM m g) (h : seen m x = seen m y) :
    APFB01.physicalClass (CtAny m eps C g) x = APFB01.physicalClass (CtAny m eps C g) y := by
  rw [same_object_iff, h]

variable (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

/-- **5. The state after the common knock is the same object.** -/
theorem the_common_knock_leaves_the_object (g : ℕ) (x : StM m g) :
    APFB01.physicalClass (CtAny m eps C g) (m.act g (commonHold (g + 1)) x.1, x.2) =
      APFB01.physicalClass (CtAny m eps C g) x := by
  rw [same_object_iff]
  have : seen m ((m.act g (commonHold (g + 1)) x.1, x.2) : StM m g) = (cknock (seen m x).1, (seen m x).2) :=
    Prod.ext ((m.acts _ _ _).trans (the_common_hold_is_the_common_knock _ _)) rfl
  rw [this]
  exact the_common_knock_is_not_told eps C g (seen m x)

end

section

open APFSib.K1Experiments

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable

variable {n : ℕ}

variable (m : Made)

/-- Holds run from any state with no record kept, and keep none. -/
theorem holds_run (l : List (Hold n)) (x : StM m n) (hx : x.2 = ∅) :
    ∃ z : StM m n, z.2 = ∅ ∧ readAgainst (m.outs n z.1) = doneTo l (readAgainst (m.outs n x.1)) ∧
      ∀ (w : Word Fr n n) (y : StM m n), Executes (stepAny m) w z y → Executes (stepAny m) (after l w) x y := by
  induction l generalizing x with
  | nil => exact ⟨x, hx, rfl, fun _ _ h => h⟩
  | cons h l ih =>
      obtain ⟨z, h1, h2, h3⟩ := ih (m.act n (lift h) x.1, ru.left x.2 (lift h) (readAgainst (m.outs n x.1))) (by rw [hx]; exact ru.none _ _)
      refine ⟨z, h1, ?_, fun w y hy => ⟨_, ⟨rfl, by rw [hx]; exact ru.free _ _⟩, h3 w y hy⟩⟩
      rw [h2]
      show doneTo l (readAgainst (m.outs n (m.act n (lift h) x.1))) = doneTo l (h.act (readAgainst (m.outs n x.1)))
      rw [m.acts, a_lifted_hold_acts_on_the_readings]

theorem drawings_run (l : List (Rd n)) (x : StM m n) (h : ∀ o ∈ l, readAgainst (m.outs n x.1) o = true) :
    ∃ y : StM m n, Executes (stepAny m) (drawAll l) x y ∧ y.1 = x.1 := by
  induction l generalizing x with
  | nil => exact ⟨x, rfl, rfl⟩
  | cons o l ih =>
      obtain ⟨y, hy, e⟩ := ih (x.1, ru.drew x.2 o (readAgainst (m.outs n x.1))) fun q hq => h q (List.mem_cons_of_mem _ hq)
      exact ⟨y, ⟨_, ⟨rfl, h o List.mem_cons_self⟩, hy⟩, e⟩

variable (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

/-- With no record kept on either, two states that read alike are one object. -/
theorem what_reads_alike_is_one_object (x y : StM m n) (hx : x.2 = ∅) (hy : y.2 = ∅)
    (h : readAgainst (m.outs n x.1) = readAgainst (m.outs n y.1)) :
    APFB01.physicalClass (CtAny m eps C n) x = APFB01.physicalClass (CtAny m eps C n) y := by
  have knocks : ∀ (k : ℕ) (x : StM m n), ∃ z : StM m n, m.outs n z.1 = cknock^[k] (m.outs n x.1) ∧ z.2 = x.2 ∧
      APFB01.physicalClass (CtAny m eps C n) z = APFB01.physicalClass (CtAny m eps C n) x := by
    intro k x
    induction k with
    | zero => exact ⟨x, rfl, rfl, rfl⟩
    | succ k ih =>
        obtain ⟨z, h1, h2, h3⟩ := ih
        refine ⟨(m.act n (commonHold (n + 1)) z.1, z.2), ?_, h2, (the_common_knock_leaves_the_object m eps C n z).trans h3⟩
        rw [m.acts, the_common_hold_is_the_common_knock, h1, Function.iterate_succ_apply']
  obtain ⟨k, a0, a1⟩ := some_common_knocks_bring_a_ring_to_its_first_state (m.outs n x.1)
  obtain ⟨k', b0, b1⟩ := some_common_knocks_bring_a_ring_to_its_first_state (m.outs n y.1)
  obtain ⟨u, u1, u2, u3⟩ := knocks k x
  obtain ⟨v, v1, v2, v3⟩ := knocks k' y
  rw [← u3, ← v3]
  refine the_outputs_and_the_records_are_all_there_is m eps C n u v (Prod.ext ?_ (by show u.2 = v.2; rw [u2, v2, hx, hy]))
  show m.outs n u.1 = m.outs n v.1
  have ru : readAgainst (m.outs n u.1) = readAgainst (m.outs n v.1) := by
    rw [u1, v1, reading_after_any_common_knocks, reading_after_any_common_knocks, h]
  have fu := (read_against_one_more_ring_the_common_knock_changes_nothing (m.outs n u.1)).2.2 (by rw [u1]; exact a0) (by rw [u1]; exact a1)
  have fv := (read_against_one_more_ring_the_common_knock_changes_nothing (m.outs n v.1)).2.2 (by rw [v1]; exact b0) (by rw [v1]; exact b1)
  funext p
  obtain ⟨r, b⟩ := p
  refine Fin.cases ?_ (fun r => ?_) r
  · cases b
    · rw [u1, v1, a0, b0]
    · rw [u1, v1, a1, b1]
  · exact (fu (r, b)).symm.trans ((congrFun ru (r, b)).trans (fv (r, b)))

include hC in
/-- **7. The completed run.** Let `x` be a preparation with no record kept, and `l` any holds. The run does the holds and
draws every output that then reads marked. It is there; it is inside the capacity; until it draws, no record is kept; at
its end the records kept are those and no others, and no other output can be drawn; its bill is `eps` for each. -/
theorem the_completed_run (l : List (Hold n)) (x : StM m n) (hx : x.2 = ∅) :
    let S := marked (doneTo l (readAgainst (m.outs n x.1)))
    (∃ z y : StM m n, z.2 = ∅ ∧ Executes (stepAny m) (after l (Word.nil n)) x z ∧ Executes (stepAny m) (testWord l S) x y ∧
      drawn (testWord l S) = S ∧ ∀ o, o ∉ S → readAgainst (m.outs n y.1) o = false) ∧
    CtAny m eps C n x ⟨n, testWord l S⟩ ∧ calibration eps n (resource n ⟨n, testWord l S⟩) = eps * S.card := by
  intro S
  obtain ⟨z, h1, h2, h3⟩ := holds_run m l x hx
  obtain ⟨y, hy, e⟩ := drawings_run m S.toList z fun o ho => by
    rw [h2]; exact (Finset.mem_filter.1 (Finset.mem_toList.1 ho)).2
  have cost : calibration eps n (resource n ⟨n, testWord l S⟩) = eps * S.card := by rw [bill, testWord_draws]
  refine ⟨⟨z, y, h1, h3 _ z rfl, h3 _ y hy, testWord_draws l S, fun o ho => ?_⟩,
    ⟨⟨y, h3 _ y hy⟩, ?_⟩, cost⟩
  · rw [e, h2]
    exact Bool.eq_false_iff.2 fun t => ho (Finset.mem_filter.2 ⟨Finset.mem_univ _, t⟩)
  · rw [cost]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ bot_le) (hC n)
    have : S.card ≤ 2 * n := (Finset.card_le_univ S).trans (by simp [mul_comm])
    exact_mod_cast this

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
  [∀ g, DecidableEq (Record g)]

end

section

open APFSib.K2OnTheOccupant

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable Matrix

variable {n : ℕ}

variable (m : Made)

theorem a_word_that_draws_fails_somewhere : ∀ {a b : ℕ} (w : Word Fr a b), (drawn w).Nonempty →
    ∃ v : Outs (a + 1), ∀ x : StM m a, m.outs a x.1 = v → x.2 = ∅ → ¬∃ y, Executes (stepAny m) w x y
  | _, _, Word.nil _, h => absurd h (by simp [drawn])
  | _, _, Word.cons (Fr.hold h) w, hw => by
      obtain ⟨v, hv⟩ := a_word_that_draws_fails_somewhere w hw
      obtain ⟨o, ho⟩ := a_hold_reaches_every_outputs h v
      refine ⟨o, fun x hx hb => ?_⟩
      rintro ⟨y, z, ⟨hz, _⟩, e⟩
      refine hv z ?_ (by rw [hz]; show ru.left x.2 h _ = ∅; rw [hb]; exact ru.none _ _) ⟨y, e⟩
      rw [hz]; show m.outs _ (m.act _ h x.1) = v
      rw [m.acts, hx, ho]
  | _, _, Word.cons (Fr.draw o) w, _ => by
      refine ⟨place fun _ => false, fun x hx _ => ?_⟩
      rintro ⟨y, z, ⟨_, ht⟩, _⟩
      rw [hx, every_combination_is_held] at ht
      exact absurd ht (by simp)

theorem a_word_that_draws_nothing_runs : ∀ {a b : ℕ} (w : Word Fr a b), drawn w = ∅ → ∀ x : StM m a, x.2 = ∅ →
    ∃ y : StM m b, Executes (stepAny m) w x y ∧ y.2 = ∅
  | _, _, Word.nil _, _, x, hx => ⟨x, rfl, hx⟩
  | _, _, Word.cons (Fr.hold h) w, hw, x, hx => by
      obtain ⟨y, hy, e⟩ := a_word_that_draws_nothing_runs w hw (m.act _ h x.1, ru.left x.2 h (readAgainst (m.outs _ x.1))) (by rw [hx]; exact ru.none _ _)
      exact ⟨y, ⟨_, ⟨rfl, by rw [hx]; exact ru.free _ _⟩, hy⟩, e⟩
  | _, _, Word.cons (Fr.draw o) w, hw, _, _ => absurd hw (Finset.insert_ne_empty _ _)

/-- **1. The closed experiments, proved and not chosen.** A process of the context can follow every preparation exactly
when it keeps no record; and then it ends with no record kept, so another can follow it. -/
theorem a_process_follows_every_preparation_exactly_when_it_keeps_no_record (w : Word Fr n n) :
    ((∀ x : StM m n, x.2 = ∅ → ∃ y, Executes (stepAny m) w x y) ↔ resource n ⟨n, w⟩ = ∅) ∧
      (resource n ⟨n, w⟩ = ∅ → ∀ x : StM m n, x.2 = ∅ → ∃ y, Executes (stepAny m) w x y ∧ y.2 = ∅) := by
  have r : resource n ⟨n, w⟩ = ∅ ↔ drawn w = ∅ := by
    unfold resource; rw [kept_is_drawn, Finset.image_eq_empty]
  rw [r]
  refine ⟨⟨fun h => ?_, fun h x hx => ?_⟩, a_word_that_draws_nothing_runs m w⟩
  · by_contra hne
    obtain ⟨v, hv⟩ := a_word_that_draws_fails_somewhere m w (Finset.nonempty_iff_ne_empty.2 hne)
    obtain ⟨x, hx⟩ := m.every n v
    exact hv (x, ∅) hx rfl (h (x, ∅) rfl)
  · obtain ⟨y, hy, _⟩ := a_word_that_draws_nothing_runs m w h x hx
    exact ⟨y, hy⟩

theorem a_word_that_draws_nothing_is_one_hold : ∀ {a b : ℕ} (w : Word Fr a b), drawn w = ∅ →
    ∃ H : Hold (a + 1), ∀ (x : StM m a) (y : StM m b), Executes (stepAny m) w x y → HEq (m.outs b y.1) (H.act (m.outs a x.1))
  | _, _, Word.nil _, _ => ⟨⟨1, fun _ => false, fun _ => false⟩, fun x y h => by
      cases h
      refine heq_of_eq (funext fun p => ?_)
      simp [Hold.act, mono]⟩
  | _, _, Word.cons (Fr.hold h) w, hw => by
      obtain ⟨H, hH⟩ := a_word_that_draws_nothing_is_one_hold w hw
      obtain ⟨K, hK⟩ := two_holds_are_one h H
      refine ⟨K, fun x y => ?_⟩
      rintro ⟨z, ⟨hz, _⟩, e⟩
      have := hH z y e
      rw [hz] at this
      rw [hK, ← m.acts]
      exact this
  | _, _, Word.cons (Fr.draw o) w, hw => absurd hw (Finset.insert_ne_empty _ _)

/-- **2b. The closed experiments of merged families.** A process that keeps no record does one hold to the context's
rings. Families that read alike still read alike after it exactly when it leaves the reference in its place, and then it
does to every reading what a run does. So the runs are all of them. -/
theorem the_closed_processes_of_merged_families_are_the_runs (hn : 2 ≤ n) (W : Word Fr n n) (hW : resource n ⟨n, W⟩ = ∅) :
    ∃ H : Hold (n + 1), (∀ x y : StM m n, Executes (stepAny m) W x y → m.outs n y.1 = H.act (m.outs n x.1)) ∧
      (RespectsMerging H ↔ ∃ w : List (RMove n), ∀ x y : StM m n, Executes (stepAny m) W x y →
        readAgainst (m.outs n y.1) = doneTo (holdsOf w) (readAgainst (m.outs n x.1))) := by
  have d : drawn W = ∅ := by unfold resource at hW; rwa [kept_is_drawn, Finset.image_eq_empty] at hW
  obtain ⟨H, hH⟩ := a_word_that_draws_nothing_is_one_hold m W d
  have hH' : ∀ x y : StM m n, Executes (stepAny m) W x y → m.outs n y.1 = H.act (m.outs n x.1) :=
    fun x y e => eq_of_heq (hH x y e)
  obtain ⟨h1, h2⟩ := merging_is_respected_exactly_when_the_reference_stays hn H
  refine ⟨H, hH', (h1.trans h2).trans ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw⟩; exact ⟨w, fun x y e => by rw [hH' x y e, hw]⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, fun o => ?_⟩
    obtain ⟨x, hx⟩ := m.every n o
    obtain ⟨y, e, _⟩ := a_word_that_draws_nothing_runs m W d (x, ∅) rfl
    have := hw _ _ e
    rw [hH' _ _ e, hx] at this
    exact this

variable (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

include hC in
/-- **5. Each closed experiment is one completed run of the occupant's own context.** Prepare `x`, do the run `w`, run
any test of `e`, and draw what then reads marked. The run is there from every preparation, inside the capacity; it
keeps no record until it draws; and its bill, less half of the whole bill, is the score. -/
theorem each_closed_experiment_is_one_run (T : Outs n → List (Hold n)) (_hT : ∀ e, Tests (T e) e) (e : Outs n)
    (w : List (RMove n)) (x : StM m n) (hx : x.2 = ∅) :
    let l := holdsOf w ++ T e
    let S := marked (doneTo l (readAgainst (m.outs n x.1)))
    (∃ z y : StM m n, z.2 = ∅ ∧ Executes (stepAny m) (after l (Word.nil n)) x z ∧ Executes (stepAny m) (testWord l S) x y ∧ drawn (testWord l S) = S) ∧
    CtAny m eps C n x ⟨n, testWord l S⟩ ∧
    runScore (eps : ℝ) T [e] [w] [readAgainst (m.outs n x.1)] =
      (calibration eps n (resource n ⟨n, testWord l S⟩) : ℝ) - (calibration eps n (resource n (whole n).val) : ℝ) / 2 := by
  intro l S
  obtain ⟨⟨z, y, h1, h2, h3, h4, _⟩, h5, h6⟩ := the_completed_run m eps C hC l x hx
  refine ⟨⟨z, y, h1, h2, h3, h4⟩, h5, ?_⟩
  rw [h6, the_whole_reading_costs_two_epsilon_a_ring]
  show familyReading (eps : ℝ) (endsOf T [e] [w] [readAgainst (m.outs n x.1)]) = _
  rw [show endsOf T [e] [w] [readAgainst (m.outs n x.1)] = [doneTo l (readAgainst (m.outs n x.1))] by simp [endsOf, l],
    of_one_it_is_the_bill_less_half_the_whole]
  push_cast; ring

end

section

open APFSib.K2OnTheOccupant

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

variable {n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e)

variable (m : Made)

/-- What can follow a state hangs on what it reads and on the records kept, and on nothing else. -/
theorem what_reads_alike_is_followed_alike : ∀ {a b : ℕ} (v : Word Fr a b) (x x' : StM m a),
    readAgainst (m.outs a x.1) = readAgainst (m.outs a x'.1) → x.2 = x'.2 →
      (∃ y, Executes (stepAny m) v x y) → ∃ y, Executes (stepAny m) v x' y
  | _, _, Word.nil _, _, x', _, _, _ => ⟨x', rfl⟩
  | _, _, Word.cons (Fr.hold h) v, x, x', e, k, he => by
      obtain ⟨y, z, ⟨hz, hk⟩, r⟩ := he
      have e' : readAgainst (m.outs _ (m.act _ h x.1)) = readAgainst (m.outs _ (m.act _ h x'.1)) := by
        rw [m.acts, m.acts]; exact holds_read_alike h _ _ e
      obtain ⟨y', r'⟩ := what_reads_alike_is_followed_alike v z (m.act _ h x'.1, ru.left x'.2 h (readAgainst (m.outs _ x'.1))) (by rw [hz]; exact e')
        (by rw [hz]; show ru.left x.2 h _ = _; rw [k, e]) ⟨y, r⟩
      exact ⟨y', _, ⟨rfl, by rw [← k, ← e]; exact hk⟩, r'⟩
  | _, _, Word.cons (Fr.draw o) v, x, x', e, k, he => by
      obtain ⟨y, z, ⟨hz, ht⟩, r⟩ := he
      obtain ⟨y', r'⟩ := what_reads_alike_is_followed_alike v z (x'.1, ru.drew x'.2 o (readAgainst (m.outs _ x'.1))) (by rw [hz]; exact e)
        (by rw [hz]; show ru.drew x.2 o _ = _; rw [k, e]) ⟨y, r⟩
      exact ⟨y', _, ⟨rfl, by rw [← e]; exact ht⟩, r'⟩

theorem what_runs_after_holds (l : List (Hold n)) (v : Word Fr n n) (x : StM m n) (hx : x.2 = ∅) :
    (∃ y, Executes (stepAny m) (after l v) x y) ↔ ∃ z : StM m n, z.2 = ∅ ∧
      readAgainst (m.outs n z.1) = doneTo l (readAgainst (m.outs n x.1)) ∧ ∃ y, Executes (stepAny m) v z y := by
  constructor
  · intro h
    induction l generalizing x with
    | nil => exact ⟨x, hx, rfl, h⟩
    | cons a l ih =>
        obtain ⟨y, z, ⟨hz, _⟩, r⟩ := h
        obtain ⟨z', h1, h2, h3⟩ := ih z (by rw [hz]; show ru.left x.2 _ _ = ∅; rw [hx]; exact ru.none _ _) ⟨y, r⟩
        refine ⟨z', h1, ?_, h3⟩
        rw [h2, hz]
        show doneTo l (readAgainst (m.outs n (m.act n (lift a) x.1))) = doneTo l (a.act (readAgainst (m.outs n x.1)))
        rw [m.acts, a_lifted_hold_acts_on_the_readings]
  · rintro ⟨z, h1, h2, y, r⟩
    obtain ⟨z', h1', h2', h3'⟩ := holds_run m l x hx
    obtain ⟨y', r'⟩ := what_reads_alike_is_followed_alike m v z z' (by rw [h2, h2']) (by rw [h1, h1']) ⟨y, r⟩
    exact ⟨y', h3' v y' r'⟩

include heps hT in
/-- **4. Completed-record totality.** Two closed runs score alike in every completed experiment exactly when, from every
preparation, every process of the context that can follow the one can follow the other, whatever holds it does and
whatever records it draws. The records that such a process keeps, and its bill, are its own drawings either way. So every
difference that a record can show is shown by a completed score. -/
theorem completed_record_totality (w w' : List (RMove n)) :
    (∀ e p, runScore eps T [e] [w] [p] = runScore eps T [e] [w'] [p]) ↔
      ∀ (v : Word Fr n n) (x : StM m n), x.2 = ∅ →
        ((∃ y, Executes (stepAny m) (after (holdsOf w) v) x y) ↔ ∃ y, Executes (stepAny m) (after (holdsOf w') v) x y) := by
  have k := strongly_equivalent_exactly_when_scored_alike eps heps T hT [w] [w']
  have num : ∀ w : List (RMove n), runNum [w] = ract w := fun w => by simp [runNum]
  rw [← k.1, k.2, num, num]
  constructor
  · intro h v x hx
    rw [what_runs_after_holds m _ _ _ hx, what_runs_after_holds m _ _ _ hx]
    have : ∀ o, doneTo (holdsOf w) o = doneTo (holdsOf w') o := fun o => phases_tell_all (by
      rw [a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does, h])
    rw [this]
  · intro h
    refine the_scores_tell_maps_apart _ _ fun e p => ?_
    have same : ∀ o, doneTo (holdsOf w) o = doneTo (holdsOf w') o := by
      have half : ∀ a b : List (RMove n), (∀ (v : Word Fr n n) (x : StM m n), x.2 = ∅ →
          (∃ y, Executes (stepAny m) (after (holdsOf a) v) x y) → ∃ y, Executes (stepAny m) (after (holdsOf b) v) x y) →
          ∀ o i, doneTo (holdsOf a) o i = true → doneTo (holdsOf b) o i = true := by
        intro a b hab o i hi
        obtain ⟨x, hx⟩ := m.every n (place o)
        have rx : readAgainst (m.outs n x) = o := by rw [hx, every_combination_is_held]
        obtain ⟨z, h1, h2, _⟩ := holds_run m (holdsOf a) (x, ∅) rfl
        have := hab (Word.cons (Fr.draw i) (Word.nil n)) (x, ∅) rfl ((what_runs_after_holds m _ _ _ rfl).2
          ⟨z, h1, h2, _, _, ⟨rfl, by rw [h2]; show doneTo _ (readAgainst (m.outs n x)) i = true; rw [rx]; exact hi⟩, rfl⟩)
        obtain ⟨z', _, h2', y, u, ⟨_, ht⟩, _⟩ := (what_runs_after_holds m _ _ _ rfl).1 this
        rw [h2'] at ht
        rwa [← rx]
      intro o; funext i
      have a := half w w' (fun v x hx => (h v x hx).1) o i
      have b := half w' w (fun v x hx => (h v x hx).2) o i
      cases h1 : doneTo (holdsOf w) o i <;> cases h2 : doneTo (holdsOf w') o i <;> simp_all
    have := a_run_does_what_its_matrix_does w p
    rw [same, a_run_does_what_its_matrix_does] at this
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk, this]

end

section

open APFSib.K2OnTheOccupant

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open scoped ComplexOrder

variable {n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e)

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

include hT hC in
/-- **3. For one preparation and one run it is a share of a bill.** Prepare `x`, do the run, and run the test of `x`. The
run is there, inside the capacity, and what it pays, over the whole bill, is what `x` returns to the run. -/
theorem what_one_preparation_returns_is_the_share_of_the_whole_bill (he : 0 < e) (hn : 1 ≤ n) (w : List (RMove n))
    (x : StM m n) (hx : x.2 = ∅) :
    let p := readAgainst (m.outs n x.1)
    let l := holdsOf w ++ T p
    CtAny m e C n x ⟨n, testWord l (marked (doneTo l p))⟩ ∧
      returned (e : ℝ) T [p] [w] = (calibration e n (resource n ⟨n, testWord l (marked (doneTo l p))⟩) : ℝ) /
        (calibration e n (resource n (whole n).val) : ℝ) := by
  intro p l
  obtain ⟨_, h2, h3⟩ := each_closed_experiment_is_one_run m e C hC T hT p w x hx
  obtain ⟨_, _, h4⟩ := each_closed_experiment_is_one_run m e C hC T hT p [] x hx
  refine ⟨h2, ?_⟩
  have en : (0 : ℝ) < e := by exact_mod_cast he
  have nn : (0 : ℝ) < n := by exact_mod_cast hn
  have full : runScore (e : ℝ) T [p] [[]] [p] = e * n := by
    rw [h4]
    have t : marked (doneTo (holdsOf [] ++ T p) (readAgainst (m.outs n x.1))) = Finset.univ := by
      show marked (doneTo (T p) p) = _
      rw [hT p]; ext i; simp [marked]
    rw [t, bill, testWord_draws, the_whole_reading_costs_two_epsilon_a_ring]
    simp [Finset.card_univ]; ring
  have wb : (calibration e n (resource n (whole n).val) : ℝ) = 2 * (e * n) := by
    rw [the_whole_reading_costs_two_epsilon_a_ring]; push_cast; ring
  unfold returned
  rw [full, h3, wb]
  simp only [List.length_cons, List.length_nil]
  field_simp
  push_cast
  ring

end

section

open APFSib.K2FixedClose

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant

variable {n : ℕ}

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

include hC in
/-- **2. One fixed close for every preparation.** Start at the seat, prepare through `b`, do the run `w`, go back through
`b`, and draw what then reads marked. The loop is there, inside the capacity. What it pays, over the whole bill, is the
reading of the run's effect at the state that `b` prepares. Only the preparation, and the same way back, hang on the
state. The start, the run asked about, and the close are the same for all. -/
theorem one_fixed_close (he : 0 < e) (hn : 1 ≤ n) (b w : List (RMove n)) :
    let p := doneTo (holdsOf b) fun _ => true
    let S := marked (doneTo (loop b w) fun _ => true)
    CtAny m e C n (seatM m n) ⟨n, testWord (loop b w) S⟩ ∧
      (calibration e n (resource n ⟨n, testWord (loop b w) S⟩) : ℝ) / (calibration e n (resource n (whole n).val) : ℝ) =
        stateOf ⟨[p], a_single_preparation_is_not_nothing hn p⟩ (effect w) := by
  intro p S
  have seat : readAgainst (m.outs n (seatM m n).1) = fun _ => true := funext fun o => seatM_reads m n o
  have ct := (the_completed_run m e C hC (loop b w) (seatM m n) rfl).2.1
  rw [seat] at ct
  refine ⟨ct, ?_⟩
  obtain ⟨x, hx⟩ := m.every n (place p)
  have rx : readAgainst (m.outs n x) = p := by rw [hx, every_combination_is_held]
  let T : Outs n → List (Hold n) := fun o => [toSeat o]
  have hT : ∀ o, Tests (T o) o := every_reading_has_a_test
  have share := (what_one_preparation_returns_is_the_share_of_the_whole_bill T hT m e C hC he hn w (x, ∅) rfl).2
  simp only [rx] at share
  have en : (0 : ℝ) < e := by exact_mod_cast he
  have c : (marked (doneTo (holdsOf w ++ T p) p)).card = S.card := by
    show _ = (marked (doneTo (loop b w) fun _ => true)).card
    rw [loop, doneTo_append, doneTo_append, doneTo_append, what_reads_marked_at_the_end _ _ _ (hT p),
      what_reads_marked_at_the_end _ _ _ (the_test_is_the_preparation_walked_back b)]
  have cal : calibration e n (resource n ⟨n, testWord (loop b w) S⟩) =
      calibration e n (resource n ⟨n, testWord (holdsOf w ++ T p) (marked (doneTo (holdsOf w ++ T p) p))⟩) := by
    rw [bill, bill, testWord_draws, testWord_draws, c]
  rw [← effectOf_one, ← (what_is_returned_is_the_states_reading (e : ℝ) en T hT ⟨[p], a_single_preparation_is_not_nothing hn p⟩ [w] (by simp)).1,
    share, cal]

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

end

section

open APFSib.K2FixedClose

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant

open scoped ComplexOrder

variable {n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

include hC hT in
/-- **4. For one preparation the question is a share of whole bills.** Let `S` have as many runs as the question's
reference. What is paid is exactly the bills of its completed runs, each of them there and inside the capacity, and what
it is over is that many whole bills. So of two strongly equivalent families with that many runs, the bills come to the same. -/
theorem for_one_preparation_it_is_a_share_of_whole_bills (S : List (List (RMove n)))
    (x : StM m n) (hx : x.2 = ∅) :
    let p := readAgainst (m.outs n x.1)
    (∀ w ∈ S, CtAny m e C n x ⟨n, testWord (holdsOf w ++ T p) (marked (doneTo (holdsOf w ++ T p) p))⟩) ∧
      paidAt (e : ℝ) T S.length [p] S = (S.map (billOf e T p)).sum ∧
      paidAt (e : ℝ) T S.length [p] (reference n S.length) = S.length * (calibration e n (resource n (whole n).val) : ℝ) ∧
      shareAt (e : ℝ) T S.length [p] S = (S.map (billOf e T p)).sum / (S.length * (calibration e n (resource n (whole n).val) : ℝ)) := by
  intro p
  have one : ∀ w, CtAny m e C n x ⟨n, testWord (holdsOf w ++ T p) (marked (doneTo (holdsOf w ++ T p) p))⟩ ∧
      runScore (e : ℝ) T [p] [w] [p] = billOf e T p w - (calibration e n (resource n (whole n).val) : ℝ) / 2 := fun w =>
    (each_closed_experiment_is_one_run m e C hC T hT p w x hx).2
  have wb : (calibration e n (resource n (whole n).val) : ℝ) = 2 * (e * n) := by
    rw [the_whole_reading_costs_two_epsilon_a_ring]; push_cast; ring
  have size : twoEnded (famNum [p]) (famNum [p]) 1 = n := by
    have h := the_score_counts_what_is_read_alike p p
    have a : alike p p = 2 * n := by simp [alike, Finset.card_univ, mul_comm]
    rw [a, score_eq] at h
    simp only [famNum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, twoEnded, LinearMap.coe_mk, AddHom.coe_mk,
      one_mulVec, dotProduct, Complex.re_sum, Pi.star_apply]
    push_cast at h; linarith
  have paid : ∀ S : List (List (RMove n)), paidAt (e : ℝ) T S.length [p] S = (S.map (billOf e T p)).sum := by
    intro S
    induction S with
    | nil => rw [paidAt_eq _ T hT]; simp [runNum]
    | cons w S ih =>
        rw [paidAt_eq _ T hT, size] at ih ⊢
        have s := (one w).2
        rw [runScore_eq _ T hT, wb, show runNum [w] = ract w by simp [runNum]] at s
        rw [List.map_cons, List.sum_cons, ← ih, show runNum (w :: S) = ract w + runNum S from rfl, map_add]
        push_cast [List.length_cons]
        linarith
  have ref : paidAt (e : ℝ) T S.length [p] (reference n S.length) = S.length * (calibration e n (resource n (whole n).val) : ℝ) := by
    rw [paidAt_eq _ T hT, reference_num, map_smul, size, smul_eq_mul, wb]; ring
  exact ⟨fun w _ => (one w).1, paid S, ref, by rw [shareAt, paid, ref]⟩

include hC hT in
/-- **K2's clauses on the rebuilt occupant, with every question carrying its own reference.** As `K2_on_the_rebuilt_occupant`,
with what is returned to a family of runs put right after Auditor 281. -/
theorem K2_for_any_rule (he : 0 < e) (hn : 2 ≤ n) :
    -- the closed-boundary architecture
    (∀ W : Word Fr n n, ((∀ x : StM m n, x.2 = ∅ → ∃ y, Executes (stepAny m) W x y) ↔ resource n ⟨n, W⟩ = ∅) ∧
      (resource n ⟨n, W⟩ = ∅ → ∃ H : Hold (n + 1), (∀ x y : StM m n, Executes (stepAny m) W x y → m.outs n y.1 = H.act (m.outs n x.1)) ∧
        (RespectsMerging H ↔ ∃ w : List (RMove n), ∀ x y : StM m n, Executes (stepAny m) W x y →
          readAgainst (m.outs n y.1) = doneTo (holdsOf w) (readAgainst (m.outs n x.1))))) ∧
    -- strong contextual congruence
    (∀ S S' : List (List (RMove n)), StrongEq (e : ℝ) T S S' →
      (∀ V Un, StrongEq (e : ℝ) T (through V S Un) (through V S' Un)) ∧
        ∀ R R', StrongEq (e : ℝ) T R R' → StrongEq (e : ℝ) T (S ++ R) (S' ++ R')) ∧
    -- completed-record context totality
    (∀ w w' : List (RMove n), (∀ o p, runScore (e : ℝ) T [o] [w] [p] = runScore (e : ℝ) T [o] [w'] [p]) ↔
      ∀ (v : Word Fr n n) (x : StM m n), x.2 = ∅ →
        ((∃ y, Executes (stepAny m) (after (holdsOf w) v) x y) ↔ ∃ y, Executes (stepAny m) (after (holdsOf w') v) x y)) ∧
    (∀ S S' : List (List (RMove n)), (∀ o p, runScore (e : ℝ) T [o] S [p] = runScore (e : ℝ) T [o] S' [p]) ↔
      ∀ P i, oriented (endsAfter S P) i = oriented (endsAfter S' P) i) ∧
    -- linear score separation, and the full involutive readout quotient
    (∀ X : Formal n, X ∈ nullCont (e : ℝ) T ↔ X ∈ nullScore (e : ℝ)) ∧
    (Function.Surjective (mat n) ∧ (∀ X, mat n X = 0 ↔ X ∈ nullCont (e : ℝ) T) ∧ (∀ X, mat n (walkBack n X).unop = (mat n X)ᴴ)) ∧
    -- every question descends to the strong classes, of the runs and of the preparations
    (∀ (L : ℕ) (S S' : List (List (RMove n))), StrongEq (e : ℝ) T S S' → ∀ P P' : List (Outs n), (∀ i, oriented P i = oriented P' i) →
      shareAt (e : ℝ) T L P S = shareAt (e : ℝ) T L P' S' ∧ effectAt L S = effectAt L S') ∧
    -- it is the state's reading of its effect, and may be asked exactly where that is sound
    (∀ L, 1 ≤ L → ∀ S : List (List (RMove n)), (∀ P : Prep n, shareAt (e : ℝ) T L P.1 S = stateOf P (effectAt L S)) ∧
      ((∀ P : Prep n, 0 ≤ shareAt (e : ℝ) T L P.1 S ∧ shareAt (e : ℝ) T L P.1 S ≤ 1) ↔
        (effectAt L S).PosSemidef ∧ (1 - effectAt L S).PosSemidef) ∧
      ((∃ S', StrongEq (e : ℝ) T S S' ∧ S'.length ≤ L) → (effectAt L S).PosSemidef ∧ (1 - effectAt L S).PosSemidef)) ∧
    -- physical realization: one loop from the seat with one close; a share of whole bills; every self-adjoint class
    (∀ b w : List (RMove n), CtAny m e C n (seatM m n) ⟨n, testWord (loop b w) (marked (doneTo (loop b w) fun _ => true))⟩ ∧
      (calibration e n (resource n ⟨n, testWord (loop b w) (marked (doneTo (loop b w) fun _ => true))⟩) : ℝ) /
          (calibration e n (resource n (whole n).val) : ℝ) =
        stateOf ⟨[doneTo (holdsOf b) fun _ => true], a_single_preparation_is_not_nothing (le_trans one_le_two hn) _⟩ (effectAt 1 [w])) ∧
    (∀ S : List (List (RMove n)), S ≠ [] → ∀ x : StM m n, x.2 = ∅ → let p := readAgainst (m.outs n x.1)
      shareAt (e : ℝ) T S.length [p] S = (S.map (billOf e T p)).sum / (S.length * (calibration e n (resource n (whole n).val) : ℝ))) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℂ, Aᴴ = A → A ∈ Submodule.span ℝ (Set.range fun w : List (RMove n) => effectAt 1 [w])) ∧
    -- the certain effect
    ((∀ L, 1 ≤ L → effectAt L (reference n L) = 1 ∧ ∀ P : Prep n, shareAt (e : ℝ) T L P.1 (reference n L) = 1) ∧
      (∀ E : Matrix (Fin n) (Fin n) ℂ, Eᴴ = E → (∀ P : Prep n, stateOf P E = 1) → E = 1) ∧
      ∀ p : Outs n, testWord (T p) (marked (doneTo (T p) p)) ≠ Word.nil n) ∧
    -- order soundness
    (∀ E : Matrix (Fin n) (Fin n) ℂ, Eᴴ = E → (∀ P : Prep n, 0 ≤ stateOf P E ∧ stateOf P E ≤ 1) → E.PosSemidef ∧ (1 - E).PosSemidef) ∧
    -- every state extends to a positive unital one, by one density
    ∀ L : List (Prep n), L ≠ [] → stateOfMany L 1 = 1 ∧ (∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef → 0 ≤ stateOfMany L A) ∧
      (densityOfMany L).PosSemidef ∧ (densityOfMany L).trace = 1 ∧ ∀ X, stateOfMany L X = (densityOfMany L * X).trace.re := by
  have en : (0 : ℝ) < e := by exact_mod_cast he
  have h1 : 1 ≤ n := le_trans one_le_two hn
  have one := (which_effects_are_asked (n := n)).1
  refine ⟨fun W => ⟨(a_process_follows_every_preparation_exactly_when_it_keeps_no_record m W).1,
      the_closed_processes_of_merged_families_are_the_runs m hn W⟩,
    strong_equivalence_is_a_congruence _ en T hT, completed_record_totality _ en T hT m,
    completed_record_totality_of_families _ en T hT, linear_score_separation _ en T hT,
    ⟨mat_onto, (the_closed_readout_quotient _ en T hT).2.1, the_adjoint_is_the_walk_back⟩,
    fun L S S' h P P' hP => ⟨(a_question_descends _ en T hT L S S' h P P' hP).2.1, (a_question_descends _ en T hT L S S' h P P' hP).2.2.1⟩,
    fun L hL S => ⟨fun P => (a_question_is_the_states_reading _ en T hT L hL P S).2, where_a_question_may_be_asked _ en T hT L hL S⟩,
    fun b w => by rw [one]; exact one_fixed_close m e C hC he h1 b w,
    fun S _ x hx => (for_one_preparation_it_is_a_share_of_whole_bills T hT m e C hC S x hx).2.2.2,
    fun A hA => by simp only [one]; exact every_self_adjoint_class_is_run.1 A hA,
    ⟨fun L hL => ⟨?_, fun P => ?_⟩, (the_certain_effect _ en T hT).2.2.1,
      fun p => (the_certain_effect_is_not_the_identity_channel T hT e h1 p).2.2.2.2⟩,
    order_soundness.1, fun L hL => ?_⟩
  · have l0 : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
    rw [effectAt, reference_num, conjTranspose_smul, conjTranspose_one, star_trivial, ← two_smul ℝ, smul_smul, smul_smul, ← add_smul]
    rw [show (1 / 2 : ℝ) + 1 / (4 * L) * 2 * L = 1 by field_simp; norm_num, one_smul]
  · exact div_self (a_question_is_the_states_reading _ en T hT L hL P []).1.ne'
  · obtain ⟨a, b, c, d, f, _⟩ := every_state_extends_to_a_positive_one L hL
    exact ⟨a, b, c, d, f⟩

end

section

open APFSib.K4OnTheOccupant

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

open scoped Kronecker ComplexOrder

variable {m n : ℕ}

/-- **20. The two members' runs and a test are one run of the context, in either order.** Take a state of the occupant with no
record kept that reads as the pair `a, b`. Run the first member, run the second, run any test, and draw what then reads
marked. Or run the second first. Each is one word of the context, and it is allowed there. The records drawn are the same, those of
the test on the pair of the two members' ends, and so is the bill. -/
theorem either_order_is_one_run_of_the_context (M : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)
    (a : Outs m) (b : Outs n) (w : List (RMove m)) (w' : List (RMove n)) (t : List (Hold (m * n))) :
    let l := holdsOf (firstRun n w) ++ (holdsOf (secondRun m w') ++ t)
    let l' := holdsOf (secondRun m w') ++ (holdsOf (firstRun n w) ++ t)
    let S := marked (doneTo t (across (doneTo (holdsOf w) a) (doneTo (holdsOf w') b)))
    (∃ x : StM M (m * n), x.2 = ∅ ∧ readAgainst (M.outs (m * n) x.1) = across a b) ∧
      ∀ x : StM M (m * n), x.2 = ∅ → readAgainst (M.outs (m * n) x.1) = across a b →
        (∃ y : StM M (m * n), Executes (stepAny M) (testWord l S) x y ∧ drawn (testWord l S) = S) ∧ CtAny M e C (m * n) x ⟨m * n, testWord l S⟩ ∧
        (∃ y : StM M (m * n), Executes (stepAny M) (testWord l' S) x y ∧ drawn (testWord l' S) = S) ∧ CtAny M e C (m * n) x ⟨m * n, testWord l' S⟩ ∧
        resource (m * n) ⟨m * n, testWord l S⟩ = resource (m * n) ⟨m * n, testWord l' S⟩ ∧
        calibration e (m * n) (resource (m * n) ⟨m * n, testWord l S⟩) = e * S.card := by
  intro l l' S
  refine ⟨?_, fun x hx hr => ?_⟩
  · obtain ⟨x, hx⟩ := M.every (m * n) (place (across a b))
    exact ⟨(x, ∅), rfl, by rw [hx, every_combination_is_held]⟩
  · have r := the_members_runs_on_a_pair (m := m) (n := n) w w'
    have e1 : doneTo l (across a b) = doneTo t (across (doneTo (holdsOf w) a) (doneTo (holdsOf w') b)) := by
      show doneTo (_ ++ (_ ++ _)) _ = _
      rw [doneTo_append, doneTo_append, (r.1 _ _).1, (r.1 _ _).2]
    have e2 : doneTo l' (across a b) = doneTo t (across (doneTo (holdsOf w) a) (doneTo (holdsOf w') b)) := by
      show doneTo (_ ++ (_ ++ _)) _ = _
      rw [doneTo_append, doneTo_append, (r.1 _ _).2, (r.1 _ _).1]
    have h1 := the_completed_run M e C hC l x hx
    have h2 := the_completed_run M e C hC l' x hx
    rw [hr, e1] at h1
    rw [hr, e2] at h2
    obtain ⟨⟨_, y, _, _, y1, y2, _⟩, c1, b1⟩ := h1
    obtain ⟨⟨_, y', _, _, y1', y2', _⟩, c2, _⟩ := h2
    refine ⟨⟨y, y1, y2⟩, c1, ⟨y', y1', y2'⟩, c2, ?_, b1⟩
    unfold resource
    rw [kept_is_drawn, kept_is_drawn, testWord_draws, testWord_draws]

variable (eps : ℝ) (T₁ : Outs m → List (Hold m)) (h₁ : ∀ o, Tests (T₁ o) o)
  (T : Outs (m * n) → List (Hold (m * n))) (hT : ∀ o, Tests (T o) o)

end

section

open APFSib.K3OnTheOccupant

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

/-- **1. Go by a run and walk it back, either way about: it is the same object again, and no record was kept.** -/
theorem a_run_walked_back_is_the_same_object (m : Made) (e : NNReal) (C : ℕ → NNReal) (w : List (RMove n)) (x : StM m n) (hx : x.2 = ∅) :
    ∀ l ∈ [w ++ rwalkBack w, rwalkBack w ++ w], ∃ y : StM m n, Executes (stepAny m) (after (holdsOf l) (Word.nil n)) x y ∧ y.2 = ∅ ∧
      drawn (after (holdsOf l) (Word.nil n)) = ∅ ∧ APFB01.physicalClass (CtAny m e C n) y = APFB01.physicalClass (CtAny m e C n) x := by
  intro l hl
  have h : ract l = 1 := by
    have u := ract_unitary w
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · rw [ract_app, ract_back]; exact mul_eq_one_comm.1 u
    · rw [ract_app, ract_back]; exact u
  obtain ⟨z, h1, h2, h3⟩ := holds_run m (holdsOf l) x hx
  refine ⟨z, h3 _ z rfl, h1, by rw [after_draws]; rfl, what_reads_alike_is_one_object m e C z x h1 hx ?_⟩
  rw [h2]; apply phases_tell_all; rw [a_run_does_what_its_matrix_does, h, one_mulVec]

end

section

open APFSib.K3OnTheOccupant

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ} (m : Made) (e : NNReal) (C : ℕ → NNReal) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

/-- **A common knock of all the rings, ring 0 with them, leaves the object itself.** -/
theorem a_common_knock_of_all_the_rings_is_the_same_object (k : ℕ) (x y : StM m n) (hx : x.2 = ∅) (hy : y.2 = ∅)
    (h : m.outs n y.1 = cknock^[k] (m.outs n x.1)) : APFB01.physicalClass (CtAny m e C n) y = APFB01.physicalClass (CtAny m e C n) x :=
  what_reads_alike_is_one_object m e C y x hy hx (by rw [h, reading_after_any_common_knocks])

include hT in
/-- **K3's clauses, together, on the rebuilt occupant.** Held rings made of anything, two or more read against ring 0; `e`
the least cost; any choice of a test for each reading. The circle is read to any fineness, as a closure. -/
theorem K3_on_the_rebuilt_occupant (he : 0 < e) (hn : 2 ≤ n) :
    -- 14. the loops: a family that its walk back undoes, to every completed score; a run walked back is the same object, for nothing
    ((∀ L S, IsLoop (e : ℝ) T L S ↔ LoopNum L S) ∧
      (∀ (w : List (RMove n)) (x : StM m n), x.2 = ∅ → ∀ l ∈ [w ++ rwalkBack w, rwalkBack w ++ w], ∃ y : StM m n,
        Executes (stepAny m) (after (holdsOf l) (Word.nil n)) x y ∧ y.2 = ∅ ∧ drawn (after (holdsOf l) (Word.nil n)) = ∅ ∧
          APFB01.physicalClass (CtAny m e C n) y = APFB01.physicalClass (CtAny m e C n) x) ∧
      (∀ Un : Mt n, Un ∈ LoopTurns n ↔ ∃ V ∈ loopGroup n, (V : Mt n) = Un) ∧ ∀ A B : loopGroup n, ∃! D : loopGroup n, D * A = B) ∧
    -- 15. walking back is the ledger adjoint and the inverse; loops keep the ledger form; and the form is positive
    ((∀ L S, LoopNum (n := n) L S → turnOf L (back S) = (turnOf L S)ᴴ ∧ turnOf L (back S) * turnOf L S = 1 ∧
        turnOf L S * turnOf L (back S) = 1 ∧ (∀ x y, twoEnded (turnOf L S *ᵥ x) (turnOf L S *ᵥ y) 1 = twoEnded x y 1) ∧
        ∀ x y, twoEnded (turnOf L S *ᵥ x) y 1 = twoEnded x (turnOf L (back S) *ᵥ y) 1) ∧
      ∀ x : Fin n → ℂ, x ≠ 0 → 0 < twoEnded x x 1) ∧
    -- 13. the carrier of one ring is its first jet: the signed count, and its rate of change, which is the count after a knock
    (∀ r : Fin n,
      (∀ P : List (Outs n), signedCount r (P.map cknock) = shown (Complex.I * famNum P r) ∧
        HasDerivAt (fun t : ℝ => shown (Complex.exp (t * Complex.I) * famNum P r)) (signedCount r (P.map cknock)) 0 ∧
        shown (Complex.exp ((0 : ℝ) * Complex.I) * famNum P r) = signedCount r P) ∧
      (∀ P Q : List (Outs n), famNum P r = famNum Q r ↔
        signedCount r P = signedCount r Q ∧ signedCount r (P.map cknock) = signedCount r (Q.map cknock)) ∧
      (∀ f : ℂ →ₗ[ℝ] ℝ, ∃ x : ℂ, x ≠ 0 ∧ f x = 0) ∧
      ∃ p q : Outs n, signedCount r [p] = signedCount r [q] ∧ signedCount r ([p].map cknock) ≠ signedCount r ([q].map cknock)) ∧
    -- 13. recombination: whatever turn of one ring against the others a loop makes, but none, some later question sees it
    (∀ (r : Fin n) (z : ℂ), z ≠ 1 → ∀ L S, LoopNum L S → turnOf L S = turnOne r z → ∃ (P : List (Outs n)) (q : List (RMove n)),
      shareAt (e : ℝ) T 1 (endsAfter S P) [q] ≠ shareAt (e : ℝ) T 1 P [q]) ∧
    -- 16. the loops act on the pairs, and faithfully: two act alike exactly when no completed score tells them apart
    ((∀ (S : List (List (RMove n))) (P : List (Outs n)), famNum (endsAfter S P) = runNum S *ᵥ famNum P) ∧
      ∀ (L L' : ℕ) (S S' : List (List (RMove n))), 1 ≤ L → 1 ≤ L' →
        (turnOf L S = turnOf L' S' ↔ StrongEq (e : ℝ) T (copies L' S) (copies L S'))) ∧
    -- 17. the image: one ring's turns close to the whole circle, which is all that keeps the pair's size and way round;
    -- the loops of the whole context close to all the unitary turns
    ((∀ r : Fin n, closure {z | SectorTurn r z} = Metric.sphere (0 : ℂ) 1 ∧ closure {z | turnOne r z ∈ LoopTurns n} = Metric.sphere (0 : ℂ) 1) ∧
      (∀ A : ℂ →ₗ[ℝ] ℂ, (∀ x, ‖A x‖ = ‖x‖) → (∃ u : ℂ, ‖u‖ = 1 ∧ ∀ x, A x = u * x) ∨ ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ x, A x = u * star x) ∧
      closure (LoopTurns n) = {Un : Mt n | Unᴴ * Un = 1} ∧ ∀ k, 1 ≤ k → ((3 + 4 * Complex.I) / 5 : ℂ) ^ k ≠ 1) ∧
    -- 18. connected: the closures are joined by paths, and the loops themselves by steps as small as wanted
    ((∀ r : Fin n, IsPathConnected (closure {z | SectorTurn r z})) ∧ IsPathConnected (closure (LoopTurns n)) ∧
      ∀ Un ∈ LoopTurns n, ∀ d : ℝ, 0 < d → ∃ (N : ℕ) (c : ℕ → Mt n), c 0 = 1 ∧ c N = Un ∧ (∀ k, c k ∈ LoopTurns n) ∧
        ∀ k, k < N → ∀ i j, ‖c (k + 1) i j - c k i j‖ < d) ∧
    -- 19. one orientation: carried by any loop from ring to ring, a turn keeps its way round
    (∀ (r s : Fin n) (L : ℕ) (S : List (List (RMove n))), LoopNum L S → ∀ c : ℂ, turnOf L S *ᵥ Pi.single r 1 = c • Pi.single s 1 →
      ∀ z, turnOf L S * turnOne r z * turnOf L (back S) = turnOne s z) ∧
    -- 20. naturality: a common turn goes through every family, and a common knock through every closed process that respects merging
    ((∀ (z : ℂ) (L : ℕ) (Z : List (List (RMove n))), turnOf L Z = z • 1 → 1 ≤ L → ∀ S, StrongEq (e : ℝ) T (then_ Z S) (then_ S Z)) ∧
      (∀ H : Hold (n + 1), RespectsMerging H → ∀ o : Outs (n + 1),
        readAgainst (H.act (place (cknock (readAgainst o)))) = cknock (readAgainst (H.act o)))) ∧
    -- 21. the single knocks and exchanges generate the whole readout, which is one block of complex matrices
    (Algebra.adjoin ℝ (Set.range (rmat (n := n))) = ⊤ ∧ Function.Surjective (mat n) ∧ ∀ X, mat n X = 0 ↔ X ∈ nullCont (e : ℝ) T) ∧
    -- 22, 23. the common knock is in the readout, central, squares to minus one, its walk back is minus it, and the readout is closed under it
    (∃ j : List (RMove n), (∀ o, doneTo (holdsOf j) o = cknock o) ∧ mat n (run j) = Complex.I • 1 ∧
      (∀ X, run j * X - X * run j ∈ nullCont (e : ℝ) T) ∧ (run j * run j + 1 ∈ nullCont (e : ℝ) T) ∧
      ((walkBack n (run j)).unop + run j ∈ nullCont (e : ℝ) T) ∧ ∀ X, mat n (run j * X) = Complex.I • mat n X) ∧
    -- 24. no question sees a common turn, though a two-ended score tells it from doing nothing; and a common knock of all the
    -- rings, ring 0 with them, leaves the object itself
    ((∀ (z : ℂ) (L : ℕ) (S : List (List (RMove n))), LoopNum L S → turnOf L S = z • 1 →
        (∀ N : ℕ, 1 ≤ N → ∀ P : List (Outs n), famNum P ≠ 0 → ∀ Q, shareAt (e : ℝ) T N (endsAfter S P) Q = shareAt (e : ℝ) T N P Q) ∧
          (z ≠ 1 → ∃ o p, runScore (e : ℝ) T [o] S [p] ≠ runScore (e : ℝ) T [o] (reference n L) [p])) ∧
      ∀ (k : ℕ) (x y : StM m n), x.2 = ∅ → y.2 = ∅ → m.outs n y.1 = cknock^[k] (m.outs n x.1) →
        APFB01.physicalClass (CtAny m e C n) y = APFB01.physicalClass (CtAny m e C n) x) := by
  have en : (0 : ℝ) < e := by exact_mod_cast he
  have h1 : 1 ≤ n := le_trans one_le_two hn
  have cl := the_loops_close_to_all_unitary_turns (n := n) h1
  obtain ⟨j, j1, j2, j3, j4, j5, j6, _, _⟩ := the_quarter_turn_descends (e : ℝ) en T hT
  refine ⟨⟨loop_iff _ en T hT, fun w x hx => a_run_walked_back_is_the_same_object m e C w x hx, fun Un => ?_, any_two_loops_differ_by_one⟩,
    ⟨a_loop_keeps_the_ledger_form, the_ledger_form_is_positive⟩, the_first_jet_of_a_ring,
    fun r z hz L S hS h => a_later_test_sees_every_turn_of_one_ring hn _ en T hT r z hz L S hS h,
    ⟨endsAfter_num, loops_turn_alike_exactly_when_no_score_tells _ en T hT⟩,
    ⟨fun r => ⟨(the_circle_of_one_ring r).1, (one_ring_turned_against_the_others r).2⟩, what_keeps_the_size_of_the_pair, cl, the_gate_never_comes_back⟩,
    ⟨fun r => (the_circle_of_one_ring r).2, by rw [cl]; exact all_unitary_turns_are_joined h1, loops_are_joined_by_steps_as_small_as_wanted h1⟩,
    fun r s L S h c hc z => a_turn_carried_to_another_ring_keeps_its_way_round r s L S h c hc z,
    ⟨fun z L Z hz hL S => a_common_turn_goes_through_every_family e T hT he z L Z hz hL S, fun H hH => (every_closed_process_keeps_the_way_round hn H hH).1⟩,
    ⟨the_moves_generate, mat_onto, (the_closed_readout_quotient _ en T hT).2.1⟩, ⟨j, j1, j2, j3, j4, j5, j6⟩,
    ⟨fun z L S hS hz => no_question_sees_a_common_turn h1 _ en T hT z L S hS hz,
      fun k x y hx hy h => a_common_knock_of_all_the_rings_is_the_same_object m e C k x y hx hy h⟩⟩
  constructor
  · rintro ⟨L, S, h, rfl⟩
    exact ⟨⟨turnOf L S, mem_unitaryGroup_iff'.2 (turnOf_unitary L S h)⟩, ⟨L, S, h, rfl⟩, rfl⟩
  · rintro ⟨V, ⟨L, S, h, hV⟩, rfl⟩; exact ⟨L, S, h, hV.symm⟩

end

section

open APFSib.K4OnTheOccupant

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K3OnTheOccupant

variable {m n : ℕ}

/-- **K4 on the rebuilt occupant.** For any made occupant `M`, floor `e` and capacity that covers each context's whole
drawing, and any `m, n ≥ 2`: in the context of `m * n` rings the two members' closed readout algebras have embeddings that
are run, commute, start from nothing, turn as one with the context, and generate it. -/
theorem K4_for_any_rule (M : Made) (e : NNReal) (he : 0 < e) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (T₁ : Outs m → List (Hold m)) (h₁ : ∀ o, Tests (T₁ o) o) (T₂ : Outs n → List (Hold n))
    (h₂ : ∀ o, Tests (T₂ o) o) (T : Outs (m * n) → List (Hold (m * n))) (hT : ∀ o, Tests (T o) o) :
    -- the embeddings are of runs: a member's run, done on the context, has the embedded matrix; and they pass to the merged
    -- classes, so that what is null for a member is null in the context and nothing else is
    ((∀ w : List (RMove m), ract (firstRun n w) = inFirst n (ract w)) ∧ (∀ w : List (RMove n), ract (secondRun m w) = inSecond m (ract w)) ∧
      (∀ X : Formal m, X ∈ nullCont (e : ℝ) T₁ ↔ liftFirst n X ∈ nullCont (e : ℝ) T) ∧
      ∀ X : Formal n, X ∈ nullCont (e : ℝ) T₂ ↔ liftSecond m X ∈ nullCont (e : ℝ) T) ∧
    -- they are one to one, and keep walking back
    (Function.Injective (inFirst (m := m) n) ∧ Function.Injective (inSecond (n := n) m) ∧
      (∀ X : Matrix (Fin m) (Fin m) ℂ, inFirst n Xᴴ = (inFirst n X)ᴴ) ∧ ∀ Y : Matrix (Fin n) (Fin n) ℂ, inSecond m Yᴴ = (inSecond m Y)ᴴ) ∧
    -- 25. commuting: the readouts, and the steps themselves on everything the context holds
    ((∀ (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ), Commute (inFirst n X) (inSecond m Y)) ∧
      ∀ (h : Hold m) (h' : Hold n) (q : Outs (m * n)), (firsts n h).act ((seconds m h').act q) = (seconds m h').act ((firsts n h).act q)) ∧
    -- 26. unital: doing nothing to a member is doing nothing
    (inFirst (m := m) n 1 = 1 ∧ inSecond (n := n) m 1 = 1 ∧ firstRun (m := m) n [] = [] ∧ secondRun (n := n) m [] = []) ∧
    -- 27. orientation-synchronized: one knock of all of either member's rings is one knock of all the context's rings
    ((inFirst n (Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ)) = Complex.I • 1 ∧ inSecond m (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) = Complex.I • 1) ∧
      firsts n (everyRing m) = everyRing (m * n) ∧ seconds m (everyRing n) = everyRing (m * n)) ∧
    -- 28. generating: as a real algebra, and by actual families of runs, each a run of one member and a run of the other
    (Algebra.adjoin ℝ (Set.range (inFirst (m := m) n) ∪ Set.range (inSecond (n := n) m)) = ⊤ ∧
      ∀ Z : Matrix (Fin (m * n)) (Fin (m * n)) GaussianInt, ∃ S : List (List (RMove (m * n))),
        (∀ s ∈ S, ∃ w w', s = firstRun n w ++ secondRun m w') ∧ runNum S = (4 : ℤ) • Z.map GaussianInt.toComplex) ∧
    -- the runs are allowed, in either order, with the same records and the same bill
    (∀ (a : Outs m) (b : Outs n) (w : List (RMove m)) (w' : List (RMove n)) (t : List (Hold (m * n))),
      let l := holdsOf (firstRun n w) ++ (holdsOf (secondRun m w') ++ t)
      let l' := holdsOf (secondRun m w') ++ (holdsOf (firstRun n w) ++ t)
      let S := marked (doneTo t (across (doneTo (holdsOf w) a) (doneTo (holdsOf w') b)))
      ∃ x : StM M (m * n), x.2 = ∅ ∧ readAgainst (M.outs (m * n) x.1) = across a b ∧
        (∃ y : StM M (m * n), Executes (stepAny M) (testWord l S) x y ∧ drawn (testWord l S) = S) ∧ CtAny M e C (m * n) x ⟨m * n, testWord l S⟩ ∧
        (∃ y : StM M (m * n), Executes (stepAny M) (testWord l' S) x y ∧ drawn (testWord l' S) = S) ∧ CtAny M e C (m * n) x ⟨m * n, testWord l' S⟩ ∧
        resource (m * n) ⟨m * n, testWord l S⟩ = resource (m * n) ⟨m * n, testWord l' S⟩ ∧
        calibration e (m * n) (resource (m * n) ⟨m * n, testWord l S⟩) = e * S.card) ∧
    -- a member's question, asked of a pair, is answered as if it were alone
    ((∀ (L : ℕ) (F : List (Outs m)) (G : List (Outs n)), famNum G ≠ 0 → ∀ S : List (List (RMove m)),
        shareAt (e : ℝ) T L (pairs F G) (S.map (firstRun n)) = shareAt (e : ℝ) T₁ L F S) ∧
      ∀ (L : ℕ) (F : List (Outs m)) (G : List (Outs n)), famNum F ≠ 0 → ∀ S : List (List (RMove n)),
        shareAt (e : ℝ) T L (pairs F G) (S.map (secondRun m)) = shareAt (e : ℝ) T₂ L G S) ∧
    -- and nothing done to the other member changes any answer, on whatever the context holds
    ((∀ (L : ℕ) (Q : List (Outs (m * n))) (S : List (List (RMove m))) (w' : List (RMove n)),
        shareAt (e : ℝ) T L (Q.map (doneTo (holdsOf (secondRun m w')))) (S.map (firstRun n)) = shareAt (e : ℝ) T L Q (S.map (firstRun n))) ∧
      ∀ (L : ℕ) (Q : List (Outs (m * n))) (S : List (List (RMove n))) (w : List (RMove m)),
        shareAt (e : ℝ) T L (Q.map (doneTo (holdsOf (firstRun n w)))) (S.map (secondRun m)) = shareAt (e : ℝ) T L Q (S.map (secondRun m))) := by
  have m1 : 1 ≤ m := by omega
  have n1 : 1 ≤ n := by omega
  have q := the_embeddings_pass_to_the_merged_classes (e : ℝ) (by exact_mod_cast he) m1 n1 T₁ h₁ T₂ h₂ T hT
  refine ⟨⟨fun w => (a_members_run_in_the_context w []).1, fun w => (a_members_run_in_the_context [] w).2, q.1, q.2⟩,
    ⟨inFirst_injective n1, inSecond_injective m1, fun X => map_star _ X, fun Y => map_star _ Y⟩,
    ⟨clause_25_they_commute, the_two_members_steps_go_in_either_order⟩, ⟨map_one _, map_one _, rfl, rfl⟩,
    ⟨clause_27_one_turn, one_knock_of_either_is_one_knock_of_the_context⟩, ⟨clause_28_they_generate, clause_28_by_actual_runs⟩, ?_,
    ⟨fun L F G hG S => one_members_question_is_answered_as_alone (e : ℝ) T₁ h₁ T hT L F G hG S,
      fun L F G hF S => the_other_members_question_is_answered_as_alone (e : ℝ) T hT T₂ h₂ L F hF G S⟩,
    fun L Q S w' => nothing_done_to_the_other_changes_it (e : ℝ) T hT L Q S w',
    fun L Q S w => nothing_done_to_the_first_changes_the_other (e : ℝ) T hT L Q S w⟩
  intro a b w w' t l l' S
  obtain ⟨⟨x, hx, hr⟩, all⟩ := either_order_is_one_run_of_the_context M e C hC a b w w' t
  exact ⟨x, hx, hr, all x hx hr⟩

end

section

open APFSib.K5OnTheOccupant

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K3OnTheOccupant

open scoped TensorProduct ComplexOrder Kronecker

variable {k n : ℕ}

/-- **17. The runs are the context's own.** For a made occupant with capacity for each context's whole drawing: whatever
reading the context of `k * n` rings has, there is a state with it and no record kept; and from any such state, each run of
a branch, done at every ring of the reference and closed by any test, is allowed, and draws and pays as that test does. -/
theorem the_runs_are_the_contexts_own (M : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g) (q : Outs (k * n))
    (s : List (RMove n)) (t : List (Hold (k * n))) :
    let l := holdsOf (secondRun k s) ++ t
    let D := marked (doneTo l q)
    (∃ x : StM M (k * n), x.2 = ∅ ∧ readAgainst (M.outs (k * n) x.1) = q) ∧
      ∀ x : StM M (k * n), x.2 = ∅ → readAgainst (M.outs (k * n) x.1) = q →
        (∃ y : StM M (k * n), Executes (stepAny M) (testWord l D) x y ∧ drawn (testWord l D) = D) ∧ CtAny M e C (k * n) x ⟨k * n, testWord l D⟩ ∧
          calibration e (k * n) (resource (k * n) ⟨k * n, testWord l D⟩) = e * D.card := by
  intro l D
  refine ⟨?_, fun x hx hr => ?_⟩
  · obtain ⟨x, hx⟩ := M.every (k * n) (place q)
    exact ⟨(x, ∅), rfl, by rw [hx, every_combination_is_held]⟩
  · have h1 := the_completed_run M e C hC l x hx
    rw [hr] at h1
    obtain ⟨⟨_, y, _, _, y1, y2, _⟩, c1, b1⟩ := h1
    exact ⟨⟨y, y1, y2⟩, c1, b1⟩

/-- **K5 on the rebuilt occupant.** For any made occupant `M`, floor `e` and capacity that covers each context's whole
drawing, any member of `n ≥ 2` rings, and any event `E` of the fragment on it, measured against `N` branches of `L` runs that
do nothing. -/
theorem K5_for_any_rule (M : Made) (e : NNReal) (he : 0 < e) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g) (hn : 2 ≤ n)
    (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o) (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (E : Event n) :
    -- the reference: a member of any size `k`, the same size among them, held beside this one in a context of the occupant's own
    -- rings, made from the seat by a run of its own, its steps and this member's going in either order
    (∀ k : ℕ, (∀ (a : Outs k) (b : Outs n), (∃ x : StM M (k * n), x.2 = ∅ ∧ readAgainst (M.outs (k * n) x.1) = across a b) ∧
        ∃ (v : List (RMove k)) (v' : List (RMove n)),
          doneTo (holdsOf (firstRun n v)) (doneTo (holdsOf (secondRun k v')) (fun _ => true)) = across a b) ∧
      ∀ (h : Hold k) (h' : Hold n) (q : Outs (k * n)), (firsts n h).act ((seconds k h').act q) = (seconds k h').act ((firsts n h).act q)) ∧
    -- 29. the same-type corner is the whole tensor product, and tells maps apart, every joint readout being one map's; and one
    -- joint preparation of the context decides, for any map of the member, whether it is positive with every reference
    ((∃ F : Matrix (Fin n) (Fin n) ℂ ⊗[ℂ] Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Matrix (Fin (n * n)) (Fin (n * n)) ℂ,
        ∀ X Y, F (X ⊗ₜ Y) = inFirst n X * inSecond n Y) ∧ Function.Injective (choi (n := n)) ∧ Function.Surjective (choi (n := n)) ∧
      ∃ D : Prep (n * n), ∀ Φ : Maps n, (withReference n Φ (density D)).PosSemidef ↔ CompletelyPositive Φ) ∧
    -- 30. local identity extension: the event's own runs, done on the member at every ring of the reference, have the member's
    -- map extended by leaving the reference as it is, and that extension is the only one; if the event returns exactly what was
    -- there, every question of the reference reads as before
    (∀ k : ℕ, actOf N L (besideReference k E) = withReference k (actOf N L E) ∧
      (∀ X Y, withReference k (actOf N L E) (inFirst n X * inSecond k Y) = inFirst n X * inSecond k (actOf N L E Y)) ∧
      (∀ Ψ : Maps (k * n), (∀ X Y, Ψ (inFirst n X * inSecond k Y) = inFirst n X * inSecond k (actOf N L E Y)) →
        Ψ = withReference k (actOf N L E)) ∧
      (backOf N L E = 1 → ∀ Z X, (withReference k (actOf N L E) Z * inFirst n X).trace = (Z * inFirst n X).trace)) ∧
    -- and those runs are allowed runs of the context, whatever it holds, closed by any test, at the test's own bill
    (∀ (k : ℕ) (q : Outs (k * n)), ∀ S ∈ E, ∀ s ∈ S, ∀ t : List (Hold (k * n)), ∀ x : StM M (k * n), x.2 = ∅ →
      readAgainst (M.outs (k * n) x.1) = q → let l := holdsOf (secondRun k s) ++ t; let D := marked (doneTo l q)
        CtAny M e C (k * n) x ⟨k * n, testWord l D⟩ ∧ calibration e (k * n) (resource (k * n) ⟨k * n, testWord l D⟩) = e * D.card) ∧
    -- 31. joint positivity: every positive joint readout stays positive, with every reference; the map is a sum of conjugations
    ((∀ (k : ℕ) (Z : Matrix (Fin (k * n)) (Fin (k * n)) ℂ), Z.PosSemidef → (withReference k (actOf N L E) Z).PosSemidef) ∧
      IsSumOfConjugations (actOf N L E)) ∧
    -- 32. normalization: what the event returns, in whole bills, is the trace of what it makes of the state; it is never more than
    -- was there exactly when the trace never grows, and always just what was there exactly when every trace is kept; and beside a
    -- reference the account is the same
    ((∀ P : Prep n, returnedBy (e : ℝ) (T n) N L E P.1 = (actOf N L E (density P)).trace.re) ∧
      ((∀ P : Prep n, returnedBy (e : ℝ) (T n) N L E P.1 ≤ 1) →
        (∀ Z : Matrix (Fin n) (Fin n) ℂ, Z.PosSemidef → (actOf N L E Z).trace.re ≤ Z.trace.re) ∧
        ∀ (k : ℕ) (P : Prep (k * n)), returnedBy (e : ℝ) (T (k * n)) N L (besideReference k E) P.1 ≤ 1) ∧
      ((∀ P : Prep n, returnedBy (e : ℝ) (T n) N L E P.1 = 1) ↔ ∀ Z, (actOf N L E Z).trace = Z.trace) ∧
      ((∀ P : Prep n, returnedBy (e : ℝ) (T n) N L E P.1 = 1) →
        ∀ (k : ℕ) (P : Prep (k * n)), returnedBy (e : ℝ) (T (k * n)) N L (besideReference k E) P.1 = 1)) := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have acc := the_bills_keep_the_account (e : ℝ) he' (T n) (hT n) N L hN hL E
  have accJ := fun k => the_bills_keep_the_account (e : ℝ) he' (T (k * n)) (hT (k * n)) N L hN hL (besideReference k E)
  refine ⟨fun k => ⟨fun a b => ⟨(the_runs_are_the_contexts_own M e C hC (across a b) [] []).1, every_pair_is_made_from_the_seat a b⟩,
      the_two_members_steps_go_in_either_order⟩,
    ⟨the_composite_is_the_tensor_product, (the_corner_is_faithful_and_full).1, (the_corner_is_faithful_and_full).2,
      one_joint_preparation_decides (by omega)⟩,
    fun k => ⟨the_event_beside_a_reference N L E, the_extension_leaves_the_reference _, the_extension_is_the_only_one _,
      fun h => the_reference_is_left_as_it_was _ (acc.2.2.2.1 h)⟩,
    fun k q S _ s _ t x hx hr => ((the_runs_are_the_contexts_own M e C hC q s t).2 x hx hr).2,
    ⟨fun k => (every_event_is_completely_positive N L E).2 k, (every_event_is_completely_positive N L E).1⟩,
    fun P => (what_an_event_returns (e : ℝ) he' (T n) (hT n) N L hN hL E P).1,
    fun h => ⟨acc.2.1 (acc.1.1 h), fun k => (accJ k).1.2 ((the_account_beside_a_reference N L E).2.1 (acc.1.1 h))⟩,
    acc.2.2.1.trans acc.2.2.2,
    fun h k => (accJ k).2.2.1.2 ((the_account_beside_a_reference N L E).2.2 (acc.2.2.1.1 h))⟩

end

section

open APFSib.K3OnTheOccupant

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

/-- **1. A loop is one closed run.** Hold what is prepared once for each member, side by side in one context. There is one run
of that context, the same for every preparation, that keeps no record and whose ends, read as one family, are the loop's: its
reference times the turn. Walk that one run back and the ends are those of the loop walked back. And there and back, either
way about, is the very same object. So nothing is merged in the doing of a loop. Only its reading is merged. -/
theorem a_loop_is_one_closed_run (m : Made) (e : NNReal) (C : ℕ → NNReal) (L : ℕ) (S : List (List (RMove n))) (h : LoopNum L S) :
    ∃ W : List (RMove (rings n S.length)),
      (∀ p : Outs n, members S.length (doneTo (holdsOf W) (many p S.length)) = endsAfter S [p] ∧
        famNum (members S.length (doneTo (holdsOf W) (many p S.length))) = (L : ℝ) • (turnOf L S *ᵥ phases p)) ∧
      (∀ p : Outs n, members S.length (doneTo (holdsOf (rwalkBack W)) (many p S.length)) = endsAfter (back S) [p] ∧
        famNum (members S.length (doneTo (holdsOf (rwalkBack W)) (many p S.length))) = (L : ℝ) • ((turnOf L S)ᴴ *ᵥ phases p)) ∧
      ∀ x : StM m (rings n S.length), x.2 = ∅ → ∀ l ∈ [W ++ rwalkBack W, rwalkBack W ++ W], ∃ y : StM m (rings n S.length),
        Executes (stepAny m) (after (holdsOf l) (Word.nil _)) x y ∧ y.2 = ∅ ∧ drawn (after (holdsOf l) (Word.nil (rings n S.length))) = ∅ ∧
          APFB01.physicalClass (CtAny m e C _) y = APFB01.physicalClass (CtAny m e C _) x := by
  have l0 : (L : ℝ) ≠ 0 := by have := h.1; exact_mod_cast (show L ≠ 0 by omega)
  obtain ⟨W, hW⟩ := holds_are_a_run (sideRuns holdsOf S)
  have zip : ∀ (f : List (RMove n) → List (Hold n)) (S : List (List (RMove n))) (p : Outs n),
      List.zipWith (fun w p => doneTo (f w) p) S (List.replicate S.length p) = S.map fun w => doneTo (f w) p := by
    intro f S p
    induction S with
    | nil => rfl
    | cons w S ih => simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.map_cons, ih]
  have ends1 : ∀ p : Outs n, members S.length (doneTo (holdsOf W) (many p S.length)) = endsAfter S [p] := by
    intro p
    rw [hW, side_runs_members, members_many, zip]
    exact (one_each S _).symm
  have bk : ∀ q, doneTo (holdsOf (rwalkBack W)) q = doneTo (sideRuns (fun w => holdsOf (rwalkBack w)) S) q := by
    intro q
    have r : doneTo (sideRuns holdsOf S) (doneTo (sideRuns (fun w => holdsOf (rwalkBack w)) S) q) = q := by
      apply members_tell_all
      rw [side_runs_members, side_runs_members]
      have len : (members S.length q).length = S.length := by
        have : ∀ (k : ℕ) (q : Outs (rings n k)), (members k q).length = k := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ih => intro q; simp [members, ih]
        exact this _ _
      exact each_walked_back_and_done S _ len
    rw [← hW] at r
    calc doneTo (holdsOf (rwalkBack W)) q = doneTo (holdsOf (rwalkBack W)) (doneTo (holdsOf W) (doneTo (sideRuns (fun w => holdsOf (rwalkBack w)) S) q)) := by rw [r]
      _ = _ := (walk_back_undoes W _).1
  have ends2 : ∀ p : Outs n, members S.length (doneTo (holdsOf (rwalkBack W)) (many p S.length)) = endsAfter (back S) [p] := by
    intro p
    rw [bk, side_runs_members, members_many, zip]
    rw [endsAfter, back, List.flatMap_map]; exact (one_each S _).symm
  have one : ∀ p : Outs n, famNum [p] = phases p := fun p => by simp [famNum]
  refine ⟨W, fun p => ⟨ends1 p, ?_⟩, fun p => ⟨ends2 p, ?_⟩, fun x hx => a_run_walked_back_is_the_same_object m e C W x hx⟩
  · rw [ends1, endsAfter_num, one, turnOf, smul_mulVec, smul_smul, mul_inv_cancel₀ l0, one_smul]
  · rw [ends2, endsAfter_num, one, back, runNum_back, turnOf, conjTranspose_smul, star_trivial, smul_mulVec, smul_smul, mul_inv_cancel₀ l0, one_smul]

end

section

open APFSib.K3OnTheOccupant

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun Filter

variable {n : ℕ} (m : Made) (e : NNReal) (C : ℕ → NNReal) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include hT in
/-- **K3 on the rebuilt occupant, with the circle exact.** All that `K3_on_the_rebuilt_occupant` says, and these besides. -/
theorem K3_for_any_rule (he : 0 < e) (hn : 2 ≤ n) :
    type_of% (K3_on_the_rebuilt_occupant m e C T hT he hn) ∧
    -- 16 to 18, exactly. A turn's table is read off completed scores. A family of loops settles when its table does. The settled
    -- families that keep a ring to itself, those being nothing that leave every signed count of the ring where it began, are `SO(2)`;
    -- and all the settled families, told apart by where their completed scores settle, are the unitary group
    ((∀ (L : ℕ) (S : List (List (RMove n))) (o p : Outs n), table n (turnOf L S) o p = runScore (e : ℝ) T [o] S [p] / (e * L)) ∧
      (∀ r : Fin n, Nonempty ((SettledAlone r ⧸ (ringSettledAt r).ker) ≃* Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
        ∀ s : SettledAlone r, s ∈ (ringSettledAt r).ker ↔
          ∀ P : List (Outs n), Tendsto (fun k => shown ((doing s.1.1 k *ᵥ famNum P) r)) atTop (nhds (signedCount r P))) ∧
      Nonempty ((Settled n ⧸ (settledAt n).ker) ≃* Matrix.unitaryGroup (Fin n) ℂ) ∧
      ∀ s t : Settled n, settledAt n s = settledAt n t ↔
        ∀ o p : Outs n, Tendsto (fun k => table n (doing s.1 k) o p - table n (doing t.1 k) o p) atTop (nhds 0)) ∧
    -- 16 to 18 again, for the loops that turn one ring and leave the others. Their settled families are `SO(2)` too, and what is
    -- counted as nothing is just what no completed score of the whole context sees, so the action on the one ring is faithful
    (∀ r : Fin n, Nonempty ((SettledOne r ⧸ (oneSettledAt r).ker) ≃* Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
      (∀ s : SettledOne r, ((settledAt n s.1 : Matrix.unitaryGroup (Fin n) ℂ) : Mt n) = turnOne r (oneSettledAt r s : ℂ)) ∧
      ∀ s : SettledOne r, s ∈ (oneSettledAt r).ker ↔
        ∀ o p : Outs n, Tendsto (fun k => table n (doing s.1.1 k) o p - table n 1 o p) atTop (nhds 0)) ∧
    -- how fine, and what it takes: at most `2 N²` runs for `2 / N`; and never less than the root of two over the number of runs
    ((∀ u : ℂ, ‖u‖ = 1 → ∀ N : ℕ, 1 ≤ N → ∃ (L : ℕ) (S : List (List (RMove n))) (z : ℂ), LoopNum L S ∧ turnOf L S = z • 1 ∧
        ‖z - u‖ ≤ 2 / N ∧ S.length ≤ 2 * N ^ 2 ∧ L ≤ 2 * N ^ 2 ∧ ∀ w ∈ S, ∃ k : ℕ, ract w = Complex.I ^ k • 1) ∧
      ∀ (r : Fin n) (L : ℕ) (S : List (List (RMove n))), LoopNum L S → ∀ z : ℂ, turnOf L S *ᵥ Pi.single r 1 = z • Pi.single r 1 →
        L ≤ S.length ∧ (z ≠ 1 → 2 / (L : ℝ) ≤ ‖z - 1‖ ^ 2 ∧ 2 / (S.length : ℝ) ≤ ‖z - 1‖ ^ 2)) ∧
    -- 14: a loop is one closed run of a context with rings for each member, and there and back is the same object, for nothing
    (∀ (L : ℕ) (S : List (List (RMove n))), LoopNum L S → ∃ W : List (RMove (rings n S.length)),
      (∀ p : Outs n, members S.length (doneTo (holdsOf W) (many p S.length)) = endsAfter S [p] ∧
        famNum (members S.length (doneTo (holdsOf W) (many p S.length))) = (L : ℝ) • (turnOf L S *ᵥ phases p)) ∧
      (∀ p : Outs n, members S.length (doneTo (holdsOf (rwalkBack W)) (many p S.length)) = endsAfter (back S) [p] ∧
        famNum (members S.length (doneTo (holdsOf (rwalkBack W)) (many p S.length))) = (L : ℝ) • ((turnOf L S)ᴴ *ᵥ phases p)) ∧
      ∀ x : StM m (rings n S.length), x.2 = ∅ → ∀ l ∈ [W ++ rwalkBack W, rwalkBack W ++ W], ∃ y : StM m (rings n S.length),
        Executes (stepAny m) (after (holdsOf l) (Word.nil _)) x y ∧ y.2 = ∅ ∧ drawn (after (holdsOf l) (Word.nil (rings n S.length))) = ∅ ∧
          APFB01.physicalClass (CtAny m e C _) y = APFB01.physicalClass (CtAny m e C _) x) ∧
    -- 13: the rate of change along the loops themselves is the count after a knock, and two families stand at nought with opposite rates
    (∀ r : Fin n, (∀ k : ℕ, CommonTurn n (((k : ℂ) + Complex.I) ^ 2 / ((k : ℂ) ^ 2 + 1))) ∧
      (∀ P : List (Outs n), Tendsto (fun k : ℕ => (k / 2 : ℝ) *
        (shown (((k : ℂ) + Complex.I) ^ 2 / ((k : ℂ) ^ 2 + 1) * famNum P r) - signedCount r P)) atTop (nhds (signedCount r (P.map cknock)))) ∧
      ∃ P Q : List (Outs n), signedCount r P = 0 ∧ signedCount r Q = 0 ∧ signedCount r (P.map cknock) = -2 ∧ signedCount r (Q.map cknock) = 2) ∧
    -- 24: with ring 0 turned by `z₀` and the rings read by `z`, no completed score of any kind sees it exactly when they are one turn
    ∀ (L₀ L : ℕ), 1 ≤ L₀ → 1 ≤ L → ∀ z₀ z : ℂ, ‖z₀‖ = 1 → ‖z‖ = 1 → ∀ A B : List ℕ, knockNum A = L₀ * z₀ → knockNum B = L * z →
      ((∀ (P : List (Outs (n + 1))) (E : List (Outs n)) (S : List (List (RMove n))),
        runScore (e : ℝ) T E S ((bothTurned A B P).map readAgainst) = runScore (e : ℝ) T E S (times (L₀ * L) (P.map readAgainst))) ↔ z = z₀) := by
  have en : (0 : ℝ) < e := by exact_mod_cast he
  have h1 : 1 ≤ n := le_trans one_le_two hn
  exact ⟨K3_on_the_rebuilt_occupant m e C T hT he hn,
    ⟨the_table_is_read_off_completed_scores _ en T hT,
      fun r => ⟨⟨the_effective_group_of_a_ring_is_SO2 r⟩, no_turn_exactly_when_every_signed_count_settles_where_it_began r⟩,
      ⟨the_effective_group_is_the_unitary_group h1⟩, settled_alike_exactly_when_scored_alike⟩,
    fun r => ⟨⟨the_effective_group_of_a_ring_turned_alone_is_SO2 r⟩, settled_one r, the_action_on_the_one_ring_is_faithful r⟩,
    ⟨every_turn_is_had_as_near_as_two_over_N, no_family_turns_a_ring_by_less⟩, a_loop_is_one_closed_run m e C, the_rate_along_the_loops,
    fun L₀ L a b z₀ z c d A B f g => what_no_completed_score_sees_is_the_common_turn h1 _ en T hT L₀ L a b z₀ z c d A B f g⟩

end

section

open APFSib.ClosingOnTheOccupant

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Kronecker TensorProduct

variable {m n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

/-- **The closing theorem on the rebuilt occupant.** For any made occupant `M`, floor `e`, capacity that covers each context's
whole drawing, and tests `T`: -/
theorem the_closing_theorem_for_any_rule (M : Made) (e : NNReal) (he : (0 : ℝ) < e) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)
    (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o) :
    -- every run that the fragment's bills count is there, allowed from the reading it starts at, and pays its own whole bill
    (∀ (n : ℕ) (p o : Outs n) (w : List (RMove n)), let l := holdsOf w ++ T n o; let D := marked (doneTo l p)
      (∃ x : StM M n, x.2 = ∅ ∧ readAgainst (M.outs n x.1) = p) ∧ ∀ x : StM M n, x.2 = ∅ → readAgainst (M.outs n x.1) = p →
        CtAny M e C n x ⟨n, testWord l D⟩ ∧ calibration e n (resource n ⟨n, testWord l D⟩) = e * D.card) ∧
    -- the readout algebra: the closed runs' formal sums, two of them one when no context tells them apart, are the complex matrices
    (∀ n : ℕ, Function.Surjective (mat n) ∧ ∀ X, mat n X = 0 ↔ X ∈ nullCont (e : ℝ) (T n)) ∧
    -- items (i) to (iv) on it: questions are positive contractions, states densities, questions asked together sum to the unit,
    -- and the share of whole bills is the trace rule
    (∀ n : ℕ, APFTarget.ComplexSoundTarget (fragment (n := n) (e : ℝ) he (T n) (hT n)) (Matrix (Fin n) (Fin n) ℂ)) ∧
    -- item (v): two members of one context compose by the whole tensor product, and on a state of each the shares multiply
    (∀ m n : ℕ, (∃ R : APFTarget.CompositeRep (together (e : ℝ) he T hT m n), APFTarget.KTensor R) ∧
      ∀ (q : Question (n := m) (e : ℝ) (T m)) (q' : Question (n := n) (e : ℝ) (T n)) (F : Kept m) (G : Kept n),
        share (e : ℝ) (T (m * n)) (q.N * q'.N) (q.L * q'.L) (eventOfBoth q.E q'.E) (pairsKept F.1 G.1) =
          share (e : ℝ) (T m) q.N q.L q.E F.1 * share (e : ℝ) (T n) q'.N q'.L q'.E G.1) ∧
    -- item (vi): every question's event is completely positive and makes no trace grow, and every change is a channel; and, as
    -- the author ruled the far end, every positive contraction, density and finite measurement, and every unitary turn, is
    -- approached as near as asked
    (∀ n : ℕ, (∀ q : Question (n := n) (e : ℝ) (T n), CompletelyPositive (actOf q.N q.L q.E) ∧
        ∀ Z : Matrix (Fin n) (Fin n) ℂ, Z.PosSemidef → (actOf q.N q.L q.E Z).trace.re ≤ Z.trace.re) ∧
      APFTarget.ProcessRep (sound (n := n) (e : ℝ) he (T n) (hT n)) (changes (e : ℝ) he (T n) (hT n)) ∧
      APFTarget.StrongTargetAsRuled (fragment (n := n) (e : ℝ) he (T n) (hT n)) (changes (e : ℝ) he (T n) (hT n))) ∧
    -- and every channel is approached by changes, on every state at once
    (∀ (n r : ℕ) (K : Fin r → Matrix (Fin n) (Fin n) ℂ), ∑ i, (K i)ᴴ * K i = 1 → ∀ ε : ℝ, 0 < ε → ∃ p : Change (n := n) (e : ℝ) (T n),
      ∀ F : Kept n, ∀ a b, ‖rho (endsKept p.E F.1) a b - (∑ i, K i * rho F.1 * (K i)ᴴ) a b‖ < ε) := by
  refine ⟨fun n p o w => ⟨?_, fun x hx hr => ?_⟩, fun n => ?_, fun n => ?_, fun m n => ⟨the_two_members_compose (e : ℝ) he T hT m n, ?_⟩, fun n => ⟨fun q => ?_, ?_, ?_⟩, fun n r K hK ε hε => ?_⟩
  · obtain ⟨x, hx⟩ := M.every n (place p)
    exact ⟨(x, ∅), rfl, by rw [hx, every_combination_is_held]⟩
  · have h := the_completed_run M e C hC (holdsOf w ++ T n o) x hx
    rw [hr] at h
    exact h.2
  · have h := the_closed_readout_quotient (e : ℝ) he (T n) (hT n)
    exact ⟨h.1, h.2.1⟩
  · exact ⟨{ R := sound (e : ℝ) he (T n) (hT n), π := AlgHom.id ℝ _, faithful := fun _ _ h => h, effects_in_image := fun q => ⟨_, rfl⟩,
             image_closed_under_i := fun a => ⟨Complex.I • a, rfl⟩ }⟩
  · exact shares_of_each_multiply (e : ℝ) he T hT
  · exact ⟨(every_event_is_completely_positive q.N q.L q.E).2, (the_bills_keep_the_account (e : ℝ) he (T n) (hT n) q.N q.L q.hN q.hL q.E).2.1
      ((the_bills_say (e : ℝ) he (T n) (hT n) q.N q.L q.hN q.hL q.E).1.1 q.most)⟩
  · exact every_change_is_a_channel (e : ℝ) he (T n) (hT n)
  · exact the_far_end_as_ruled (e : ℝ) he (T n) (hT n)
  · exact every_channel_is_approached (e : ℝ) he (T n) (hT n) K hK ε hε

end

section

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2FixedClose

/-- so what is proved for every rule is proved of the tree's -/
theorem the_trees_rule_is_one_of_them (m : Made) : @stepAny theTrees m = stepM m := by
  funext a b f x y
  cases f with
  | hold h =>
    refine propext (and_congr_right fun hy => forall₂_congr fun o _ => ?_)
    have k : readAgainst (h.act (place (readAgainst (m.outs _ x.1)))) = readAgainst (m.outs _ y.1) := by
      rw [hy]; show _ = readAgainst (m.outs _ (m.act _ h x.1)); rw [m.acts]
      exact holds_read_alike h _ _ (every_combination_is_held _)
    rw [k]
  | draw o => rfl

/-- on the tree's rule the book at the end is the book at the start and what was drawn -/
theorem on_the_trees_rule_what_is_drawn_stays (m : Made) {n : ℕ} (l : List (Hold n)) (S : Finset (Rd n)) (x y : StM m n) (hx : x.2 = ∅)
    (e : Executes (stepM m) (testWord l S) x y) : y.2 = S := by
  have draws : ∀ (q : List (Rd n)) (x y : StM m n), Executes (stepM m) (drawAll q) x y → y.2 = q.toFinset ∪ x.2 := fun q => by
    induction q with
    | nil => intro x y e; cases e; simp
    | cons o q ih =>
      rintro x y ⟨z, ⟨hz, _⟩, r⟩
      rw [ih z y r, hz]; ext p; simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]; tauto
  rw [testWord] at e
  induction l generalizing x with
  | nil => rw [draws _ x y e, hx, Finset.toList_toFinset, Finset.union_empty]
  | cons h l ih => obtain ⟨z, ⟨hz, _⟩, r⟩ := e; exact ih z (by rw [hz]; exact hx) r

theorem the_same_steps : @stepAny theTrees = stepM := funext the_trees_rule_is_one_of_them

theorem K2_again {n : ℕ} (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (m : Made) (e : NNReal) (C : ℕ → NNReal)
    (hC : ∀ g, e * (2 * g : ℕ) ≤ C g) (he : 0 < e) (hn : 2 ≤ n) : type_of% (APFSib.K2FixedClose.K2_with_a_fixed_reference T hT m e C hC he hn) := by
  have h := @K2_for_any_rule theTrees n T hT m e C hC he hn
  simp only [CtAny, the_same_steps] at h
  exact h

theorem K3_again {n : ℕ} (m : Made) (e : NNReal) (C : ℕ → NNReal) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (he : 0 < e) (hn : 2 ≤ n) :
    type_of% (APFSib.K3OnTheOccupant.K3_with_the_circle_exact m e C T hT he hn) := by
  have h := @K3_for_any_rule theTrees n m e C T hT he hn
  dsimp only [CtAny] at h
  rw [the_same_steps] at h
  exact h

theorem K4_again {m n : ℕ} (M : Made) (e : NNReal) (he : 0 < e) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (T₁ : Outs m → List (Hold m)) (h₁ : ∀ o, Tests (T₁ o) o) (T₂ : Outs n → List (Hold n))
    (h₂ : ∀ o, Tests (T₂ o) o) (T : Outs (m * n) → List (Hold (m * n))) (hT : ∀ o, Tests (T o) o) :
    type_of% (APFSib.K4OnTheOccupant.K4_on_the_rebuilt_occupant M e he C hC hm hn T₁ h₁ T₂ h₂ T hT) := by
  have h := @K4_for_any_rule theTrees m n M e he C hC hm hn T₁ h₁ T₂ h₂ T hT
  simp only [CtAny, the_same_steps] at h
  obtain ⟨a, b, c, d, f, g, r, z⟩ := h
  refine ⟨a, b, c, d, f, g, fun p q w w' t => ?_, z⟩
  obtain ⟨x, hx, hr, ⟨y, hy, _⟩, c1, ⟨y', hy', _⟩, k⟩ := r p q w w' t
  exact ⟨x, hx, hr, ⟨y, hy, on_the_trees_rule_what_is_drawn_stays M _ _ x y hx hy⟩, c1, ⟨y', hy', on_the_trees_rule_what_is_drawn_stays M _ _ x y' hx hy'⟩, k⟩

theorem K5_again {n : ℕ} (M : Made) (e : NNReal) (he : 0 < e) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g) (hn : 2 ≤ n)
    (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o) (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (E : APFSib.K5OnTheOccupant.Event n) :
    type_of% (APFSib.K5OnTheOccupant.K5_on_the_rebuilt_occupant M e he C hC hn T hT N L hN hL E) := by
  have h := @K5_for_any_rule theTrees n M e he C hC hn T hT N L hN hL E
  simp only [CtAny, the_same_steps] at h
  exact h

theorem the_closing_theorem_again (M : Made) (e : NNReal) (he : (0 : ℝ) < e) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)
    (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o) : type_of% (APFSib.ClosingOnTheOccupant.the_closing_theorem M e he C hC T hT) := by
  have h := @the_closing_theorem_for_any_rule theTrees M e he C hC T hT
  simp only [CtAny, the_same_steps] at h
  exact h

end

end APFBuilder.AnyRule
