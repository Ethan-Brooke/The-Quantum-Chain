/-
name: APFSib_a_wider_context_holds_a_narrower_one_the_same_words_can_follow_with_the_same_records_and_bills_and_carried_twice_is_carried_once
title: A wider context holds a narrower one: the same words can follow, with the same records and bills, and carried twice is carried once
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, one context made finer, Closet 41e7d450f, 22 December 2026, on the author's "Yes" to him of 11:51, to proving the copying step;
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. every_state_is_held_in_a_wider_context, every_wider_state_lies_over_one.
 2. the_same_words_can_follow: a word can follow a state of the narrower context exactly when, carried, it can follow a state of the wider over it.
 3. carried_draws, a_carried_word_has_the_same_bill; on_the_first_rings_the_records_are_the_same, by the very same names.
 4. one_wider_object_lies_over_one: one object of the wider context lies over one object of the narrower.
 5. carried_twice_is_carried_once: going by a middle context is going direct, word for word.
note: The inclusion is no word of the occupant: the Auditor (287) shows that no word changes the number of rings. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ANarrowerContextsRingsAmongAWidersAWordCarriedThereAndAStateThatLiesOverAState
import Theorems.Thm_APFSib_K3_with_the_circle_exact_on_the_rebuilt_occupant_the_settled_families_of_loops_of_one_ring_are_SO2_and_the_other_clauses_together
import Theorems.Thm_APFSib_every_turn_of_one_ring_is_where_some_family_settles_and_for_one_ring_turned_alone_what_counts_as_nothing_is_what_no_completed_score_sees
import Theorems.Thm_APFSib_with_ring_0_turned_by_one_turn_and_the_rings_read_by_another_no_completed_score_sees_it_exactly_when_the_two_turns_are_one
import Theorems.Thm_APFSib_the_settled_families_are_told_apart_by_where_their_completed_scores_settle_and_every_unitary_turn_is_one
import Theorems.Thm_APFSib_turns_of_one_ring_that_leave_the_others_compose_and_are_undone_by_the_same_ring_turned_back
import Theorems.Thm_APFSib_a_loop_is_one_closed_run_of_a_context_with_rings_for_each_member_and_that_run_walked_back_is_the_loop_walked_back
import Theorems.Thm_APFSib_a_family_of_loops_settles_in_every_completed_score_exactly_when_what_it_does_settles_and_then_at_a_unitary_turn
import Theorems.Thm_APFSib_a_family_of_at_most_two_N_squared_runs_comes_as_near_as_two_over_N_to_every_turn_and_no_family_of_M_runs_turns_a_ring_by_less_than_the_root_of_two_over_M
import Definitions.Def_APFSib_TheEffectiveGroupOfOneRingAndOfOneRingTurnedAloneAsTheRotationsOfARealPair
import Definitions.Def_APFSib_TheTurnASettledFamilyGivesOneRingAndTheSettledFamiliesAsTheUnitaryGroupOfTheRings
import Definitions.Def_APFSib_TheSettledFamiliesWhoseLoopsTurnOneRingAndLeaveTheOthers
import Definitions.Def_APFSib_TheGroupOfSettledFamiliesWhereTheySettleThoseThatKeepOneRingThoseThatTurnOneRingAloneAndRingZeroTurnedWithTheRest
import Definitions.Def_APFSib_TheTableOfATurnsCompletedScoresAFamilyOfLoopsThatSettlesAndReadingsHeldSideBySide
import Definitions.Def_APFSib_TheTurnWhoseHalfHasAGivenSlopeAndTheMovesOfAContextCanBeListed

set_option autoImplicit false

namespace APFSib.OneContextMadeFiner

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments

theorem via_injective {g g' : ℕ} (f : Fin g ↪ Fin g') : Function.Injective (via f) := fun a b h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (f.injective h1) h2

/-- The chosen rings read against ring 0 in the wider context as they do by themselves. -/
theorem reading_only {g g' : ℕ} (f : Fin g ↪ Fin g') (o : Outs (g' + 1)) :
    readAgainst (only (withRef f) o) = only f (readAgainst o) := rfl

theorem chosen {a b : ℕ} (ι : Fin a ↪ Fin b) (r : Fin a) (e : ∃ r', ι r' = ι r) : e.choose = r := ι.injective e.choose_spec

theorem along_acts {a b : ℕ} (ι : Fin a ↪ Fin b) (h : Hold a) (o : Outs b) : only ι ((along ι h).act o) = h.act (only ι o) := by
  funext p
  have e : ∃ r', ι r' = ι p.1 := ⟨_, rfl⟩
  simp only [only, Hold.act, mono, along, Equiv.Perm.viaFintypeEmbedding_apply_image, dif_pos e, chosen ι p.1 e]

theorem along_leaves_the_others {a b : ℕ} (ι : Fin a ↪ Fin b) (h : Hold a) (o : Outs b) (s : Fin b) (hs : s ∉ Set.range ι) (x : Bool) :
    (along ι h).act o (s, x) = o (s, x) := by
  have e : ¬ ∃ r, ι r = s := hs
  simp only [Hold.act, mono, along, Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hs, dif_neg e]
  simp

theorem atEnd_heq {g' : ℕ} : ∀ {g k : ℕ} (f : Fin g ↪ Fin g') (w : Word Fr g k), HEq (atEnd f w) f
  | _, _, _, Word.nil _ => HEq.rfl
  | _, _, f, Word.cons (Fr.hold _) w => atEnd_heq f w
  | _, _, f, Word.cons (Fr.draw _) w => atEnd_heq f w

/-- They are the same rings. -/
theorem atEnd_eq {g g' : ℕ} (f : Fin g ↪ Fin g') (w : Word Fr g g) : atEnd f w = f := eq_of_heq (atEnd_heq f w)

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

theorem over_reads {g g' : ℕ} (f : Fin g ↪ Fin g') (x : StM m g) (y : StM m g') (h : Over m f x y) :
    only f (readAgainst (m.outs g' y.1)) = readAgainst (m.outs g x.1) := by
  rw [← reading_only, h.1]

/-- **1. Every state of the narrower context has one of the wider over it.** -/
theorem every_state_is_held_in_a_wider_context {g g' : ℕ} (f : Fin g ↪ Fin g') (x : StM m g) : ∃ y : StM m g', Over m f x y := by
  classical
  obtain ⟨z, hz⟩ := m.every g' fun p => if e : ∃ r, withRef f r = p.1 then m.outs g x.1 (e.choose, p.2) else false
  refine ⟨(z, x.2.image (via f)), ?_, rfl⟩
  funext p
  have e : ∃ r', withRef f r' = withRef f p.1 := ⟨_, rfl⟩
  simp only [only, hz, dif_pos e, chosen (withRef f) p.1 e]

/-- And every state of the wider whose records are the narrower's lies over one of the narrower. -/
theorem every_wider_state_lies_over_one {g g' : ℕ} (f : Fin g ↪ Fin g') (y : StM m g') (b : Finset (Rd g)) (hy : y.2 = b.image (via f)) :
    ∃ x : StM m g, x.2 = b ∧ Over m f x y := by
  obtain ⟨z, hz⟩ := m.every g (only (withRef f) (m.outs g' y.1))
  exact ⟨(z, b), rfl, hz.symm, hy⟩

/-- **2. What runs there runs here,** and ends over where it ended. -/
theorem a_carried_word_runs {g' : ℕ} : ∀ {g k : ℕ} (f : Fin g ↪ Fin g') (w : Word Fr g k) (x : StM m g) (x' : StM m k) (y : StM m g'),
    Over m f x y → Executes (stepM m) w x x' → ∃ y' : StM m g', Executes (stepM m) (carry f w) y y' ∧ Over m (atEnd f w) x' y'
  | _, _, f, Word.nil _, x, x', y, h, r => ⟨y, rfl, by have r : x = x' := r; subst r; exact h⟩
  | g, _, f, Word.cons (Fr.hold h) w, x, x', y, o, r => by
      obtain ⟨z, ⟨hz, hk⟩, hw⟩ := r
      have o' : Over m f z (m.act g' (along (withRef f) h) y.1, y.2) := by
        subst hz
        refine ⟨?_, o.2⟩
        show only (withRef f) (m.outs g' (m.act g' _ y.1)) = m.outs g (m.act g h x.1)
        rw [m.acts, m.acts, along_acts, o.1]
      obtain ⟨y', hy, oy⟩ := a_carried_word_runs f w z x' _ o' hw
      refine ⟨y', ⟨_, ⟨rfl, fun q' hq' => ?_⟩, hy⟩, oy⟩
      obtain ⟨q, hq, e⟩ := Finset.mem_image.1 (o.2 ▸ hq')
      subst e
      exact (congrFun (over_reads m f z _ o') q).trans ((hk q hq).trans (congrFun (over_reads m f x y o) q).symm)
  | g, _, f, Word.cons (Fr.draw q) w, x, x', y, o, r => by
      obtain ⟨z, ⟨hz, hk⟩, hw⟩ := r
      have o' : Over m f z (y.1, insert (via f q) y.2) := by
        subst hz
        exact ⟨o.1, by show insert (via f q) y.2 = (insert q x.2).image (via f); rw [Finset.image_insert, o.2]⟩
      obtain ⟨y', hy, oy⟩ := a_carried_word_runs f w z x' _ o' hw
      exact ⟨y', ⟨_, ⟨rfl, (congrFun (over_reads m f x y o) q).trans hk⟩, hy⟩, oy⟩

/-- And what is carried runs here only if it runs there. -/
theorem a_carried_word_runs_only_then {g' : ℕ} : ∀ {g k : ℕ} (f : Fin g ↪ Fin g') (w : Word Fr g k) (x : StM m g) (y y' : StM m g'),
    Over m f x y → Executes (stepM m) (carry f w) y y' → ∃ x' : StM m k, Executes (stepM m) w x x' ∧ Over m (atEnd f w) x' y'
  | _, _, f, Word.nil _, x, y, y', h, r => ⟨x, rfl, by have r : y = y' := r; subst r; exact h⟩
  | g, _, f, Word.cons (Fr.hold h) w, x, y, y', o, r => by
      obtain ⟨z, ⟨hz, hk⟩, hw⟩ := r
      have o' : Over m f (m.act g h x.1, x.2) z := by
        subst hz
        refine ⟨?_, o.2⟩
        show only (withRef f) (m.outs g' (m.act g' _ y.1)) = m.outs g (m.act g h x.1)
        rw [m.acts, m.acts, along_acts, o.1]
      obtain ⟨x', hx, ox⟩ := a_carried_word_runs_only_then f w _ z y' o' hw
      refine ⟨x', ⟨_, ⟨rfl, fun q hq => ?_⟩, hx⟩, ox⟩
      have := hk (via f q) (by rw [o.2]; exact Finset.mem_image_of_mem _ hq)
      exact (congrFun (over_reads m f _ z o') q).symm.trans (this.trans (congrFun (over_reads m f x y o) q))
  | g, _, f, Word.cons (Fr.draw q) w, x, y, y', o, r => by
      obtain ⟨z, ⟨hz, hk⟩, hw⟩ := r
      have o' : Over m f (x.1, insert q x.2) z := by
        subst hz
        exact ⟨o.1, by show insert (via f q) y.2 = (insert q x.2).image (via f); rw [Finset.image_insert, o.2]⟩
      obtain ⟨x', hx, ox⟩ := a_carried_word_runs_only_then f w _ z y' o' hw
      exact ⟨x', ⟨_, ⟨rfl, (congrFun (over_reads m f x y o) q).symm.trans hk⟩, hx⟩, ox⟩

/-- **3. A carried word keeps the same records,** each on the ring chosen for its ring. -/
theorem carried_draws {g' : ℕ} : ∀ {g k : ℕ} (f : Fin g ↪ Fin g') (w : Word Fr g k), drawn (carry f w) = (drawn w).image (via f)
  | _, _, f, Word.nil _ => rfl
  | _, _, f, Word.cons (Fr.hold _) w => carried_draws f w
  | _, _, f, Word.cons (Fr.draw o) w => by
      show insert (via f o) (drawn (carry f w)) = (insert o (drawn w)).image (via f)
      rw [carried_draws f w, Finset.image_insert]

/-- Its bill is the same bill. -/
theorem a_carried_word_has_the_same_bill {g g' k : ℕ} (f : Fin g ↪ Fin g') (w : Word Fr g k) :
    calibration e g' (resource g' ⟨g', carry f w⟩) = calibration e g (resource g ⟨k, w⟩) := by
  rw [bill, bill]
  show e * ((drawn (carry f w)).card : NNReal) = e * ((drawn w).card : NNReal)
  rw [carried_draws, Finset.card_image_of_injective _ (via_injective f)]

/-- Where the chosen rings are the first ones, the records have the very same names. -/
theorem on_the_first_rings_the_records_are_the_same {g g' k : ℕ} (f : Fin g ↪ Fin g') (h : ∀ r, (f r).val = r.val) (w : Word Fr g k) :
    resource g' ⟨g', carry f w⟩ = resource g ⟨k, w⟩ := by
  unfold resource
  rw [kept_is_drawn, kept_is_drawn, carried_draws, Finset.image_image]
  exact Finset.image_congr fun o _ => Prod.ext (h o.1) rfl

include hC in
theorem every_bill_is_inside {g : ℕ} (w : WordFrom Fr g) : calibration e g (resource g w) ≤ C g := by
  rw [bill]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ bot_le) (hC g)
  exact_mod_cast (Finset.card_le_univ _).trans (by simp [mul_comm])

include hC in
/-- **4. The narrower object is the wider one, as the narrower context's words find it.** A word can follow the state of the
narrower context exactly when it can follow, carried, the state of the wider that lies over it. -/
theorem the_same_words_can_follow {g g' k : ℕ} (f : Fin g ↪ Fin g') (x : StM m g) (y : StM m g') (o : Over m f x y) (w : Word Fr g k) :
    CtM m e C g x ⟨k, w⟩ ↔ CtM m e C g' y ⟨g', carry f w⟩ := by
  constructor
  · rintro ⟨⟨x', h⟩, _⟩
    obtain ⟨y', h, _⟩ := a_carried_word_runs m f w x x' y o h
    exact ⟨⟨y', h⟩, every_bill_is_inside e C hC _⟩
  · rintro ⟨⟨y', h⟩, _⟩
    obtain ⟨x', h, _⟩ := a_carried_word_runs_only_then m f w x y y' o h
    exact ⟨⟨x', h⟩, every_bill_is_inside e C hC _⟩

include hC in
/-- So one object of the wider context lies over one object of the narrower. -/
theorem one_wider_object_lies_over_one {g g' : ℕ} (f : Fin g ↪ Fin g') (x x' : StM m g) (y y' : StM m g') (o : Over m f x y)
    (o' : Over m f x' y') (h : APFB01.physicalClass (CtM m e C g') y = APFB01.physicalClass (CtM m e C g') y') :
    APFB01.physicalClass (CtM m e C g) x = APFB01.physicalClass (CtM m e C g) x' := by
  have h : CtM m e C g' y = CtM m e C g' y' :=
    congrArg (Quot.lift (fun z => CtM m e C g' z) fun _ _ k => k) h
  apply Quot.sound
  funext w; obtain ⟨k, w⟩ := w
  exact propext ((the_same_words_can_follow m e C hC f x y o w).trans
    ((iff_of_eq (congrFun h _)).trans (the_same_words_can_follow m e C hC f x' y' o' w).symm))

theorem withRef_trans {a b c : ℕ} (f : Fin a ↪ Fin b) (g : Fin b ↪ Fin c) (r : Fin (a + 1)) :
    withRef g (withRef f r) = withRef (f.trans g) r := by
  refine Fin.cases ?_ (fun r => ?_) r <;> rfl

theorem along_twice {a b c : ℕ} (ι : Fin a ↪ Fin b) (κ : Fin b ↪ Fin c) (lam : Fin a ↪ Fin c) (hl : ∀ r, κ (ι r) = lam r) (h : Hold a) :
    along κ (along ι h) = along lam h := by
  have parts : ∀ s, (along κ (along ι h)).σ s = (along lam h).σ s ∧ (along κ (along ι h)).b s = (along lam h).b s ∧
      (along κ (along ι h)).c s = (along lam h).c s := by
    intro s
    by_cases h1 : ∃ t, κ t = s
    · obtain ⟨t, rfl⟩ := h1
      have e1 : ∃ t', κ t' = κ t := ⟨_, rfl⟩
      by_cases h2 : ∃ r, ι r = t
      · obtain ⟨r, rfl⟩ := h2
        have e2 : ∃ r', ι r' = ι r := ⟨_, rfl⟩
        have e3 : ∃ r', lam r' = κ (ι r) := ⟨r, (hl r).symm⟩
        have c3 : e3.choose = r := lam.injective (e3.choose_spec.trans (hl r))
        refine ⟨?_, ?_, ?_⟩
        · show (h.σ.viaFintypeEmbedding ι).viaFintypeEmbedding κ (κ (ι r)) = h.σ.viaFintypeEmbedding lam (κ (ι r))
          rw [Equiv.Perm.viaFintypeEmbedding_apply_image, Equiv.Perm.viaFintypeEmbedding_apply_image, hl, hl,
            Equiv.Perm.viaFintypeEmbedding_apply_image]
        · simp only [along, dif_pos e1, chosen κ _ e1, dif_pos e2, chosen ι r e2, dif_pos e3, c3]
        · simp only [along, dif_pos e1, chosen κ _ e1, dif_pos e2, chosen ι r e2, dif_pos e3, c3]
      · have e3 : ¬ ∃ r', lam r' = κ t := fun ⟨r, hr⟩ => h2 ⟨r, κ.injective ((hl r).trans hr)⟩
        refine ⟨?_, ?_, ?_⟩
        · show (h.σ.viaFintypeEmbedding ι).viaFintypeEmbedding κ (κ t) = h.σ.viaFintypeEmbedding lam (κ t)
          rw [Equiv.Perm.viaFintypeEmbedding_apply_image, Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (show t ∉ Set.range ι from h2),
            Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (show κ t ∉ Set.range lam from e3)]
        · simp only [along, dif_pos e1, chosen κ _ e1, dif_neg h2, dif_neg e3]
        · simp only [along, dif_pos e1, chosen κ _ e1, dif_neg h2, dif_neg e3]
    · have e3 : ¬ ∃ r', lam r' = s := fun ⟨r, hr⟩ => h1 ⟨ι r, (hl r).trans hr⟩
      refine ⟨?_, ?_, ?_⟩
      · show (h.σ.viaFintypeEmbedding ι).viaFintypeEmbedding κ s = h.σ.viaFintypeEmbedding lam s
        rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (show s ∉ Set.range κ from h1),
          Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (show s ∉ Set.range lam from e3)]
      · simp only [along, dif_neg h1, dif_neg e3]
      · simp only [along, dif_neg h1, dif_neg e3]
  have ext : ∀ u v : Hold c, u.σ = v.σ → u.b = v.b → u.c = v.c → u = v := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl rfl rfl; rfl
  exact ext _ _ (Equiv.ext fun s => (parts s).1) (funext fun s => (parts s).2.1) (funext fun s => (parts s).2.2)

/-- **5. Going by a middle context is going direct.** -/
theorem carried_twice_is_carried_once {g' g'' : ℕ} : ∀ {g k : ℕ} (f : Fin g ↪ Fin g') (f' : Fin g' ↪ Fin g'') (w : Word Fr g k),
    carry f' (carry f w) = carry (f.trans f') w
  | _, _, _, _, Word.nil _ => rfl
  | _, _, f, f', Word.cons (Fr.hold h) w => by
      show Word.cons (Fr.hold (along (withRef f') (along (withRef f) h))) (carry f' (carry f w)) = Word.cons _ _
      rw [carried_twice_is_carried_once f f' w, along_twice (withRef f) (withRef f') (withRef (f.trans f')) (withRef_trans f f') h]
  | _, _, f, f', Word.cons (Fr.draw o) w => by
      show Word.cons (Fr.draw (via f' (via f o))) (carry f' (carry f w)) = Word.cons _ _
      rw [carried_twice_is_carried_once f f' w]; rfl

/-- The wider context's seat lies over the narrower's: both are at every listed output marked, with no record kept. -/
theorem the_seat_reads_the_same {g g' : ℕ} (f : Fin g ↪ Fin g') : only (withRef f) (seat g').1 = (seat g).1 ∧ (seat g').2 = (seat g).2.image (via f) := by
  refine ⟨funext fun p => ?_, rfl⟩
  obtain ⟨r, b⟩ := p
  refine Fin.cases ?_ (fun r => ?_) r <;> rfl

end APFSib.OneContextMadeFiner
