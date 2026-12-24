/-
name: APFSEO_One_original_word_still_suffices_when_a_hold_must_keep_each_drawn_reading_at_every_assignment_but_the_old_exchange_can_answer_yes_in_error
title: A single original word still suffices under the strict rule, but the old exchange can give a false positive
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO 004, 23 December 2026. Research under record 196. Record 271, Sib 684, Auditor 314, Builder 672.
status: PROVED (standard axioms or fewer).
statement: For the step of row 5496, runs are exactly the earlier runs that pass the check. The corrected comparison works for any book, at full capacities. The old comparison fails already on a draw and exchange.
note: Original words and the rebuilt pair, rows 4805, 4810, 4811 and 4813. Admission does not identify the prices of two runs.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
 The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheHoldCheckForTheWholeWordOnTheKeptReadingsOfTheTwoRings

set_option autoImplicit false

namespace APFSEO.Kept004

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open RingExperiment RawRotation WireCheck APFSib.AnyStep

open APFMark.Inside LawsOfForm

theorem exact_execution (m : Made) (l : List (Fr 1 1)) (x y : StM m 1) :
    Executes (runs m) (emit l) x y ↔
      passBook x.2 l ∧ Executes (stepM m) (emit l) x y := by
  induction l generalizing x with
  | nil => exact ⟨fun h => ⟨trivial,h⟩,And.right⟩
  | cons f l ih =>
    cases f with
    | hold h =>
      constructor
      · rintro ⟨z,⟨rfl,a⟩,b⟩
        obtain ⟨c,d⟩ := (ih _).mp b
        refine ⟨⟨a,c⟩,_,⟨rfl,?_⟩,d⟩
        intro p hp
        change readAgainst (m.outs 1 (m.act 1 h x.1)) p = _
        rw [m.acts]
        exact a p hp _
      · rintro ⟨⟨a,c⟩,z,⟨rfl,_⟩,d⟩
        exact ⟨_,⟨rfl,a⟩,(ih _).mpr ⟨c,d⟩⟩
    | draw p =>
      constructor
      · rintro ⟨z,⟨rfl,a⟩,b⟩
        obtain ⟨c,d⟩ := (ih _).mp b
        exact ⟨c,_,⟨rfl,a⟩,d⟩
      · rintro ⟨c,z,⟨rfl,a⟩,d⟩
        exact ⟨_,⟨rfl,a⟩,(ih _).mpr ⟨c,d⟩⟩

/-- Same execution endpoints, same spent union and no change of capacity. -/
theorem exact_test (m : Made) (e : NNReal) (C : ℕ → NNReal) (l : List (Fr 1 1)) (x : StM m 1) :
    test m e C x ⟨1,emit l⟩ ↔ passBook x.2 l ∧ CtM m e C 1 x ⟨1,emit l⟩ := by
  constructor
  · rintro ⟨⟨y,r⟩,b⟩
    obtain ⟨p,q⟩ := (exact_execution m l x y).mp r
    exact ⟨p,⟨y,q⟩,b⟩
  · rintro ⟨p,⟨y,q⟩,b⟩
    exact ⟨⟨y,(exact_execution m l x y).mpr ⟨p,q⟩⟩,b⟩

theorem preflight_iff (l : List (Fr 1 1)) (B : Book) (o : PairState) :
    preflight l B o = true ↔ passBook B l := by
  unfold preflight
  induction l generalizing B with
  | nil => exact iff_of_true rfl trivial
  | cons f l ih =>
    cases f with
    | hold h => rw [scan,Bool.and_eq_true,decide_eq_true_eq,ih]; rfl
    | draw p => exact ih _

theorem encoded_again (l : List (Fr 1 1)) (z : Mem) (o : PairState) (B : Book)
    (t : encodes z o B) : encodes (repaired (preflight l) 1 z) o B := by
  refine ⟨repair_tracks _ _ _ _ t.1,?_⟩
  have a : (repaired (preflight l) 1 z).1 = z.1 := funext fun i => rotated_book _ 1 _ i
  rw [← t.2]
  unfold WireCheck.book
  rw [a]

theorem checked_iff (m : Made) (e : NNReal) (l : List (Fr 1 1)) (x : StM m 1) (z : Mem)
    (t : encodes z (m.outs 1 x.1) x.2) :
    follows z (checked l) ↔ test m e (fun _ => e * 2) x ⟨1,emit l⟩ := by
  rw [checked,local_iff,preflight_iff,t.2,program_runs _ _ _ _ (encoded_again l _ _ _ t),
      exact_test]
  exact and_congr_right fun _ => ⟨fun r => ⟨r,budget _ _⟩,fun r => r.1⟩

theorem checked_given (m : Made) (e : NNReal) (l : List (Fr 1 1)) (x : StM m 1) (z : Mem)
    (t : tracks z (m.outs 1 x.1)) :
    follows z (givenBook x.2 l) ↔ test m e (fun _ => e * 2) x ⟨1,emit l⟩ := by
  rw [givenBook,check_iff,preflight_iff,
      translated_runs _ _ _ _ (sample_tracks (preflight l x.2) _ _ t),exact_test]
  exact and_congr_right fun _ => ⟨fun r => ⟨r,budget _ _⟩,fun r => r.1⟩

theorem fixed_book (B : Book) (w : WordFrom Fr 1) :
    ∃ v : W, ∀ (m : Made) (e : NNReal) (x : StM m 1) (z : Mem),
      x.2 = B → tracks z (m.outs 1 x.1) →
      (follows z v ↔ test m e (fun _ => e * 2) x w) := by
  obtain ⟨k,w⟩ := w
  obtain ⟨l,r⟩ := flatten w
  rw [r]
  refine ⟨givenBook B l,?_⟩
  rintro m e x z rfl t
  exact checked_given _ _ _ _ _ t

theorem every_book (w : WordFrom Fr 1) :
    ∃ v : W, ∀ (m : Made) (e : NNReal) (x : StM m 1) (z : Mem),
      encodes z (m.outs 1 x.1) x.2 →
      (follows z v ↔ test m e (fun _ => e * 2) x w) := by
  obtain ⟨k,w⟩ := w
  obtain ⟨l,r⟩ := flatten w
  rw [r]
  exact ⟨checked l, fun m e x z t => checked_iff _ _ _ _ _ t⟩

theorem exchange_empty (B : Book) : intact B exchangeHold ↔ B = ∅ := by
  constructor
  · intro a
    by_contra ne
    obtain ⟨⟨i,b⟩,hi⟩ := Finset.nonempty_iff_ne_empty.mpr ne
    have t := a (i,b) hi (place plusQ)
    rw [exchange_rel] at t
    fin_cases i
    cases b <;> exact Bool.noConfusion t
  · rintro rfl p hp
    exact False.elim (Finset.notMem_empty p hp)

theorem common_intact (B : Book) : intact B (commonHold 2) := by
  intro p _ o
  rw [the_common_hold_is_the_common_knock]
  exact congrFun (co_rotate o 1) p

theorem exchange (m : Made) (e : NNReal) (x : StM m 1) :
    test m e (fun _ => e * 2) x exchangeWord ↔ x.2 = ∅ := by
  rw [show exchangeWord = ⟨1,emit [.hold exchangeHold]⟩ from rfl,exact_test]
  constructor
  · exact fun h => (exchange_empty _).mp h.1.1
  · intro h
    exact ⟨⟨(exchange_empty _).mpr h,trivial⟩,
      (exchange_admitted m x e).mpr ((exchange_iff _ _).mpr (Or.inl h))⟩

theorem exchange_check (m : Made) (x : StM m 1) (z : Mem)
    (t : encodes z (m.outs 1 x.1) x.2) :
    follows z (checked [.hold exchangeHold]) ↔ x.2 = ∅ :=
  (checked_iff m 1 _ x z t).trans (exchange m 1 x)

theorem history_needed :
    ¬ ∃ v : W, ∀ (x : StM ofMarks 1) (z : Mem), tracks z (ofMarks.outs 1 x.1) →
      (follows z v ↔ test ofMarks 1 (fun _ => 1 * 2) x exchangeWord) := by
  rintro ⟨v,h⟩
  obtain ⟨r,_⟩ := ofMarks.every 1 (place opposed)
  have t : tracks (pack r) (ofMarks.outs 1 r) := ⟨_,all_pairs _,rfl⟩
  have a := h (r,∅) _ t
  have b := h (r,{(0,false)}) _ t
  rw [exchange] at a b
  exact Finset.singleton_ne_empty _ (b.mp (a.mpr rfl))

theorem probe_rejected (m : Made) (e : NNReal) (x : StM m 1) :
    ¬ test m e (fun _ => e * 2) x ⟨1,emit probeList⟩ := by
  intro h
  have p := ((exact_test _ _ _ _ _).mp h).1
  have a : intact (insert (0,false) x.2) exchangeHold := p.1
  exact Finset.insert_ne_empty _ _ ((exchange_empty _).mp a)

/-- A successful first draw, from an empty book, witnesses the difference.
    Both relative outputs are true at this input. -/
theorem old_false_positive (m : Made) (e : NNReal) :
    ∃ (x : StM m 1) (z : Mem), x.2 = ∅ ∧ encodes z (m.outs 1 x.1) x.2 ∧
      (∃ y, (runs m) 1 1 (.draw (0,false)) x y) ∧
      follows z (translate ∅ probeList) ∧ follows z (program probeList) ∧
      ¬ test m e (fun _ => e * 2) x ⟨1,emit probeList⟩ := by
  obtain ⟨r,hr⟩ := m.every 1 (place opposed)
  let x : StM m 1 := (r,∅)
  let y : StM m 1 := (r,insert (0,false) ∅)
  obtain ⟨z,t⟩ := all_inputs (m.outs 1 x.1) x.2
  have lit : readAgainst (m.outs 1 r) (0,false) = true := by rw [hr]; rfl
  have a : WireCheck.allowed m exchangeHold y := by
    apply (exchange_iff _ _).mpr
    right
    change relative (m.outs 1 r) _ = relative (m.outs 1 r) _
    rw [hr]
    rfl
  obtain ⟨u,v⟩ := a
  have old : ∃ u, Executes (stepM m) (emit probeList) x u :=
    ⟨u, y, ⟨rfl,lit⟩, u, v, rfl⟩
  exact ⟨x,z,rfl,t,⟨y,rfl,lit⟩,(translated_runs m probeList x z t.1).mpr old,
    (program_runs m probeList x z t).mpr old,probe_rejected m e x⟩

/-- The rebuilt turn and common turn really run when there is no record yet.
    The two costs concern the displayed paths, not a lower bound on all representations. -/
theorem path_prices (m : Made) (e : NNReal) (r : m.X 1) (z : Mem)
    (t : tracks z (m.outs 1 r)) :
    let w := emit [.hold turn,.hold (commonHold 2)]
    (∃ y, Executes (runs m) w (r,∅) y ∧
      m.outs 1 y.1 = doneTo (rotating [turn]) (m.outs 1 r)) ∧
    calibration e 1 (resource 1 ⟨1,w⟩) = 0 ∧
    (∃ u, Executes APFMark.Words.step (start (.nil G)) z u ∧
      tracks u (doneTo (rotating [turn]) (m.outs 1 r))) ∧
    APFMark.Words.calibration G (charge (start (.nil G))) = 2 := by
  intro w
  refine ⟨?_,rebuilt_step e,literal_step _ _ t,price _⟩
  let a : StM m 1 := (m.act 1 turn r,∅)
  let b : StM m 1 := (m.act 1 (commonHold 2) a.1,∅)
  refine ⟨b,⟨a,⟨rfl,fun p hp => (Finset.notMem_empty p hp).elim⟩,
      b,⟨rfl,common_intact ∅⟩,rfl⟩,?_⟩
  change m.outs 1 (m.act 1 _ (m.act 1 _ r)) = _
  rw [m.acts,m.acts]
  rfl

theorem reflection (m : Made) (e : NNReal) (x y : StM m 1) (z u : Mem)
    (a : encodes z (m.outs 1 x.1) x.2) (b : encodes u (m.outs 1 y.1) y.2)
    (same : ∀ v : W, follows z v ↔ follows u v) :
    test m e (fun _ => e * 2) x = test m e (fun _ => e * 2) y := by
  funext w
  obtain ⟨v,h⟩ := every_book w
  exact propext (((h m e _ _ a).symm.trans (same v)).trans (h m e _ _ b))

/-- Equal books and equal earlier continuation profiles suffice at any capacity. -/
theorem transfer (m : Made) (e : NNReal) (C : ℕ → NNReal) (x y : StM m 1)
    (b : x.2 = y.2) (a : CtM m e C 1 x = CtM m e C 1 y) :
    test m e C x = test m e C y := by
  funext w
  obtain ⟨k,w⟩ := w
  obtain ⟨l,r⟩ := flatten w
  apply propext
  rw [r,exact_test,exact_test,b,a]

theorem separation (m : Made) (e : NNReal) (C : ℕ → NNReal) (x : StM m 1) :
    let y : StM m 1 := (m.act 1 (commonHold 2) x.1,x.2)
    test m e C y = test m e C x ∧
    ∀ z u : Mem, encodes z (m.outs 1 x.1) x.2 →
      encodes u (m.outs 1 y.1) y.2 → (follows u absoluteTest ↔ ¬ follows z absoluteTest) := by
  intro y
  refine ⟨transfer m e C y x rfl ?_,(WireCheck.strict m e x).2⟩
  have h := the_common_knock_leaves_the_object m e C 1 x
  exact congrArg (Quot.lift (fun a => CtM m e C 1 a) (fun _ _ r => r)) h

theorem final_draw (m : Made) (e : NNReal) (C : ℕ → NNReal) (x : StM m 1)
    (empty : x.2 = ∅) (l : List (Hold 2)) (b : Bool) :
    test m e C x ⟨1,offer l b⟩ ↔ CtM m e C 1 x ⟨1,offer l b⟩ := by
  suffices H : ∃ v : List (Fr 1 1), offer l b = emit v ∧ passBook ∅ v by
    obtain ⟨v,h,a⟩ := H
    rw [h,exact_test,empty,and_iff_right a]
  induction l with
  | nil => exact ⟨[.draw (0,b)],rfl,trivial⟩
  | cons h l ih =>
    obtain ⟨v,i,p⟩ := ih
    refine ⟨.hold h :: v,?_,⟨fun a ha => (Finset.notMem_empty a ha).elim,p⟩⟩
    rw [offer,i]
    rfl

theorem terminal_offers (b : Bool) :
    ∃ v u : W, ∀ (m : Made) (z : Mem),
      encodes z (m.outs 1 (seatM m 1).1) ∅ →
      (follows z v ↔ b = true) ∧ (follows z u ↔ b = false) := by
  obtain ⟨v,h⟩ := every_book ⟨1,offer (rotating (plain2 ++ [turn])) b⟩
  obtain ⟨u,k⟩ := every_book ⟨1,offer (rotating (crossed2 ++ [turn])) b⟩
  refine ⟨v,u,?_⟩
  intro m z t
  obtain ⟨_,_,_,_,_,a,c⟩ := two_ring_experiment m 1
  rw [h m 1 (seatM m 1) z t,k m 1 (seatM m 1) z t,
      final_draw _ _ _ _ rfl,final_draw _ _ _ _ rfl,one_draw_budget,one_draw_budget]
  exact ⟨a b,c b⟩

end APFSEO.Kept004
