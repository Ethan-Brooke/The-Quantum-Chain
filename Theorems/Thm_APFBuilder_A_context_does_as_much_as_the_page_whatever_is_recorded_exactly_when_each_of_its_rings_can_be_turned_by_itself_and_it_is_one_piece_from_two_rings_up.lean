/-
name: APFBuilder_A_context_does_as_much_as_the_page_whatever_is_recorded_exactly_when_each_of_its_rings_can_be_turned_by_itself_and_it_is_one_piece_from_two_rings_up
title: A context does as much as the page whatever is recorded exactly when each of its rings can be turned by itself and it is one piece from two rings up
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, session EthanBrooke-01WrrBvu, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Whatever is recorded, every list of runs that the page lets by has a list of the context's own that may be done, with the same share and the same state left. One way only: it does not say that the two do the same. The common knock and a test for each reading then follow.
 Proved here: lines_let_by, let_by_is_turns, ph_tells, turns_leave, any_turns, the_common_knock, any_reading_is_reached, in_the_class, list_match, it_does_as_much_whatever_is_recorded, Real'.mul, Real'.star, Real'.sum, what_leaves_all_but, real_event, marked_outer, ownLine_let_by, ownLine_mat, it_turns_by_itself, as_much_whatever_is_recorded_exactly_when, the_drawn_example_does.
note: The builder's 696, passed by Auditor 336 as a one-way companion. What is compared is menus of events: finite lists of completed runs that may be done, their shares, and the state left. A share here is a fresh test, run as on a blank page, and that test may be held back at that book. The rule on the context looks at the completed run, and the rule of the page at each line. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_WhatItIsToLeaveARecordAsItWasAndForALineOfThePageToLetARunByAndToDoAsMuchWhateverIsRecorded
import Theorems.Thm_APFSib_The_drawn_example_stands_for_every_context_of_as_many_rings_that_has_the_common_knock_and_tests_of_its_own_and_is_one_piece_and_no_context_does_more
import Definitions.Def_APFSib_RunsAndTestsThatAreAContextsOwnItsSharesAndDensitiesAndWhatItIsForItsEventsToMatchTheDrawnExamples

set_option autoImplicit false

namespace APFBuilder.OnceARecordIsKept

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant (outerOf rho outerOf_ends Kept)

open APFSib.EveryContext APFSib.AnyContext APFSib.StandsFor

open APFSib.DrawnOccupant (DataRun Settled' data testsOf they_test MarksAll settled_by_the_readings phases_data ph_on outOf_crossed crossed)

open APFSib.TheMoverDrawn (Name on Out runs doesTo twoMovers outOf)

open APFBuilder.TheBookDrawn (held Touches)

open scoped ComplexOrder

variable {n : ℕ} {F : Context n}

/-- what the page lets by, once some record stands: each ring is turned by its own line, and a ring with a record not at all -/
theorem lines_let_by {K : Finset (Rd n)} (hK : K.Nonempty) (w : List (Name (n + 1) 2)) : (∀ ℓ ∈ w, held K ℓ = false) →
    ∃ d : Fin n → ℕ, (∀ o ∈ K, d o.1 = 0) ∧ ∀ p : Fin (n + 1) → Out, runs (twoMovers n) w p 0 = p 0 ∧ ∀ r : Fin n, runs (twoMovers n) w p r.succ = on^[d r] (p r.succ) := by
  induction w with
  | nil => exact fun _ => ⟨fun _ => 0, fun _ _ => rfl, fun p => ⟨rfl, fun _ => rfl⟩⟩
  | cons ℓ w ih =>
    intro h
    obtain ⟨d, d0, e⟩ := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
    have hℓ := h ℓ List.mem_cons_self
    have no : ∀ o ∈ K, ¬ Touches ℓ o := fun o ho t => by simp only [held, decide_eq_false_iff_not] at hℓ; exact hℓ ⟨o, t, ho⟩
    obtain ⟨o₀, h₀⟩ := hK
    cases ℓ with
    | inr j => exact absurd trivial (no o₀ h₀)
    | inl j =>
      have j0 : j ≠ 0 := fun c => no o₀ h₀ (Or.inl c)
      obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.2 j0
      have os : ∀ o ∈ K, o.1 ≠ s := fun o ho c => no o ho (Or.inr (by rw [c]))
      refine ⟨Function.update d s (d s + 1), fun o ho => by rw [Function.update_of_ne (os o ho), d0 o ho], fun p => ?_⟩
      have c : runs (twoMovers n) (.inl s.succ :: w) p = runs (twoMovers n) w (Function.update p s.succ (on (p s.succ))) := rfl
      rw [c]
      refine ⟨by rw [(e _).1, Function.update_of_ne (Fin.succ_ne_zero s).symm], fun r => ?_⟩
      rw [(e _).2]
      by_cases rs : r = s
      · subst rs; rw [Function.update_self, Function.update_self, Function.iterate_succ_apply]
      · rw [Function.update_of_ne (fun c => rs (Fin.succ_injective _ c)), Function.update_of_ne rs]

theorem let_by_is_turns {K : Finset (Rd n)} (hK : K.Nonempty) {u : DataRun n} (h : LetBy K u) : ∃ d : Fin n → ℕ, (∀ o ∈ K, d o.1 = 0) ∧ u.mat = turns d := by
  obtain ⟨d, d0, e⟩ := lines_let_by hK u.lines h
  refine ⟨d, d0, (u.mat_is_settled _ fun x => funext fun r => ?_).symm⟩
  rw [phases_data, outOf_crossed, (e _).1, (e _).2, turns, mulVec_diagonal, phases_data, ph_on]; ring

theorem ph_tells : ∀ a b c d : Bool, ph a b = ph c d → a = c ∧ b = d := fun a b c d h => by
  revert h; cases a <;> cases b <;> cases c <;> cases d <;> simp [ph, Complex.ext_iff] <;> norm_num

/-- a run of a context's own that turns rings singly leaves every ring that it does not turn -/
theorem turns_leave {K : Finset (Rd n)} {u : Own F} {d : Fin n → ℕ} (d0 : ∀ o ∈ K, d o.1 = 0) (e : ract u.word = turns d) : LeavesIt K u := by
  rintro x ⟨r, b⟩ ho
  have := congrFun (a_run_does_what_its_matrix_does u.word (F.reads x)) r
  rw [← Own.does, e, turns, mulVec_diagonal, d0 _ ho, pow_zero, one_mul] at this
  have t := ph_tells _ _ _ _ this
  cases b; exacts [t.1, t.2]

theorem any_turns (h : EachTurns F) (d : Fin n → ℕ) : ∃ w ∈ holdsIn F, ract w = turns d := by
  have one : ∀ (r : Fin n) (k : ℕ), ∃ w ∈ holdsIn F, ract w = diagonal (Function.update 1 r (Complex.I ^ k)) := fun r k => by
    induction k with
    | zero => exact ⟨[], doing_nothing_is_a_hold F, by simp [ract, show (Function.update (1 : Fin n → ℂ) r 1) = 1 from Function.update_eq_self r 1]⟩
    | succ k ih =>
      obtain ⟨w, hw, e⟩ := ih; obtain ⟨v, hv, e'⟩ := h r
      refine ⟨v ++ w, one_after_another F hv hw, ?_⟩
      rw [ract_app, e, e', D, diagonal_mul_diagonal]; congr 1; funext s
      by_cases c : s = r
      · subst c; simp [pow_succ']
      · simp [c]
  have all : ∀ S : Finset (Fin n), ∃ w ∈ holdsIn F, ract w = diagonal fun r => if r ∈ S then Complex.I ^ d r else 1 := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨[], doing_nothing_is_a_hold F, by simp [ract]⟩
    | insert r S hr ih =>
      obtain ⟨w, hw, e⟩ := ih; obtain ⟨v, hv, e'⟩ := one r (d r)
      refine ⟨v ++ w, one_after_another F hv hw, ?_⟩
      rw [ract_app, e, e', diagonal_mul_diagonal]; congr 1; funext s
      by_cases c : s = r
      · subst c; simp [hr]
      · simp [c]
  obtain ⟨w, hw, e⟩ := all Finset.univ
  exact ⟨w, hw, by rw [e, turns]; simp⟩

theorem the_common_knock (h : EachTurns F) : ∃ w ∈ holdsIn F, ract w = Complex.I • 1 := by
  obtain ⟨w, hw, e⟩ := any_turns h fun _ => 1
  exact ⟨w, hw, by rw [e, turns, smul_one_eq_diagonal]; simp⟩

theorem any_reading_is_reached (h : EachTurns F) : Reached (holdsIn F) := fun o => by
  have q : ∀ a b : Bool, ∃ k : ℕ, ph a b = Complex.I ^ k * ph true true := by
    intro a b
    cases a <;> cases b
    · exact ⟨2, by simp [ph]⟩
    · exact ⟨1, by simp [ph]⟩
    · exact ⟨3, by simp [ph, pow_succ]⟩
    · exact ⟨0, by simp [ph]⟩
  choose d hd using fun r : Fin n => q (o (r, false)) (o (r, true))
  obtain ⟨w, hw, e⟩ := any_turns h d
  refine ⟨w, hw, APFSib.DrawnOccupant.phases_tell _ _ (funext fun r => ?_)⟩
  rw [a_run_does_what_its_matrix_does, e, turns, mulVec_diagonal]; exact (hd r).symm

/-- **the two conditions give the three:** a context whose rings can each be turned by itself, and that is one piece, is in Sib's class -/
theorem in_the_class (h : EachTurns F) (op : OnePiece (holdsIn F)) : InClass F := ⟨the_common_knock h, own_tests_exactly_when_reached.2 (any_reading_is_reached h), op⟩

theorem list_match {α β γ : Type*} {A : α → Prop} {B : β → Prop} (f : α → γ) (g : β → γ) (h : ∀ a, A a → ∃ b, B b ∧ g b = f a) (l : List α) (hl : ∀ a ∈ l, A a) :
    ∃ l' : List β, (∀ b ∈ l', B b) ∧ l'.map g = l.map f := by
  induction l with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons a l ih =>
    obtain ⟨b, hb, e⟩ := h a (hl a (by simp)); obtain ⟨l', c, e'⟩ := ih fun x hx => hl x (by simp [hx])
    exact ⟨b :: l', by simpa using ⟨hb, c⟩, by simp [e, e']⟩

/-- **1. Two conditions are enough, whatever is recorded.** If each ring can be turned by itself, and the context is one piece, it does as much as the page on a blank page and while any records stand -/
theorem it_does_as_much_whatever_is_recorded (h : EachTurns F) (op : OnePiece (holdsIn F)) (K : Finset (Rd n)) : DoesAsMuch F K := by
  intro m M' let_by N L hN hL
  rcases K.eq_empty_or_nonempty with rfl | hK
  · obtain ⟨k, hk, M, e⟩ := in_one_piece_it_has_no_less (the_common_knock h) op M' N L hN hL
    exact ⟨k, hk, M, fun o S _ u _ x p hp => absurd hp (Finset.notMem_empty p), e⟩
  · have run : ∀ u : DataRun n, LetBy K u → ∃ v : Own F, LeavesIt K v ∧ ract v.word = ract u.word := fun u hu => by
      obtain ⟨d, d0, e⟩ := let_by_is_turns hK hu
      obtain ⟨w, hw, e'⟩ := any_turns h d
      obtain ⟨v, hv⟩ := own_of hw
      exact ⟨v, turns_leave d0 (hv.trans e'), (hv.trans e').trans e.symm⟩
    have fam : ∀ S : List (DataRun n), (∀ u ∈ S, LetBy K u) → ∃ S' : List (Own F), (∀ v ∈ S', LeavesIt K v) ∧ runNum (words S') = runNum (APFSib.DrawnOccupant.words S) := fun S hS => by
      obtain ⟨S', a, e⟩ := list_match (fun u : DataRun n => ract u.word) (fun v : Own F => ract v.word) run S hS
      refine ⟨S', a, ?_⟩
      rw [runNum, runNum, words, APFSib.DrawnOccupant.words, List.map_map, List.map_map]; exact congrArg List.sum e
    choose M a e using fun o => list_match (fun S : List (DataRun n) => runNum (APFSib.DrawnOccupant.words S)) (fun S' : List (Own F) => runNum (words S')) fam (M' o) (let_by o)
    refine ⟨1, le_rfl, M, a, fun o => matched le_rfl ?_ hN hL⟩
    rw [List.map_map, List.map_map]
    refine (e o).trans (List.map_congr_left fun S _ => ?_)
    simp

theorem Real'.mul {M M' : Matrix (Fin n) (Fin n) ℂ} (h : Real' M) (h' : Real' M') : Real' (M * M') := fun a b => by
  rw [Matrix.mul_apply, Complex.im_sum]; exact Finset.sum_eq_zero fun c _ => by rw [Complex.mul_im, h, h']; simp

theorem Real'.star {M : Matrix (Fin n) (Fin n) ℂ} (h : Real' M) : Real' Mᴴ := fun a b => by rw [conjTranspose_apply]; simp [h b a]

theorem Real'.sum {l : List (Matrix (Fin n) (Fin n) ℂ)} (h : ∀ M ∈ l, Real' M) : Real' l.sum := by
  induction l with
  | nil => intro a b; simp
  | cons M l ih => intro a b; rw [List.sum_cons, Matrix.add_apply, Complex.add_im, h M (by simp), ih (fun x hx => h x (by simp [hx])) a b, add_zero]

/-- a run that leaves every ring but `r` as it was turns `r` by itself: its matrix has one number on it that is not 1 -/
theorem what_leaves_all_but {r : Fin n} {u : Own F} (h : LeavesIt (allBut r) u) : ∃ z : ℂ, z * star z = 1 ∧ ract u.word = diagonal (Function.update 1 r z) := by
  set A := ract u.word with hA
  have row : ∀ a, a ≠ r → ∀ b, A a b = (1 : Matrix (Fin n) (Fin n) ℂ) a b := by
    let B : Matrix (Fin n) (Fin n) ℂ := fun a b => if a = r then (1 : Matrix (Fin n) (Fin n) ℂ) a b else A a b
    have B1 : B = 1 := settled_by_the_readings _ _ fun o => by
      funext a
      obtain ⟨x, rfl⟩ := F.every o
      by_cases c : a = r
      · subst c; simp [B, mulVec, dotProduct]
      · have := congrFun (a_run_does_what_its_matrix_does u.word (F.reads x)) a
        rw [← Own.does] at this
        have g : phases (F.reads (F.run u.steps x)) a = phases (F.reads x) a := by
          simp only [phases]; rw [h x (a, false) (by simp [allBut, c]), h x (a, true) (by simp [allBut, c])]
        rw [one_mulVec, ← g, this]; simp [B, mulVec, dotProduct, c, hA]
    intro a c b
    have := congrFun (congrFun B1 a) b
    simpa [B, c] using this
  have uni : A * Aᴴ = 1 := mul_eq_one_comm.1 (ract_unitary _)
  have off : ∀ b, b ≠ r → A r b = 0 := fun b c => by
    have := congrFun (congrFun uni r) b
    rw [Matrix.mul_apply, Finset.sum_eq_single b (fun x _ hx => by rw [conjTranspose_apply, row b c, Matrix.one_apply_ne hx.symm]; simp) (by simp), conjTranspose_apply, row b c, Matrix.one_apply_eq,
      Matrix.one_apply_ne c.symm] at this
    simpa using this
  refine ⟨A r r, ?_, ?_⟩
  · have := congrFun (congrFun uni r) r
    rwa [Matrix.mul_apply, Finset.sum_eq_single r (fun x _ hx => by rw [off x hx, zero_mul]) (by simp), conjTranspose_apply, Matrix.one_apply_eq] at this
  · ext a b
    by_cases c : a = r
    · subst c
      by_cases d : b = a
      · subst d; simp
      · rw [off b d, diagonal_apply_ne _ (Ne.symm d)]
    · rw [row a c]
      by_cases d : a = b
      · subst d; simp [c]
      · rw [Matrix.one_apply_ne d, diagonal_apply_ne _ d]

theorem real_event {A : Matrix (Fin n) (Fin n) ℂ} (hA : Real' A) (E : List (Matrix (Fin n) (Fin n) ℂ)) (h : ∀ M ∈ E, Real' M) : Real' (E.map fun M => M * A * Mᴴ).sum :=
  Real'.sum fun X hX => by obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hX; exact ((h M hM).mul hA).mul (h M hM).star

theorem marked_outer (a b : Fin n) : outerOf (marked₁ (n := n)) a b = 1 := by
  have p : phases (fun _ : Fin n × Bool => true) = fun _ => -1 := phases_raised
  simp [marked₁, outerOf, famNum, p, vecMulVec]

theorem ownLine_let_by (r : Fin n) : LetBy (allBut r) (ownLine r) := by
  intro ℓ hℓ
  rw [ownLine, List.mem_singleton] at hℓ; subst hℓ
  simp only [held, decide_eq_false_iff_not]
  rintro ⟨o, t, ho⟩
  rcases t with c | c
  · exact Fin.succ_ne_zero r c
  · exact (Finset.mem_filter.1 ho).2 (Fin.succ_injective _ c).symm

theorem ownLine_mat (r : Fin n) : (ownLine r).mat = D r := by
  refine ((ownLine r).mat_is_settled _ fun x => funext fun s => ?_).symm
  rw [phases_data, outOf_crossed, D, mulVec_diagonal, phases_data]
  show star (ph (Function.update (outOf x.1) r.succ (on (outOf x.1 r.succ)) 0).1 (Function.update (outOf x.1) r.succ (on (outOf x.1 r.succ)) 0).2) *
    ph (Function.update (outOf x.1) r.succ (on (outOf x.1 r.succ)) s.succ).1 (Function.update (outOf x.1) r.succ (on (outOf x.1 r.succ)) s.succ).2 = _
  rw [Function.update_of_ne (Fin.succ_ne_zero r).symm]
  by_cases c : s = r
  · subst c
    have := ph_on 1 (outOf x.1 s.succ)
    rw [Function.update_self, Function.update_self]; simp only [Function.iterate_one, pow_one] at this; rw [this]; ring
  · rw [Function.update_of_ne (fun e => c (Fin.succ_injective _ e)), Function.update_of_ne c]; simp

/-- **2. It takes no less.** Let the outputs of every ring but `r` be recorded, and let there be another ring than `r`. If the context then does as much as the page, it can turn ring `r` by itself -/
theorem it_turns_by_itself {r s : Fin n} (rs : s ≠ r) (h : DoesAsMuch F (allBut r)) : ∃ w ∈ holdsIn F, ract w = D r := by
  obtain ⟨k, hk, M, leaves, e⟩ := h 1 (fun _ => asked r) (fun _ S hS u hu => by
    rw [asked, List.mem_singleton] at hS; subst hS
    rcases List.mem_cons.1 hu with rfl | hu
    · exact fun ℓ hℓ => absurd hℓ List.not_mem_nil
    · rw [List.mem_singleton.1 hu]; exact ownLine_let_by r) 1 1 le_rfl le_rfl
  -- one of its runs has a number that is not real, for else no state it leaves could have one
  have some : ∃ S ∈ M 0, ∃ u ∈ S, ¬ Real' (ract u.word) := by
    by_contra none
    push Not at none
    obtain ⟨G, hG⟩ := states_read_anything (F := F) (marked₁ (n := n))
    have kept : ∃ P ∈ marked₁ (n := n), famNum P ≠ 0 := ⟨_, List.mem_singleton.2 rfl, fun c => by
      have := congrFun c r; simp [famNum, phases, ph] at this⟩
    obtain ⟨G', hG'⟩ := APFSib.Lines.every_state_is_read ⟨marked₁, kept⟩
    have rd : readsOf G = G'.1.map (List.map data) := by rw [hG]; exact (congrArg Subtype.val hG').symm
    have d := (e 0).leaves G G'.1 rd
    rw [densityOf, APFSib.Lines.densityOf, made_reads, APFSib.Lines.made_eq, ← rd, hG, rho, rho, outerOf_ends, outerOf_ends] at d
    have re : Real' ((((M 0).map words).map fun S => runNum S * outerOf marked₁ * (runNum S)ᴴ).sum) := by
      have := real_event (A := outerOf (marked₁ (n := n))) (fun a b => by rw [marked_outer]; simp) (((M 0).map words).map runNum) fun X hX => by
        rw [List.map_map] at hX
        obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hX
        refine Real'.sum fun Y hY => ?_
        rw [words, List.map_map] at hY
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hY; exact none S hS u hu
      rwa [List.map_map] at this
    have num : runNum (APFSib.DrawnOccupant.words [APFSib.DrawnOccupant.nothing, ownLine r]) = 1 + D r := by
      rw [← APFSib.Lines.num_eq, APFSib.Lines.num_cons, APFSib.Lines.num_cons, APFSib.Lines.does_eq, APFSib.Lines.does_eq, APFSib.DrawnOccupant.mat_nothing.1, ownLine_mat]; simp [APFSib.Lines.num]
    have ent : ∀ a b, ((1 + D r) * outerOf marked₁ * (1 + D r)ᴴ : Matrix (Fin n) (Fin n) ℂ) a b = (1 + Function.update (1 : Fin n → ℂ) r Complex.I a) * star (1 + Function.update (1 : Fin n → ℂ) r Complex.I b) := fun a b => by
      rw [show (1 : Matrix (Fin n) (Fin n) ℂ) + D r = diagonal fun a => 1 + Function.update (1 : Fin n → ℂ) r Complex.I a by rw [D, ← diagonal_one, diagonal_add], diagonal_conjTranspose, mul_diagonal, diagonal_mul, marked_outer]
      simp
    have := congrArg Complex.im (congrFun (congrFun d s) r)
    simp only [asked, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, num, Matrix.smul_apply, smul_eq_mul, ← Complex.ofReal_inv, Complex.im_ofReal_mul] at this
    rw [re s r, mul_zero, ent, Function.update_of_ne rs, Function.update_self] at this
    have tr : 0 < (((1 + D r) * outerOf (marked₁ (n := n)) * (1 + D r)ᴴ).trace).re := by
      rw [trace, Complex.re_sum]
      refine Finset.sum_pos (fun a _ => ?_) ⟨r, Finset.mem_univ r⟩
      rw [diag_apply, ent, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_pos]
      by_cases c : a = r
      · subst c; rw [Function.update_self]; intro z; have := congrArg Complex.re z; simp at this
      · rw [Function.update_of_ne c]; norm_num
    have := (mul_eq_zero.1 this.symm).resolve_left (inv_ne_zero tr.ne')
    simp at this
  obtain ⟨S, hS, u, hu, nr⟩ := some
  obtain ⟨z, zz, m⟩ := what_leaves_all_but (leaves 0 S hS u hu)
  -- a whole complex number of size one that is not real is a quarter turn, forward or back
  have w : Whole z := by have := whole_entry u.word r r; rwa [m, diagonal_apply_eq, Function.update_self] at this
  have im : z.im ≠ 0 := fun c => nr fun a b => by
    rw [m]
    by_cases ab : a = b
    · subst ab
      rw [diagonal_apply_eq]
      by_cases ar : a = r
      · subst ar; rw [Function.update_self, c]
      · rw [Function.update_of_ne ar]; simp
    · rw [diagonal_apply_ne _ ab]; simp
  have quarter : z = Complex.I ∨ z = -Complex.I := by
    obtain ⟨a, b, rfl⟩ := w
    have s := congrArg Complex.re zz
    simp at s im
    have s' : a * a + b * b = 1 := by exact_mod_cast s
    have b0 : b ≠ 0 := fun c => im (by rw [c])
    have bb : 0 < b * b := lt_of_le_of_ne (mul_self_nonneg b) (mul_self_ne_zero.2 b0).symm
    have a0 : a = 0 := by nlinarith [mul_self_nonneg a, mul_self_eq_zero.1 (show a * a = 0 by nlinarith [mul_self_nonneg a])]
    subst a0
    have : b * b = 1 := by linarith
    rcases mul_self_eq_one_iff.1 this with rfl | rfl <;> simp
  rcases quarter with rfl | rfl
  · exact ⟨u.word, u.word_mem, m⟩
  · refine ⟨u.word ++ (u.word ++ u.word), one_after_another F u.word_mem (one_after_another F u.word_mem u.word_mem), ?_⟩
    rw [ract_app, ract_app, m, diagonal_mul_diagonal, diagonal_mul_diagonal, D]; congr 1; funext a
    by_cases c : a = r
    · subst c; simp
    · simp [c]

/-- **3. Exactly then.** From two rings up: a context does as much as the page, on a blank page and whatever is recorded, exactly when each of its rings can be turned by itself and it is one piece -/
theorem as_much_whatever_is_recorded_exactly_when (hn : 2 ≤ n) : (∀ K, DoesAsMuch F K) ↔ EachTurns F ∧ OnePiece (holdsIn F) := by
  constructor
  · intro all
    have h : EachTurns F := fun r => by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      obtain ⟨s, rs⟩ := exists_ne r
      exact it_turns_by_itself rs (all _)
    obtain ⟨T⟩ := own_tests_exactly_when_reached.2 (any_reading_is_reached h)
    refine ⟨h, (one_piece_exactly_when_it_meets_every_question (the_common_knock h) T).2 fun E' N L hN hL => ?_⟩
    obtain ⟨k, hk, M, _, e⟩ := all ∅ 1 (fun _ => E') (fun _ _ _ _ _ ℓ _ => APFBuilder.TheBookDrawn.nothing_holds_a_blank_page ℓ) N L hN hL
    exact ⟨M 0, N, k * L, hN, Nat.mul_pos hk hL, fun T' hT' G G' rd s => (e 0).shares 1 1 one_pos one_pos T T' hT' G G' rd s⟩
  · rintro ⟨h, op⟩ K; exact it_does_as_much_whatever_is_recorded h op K

/-- the drawn example turns each ring by itself: that is the ring's own line -/
theorem the_drawn_example_does (n : ℕ) (hn : 0 < n) : EachTurns (APFSib.DrawnOccupant.onTheData n) ∧ OnePiece (holdsIn (APFSib.DrawnOccupant.onTheData n)) :=
  ⟨fun r => ⟨(ownLine r).word, every_run_is_the_examples_own _, ownLine_mat r⟩, (the_drawn_example_is_one n hn).onePiece⟩

end APFBuilder.OnceARecordIsKept
