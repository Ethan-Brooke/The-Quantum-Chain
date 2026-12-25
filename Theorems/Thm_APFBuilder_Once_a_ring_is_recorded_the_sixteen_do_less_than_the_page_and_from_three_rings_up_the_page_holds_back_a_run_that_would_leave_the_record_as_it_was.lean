/-
name: APFBuilder_Once_a_ring_is_recorded_the_sixteen_do_less_than_the_page_and_from_three_rings_up_the_page_holds_back_a_run_that_would_leave_the_record_as_it_was
title: Once a ring is recorded the sixteen do less than the page and from three rings up the page holds back a run that would leave the record as it was
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, session EthanBrooke-01WrrBvu, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The first is the context of Auditor 331, which is in the class on a blank page. The second is the stricter lock of the page, a choice of the drawing (Auditor 332).
 Proved here: told_shape, in_the_class_and_it_does_less, the_page_holds_back_more.
note: The builder's 696, passed by Auditor 336 as a one-way companion. What is compared is menus of events: finite lists of completed runs that may be done, their shares, and the state left. A share here is a fresh test, run as on a blank page, and that test may be held back at that book. The rule on the context looks at the completed run, and the rule of the page at each line. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_WhatEachRunOfTheSixteenHas
import Theorems.Thm_APFBuilder_A_context_does_as_much_as_the_page_whatever_is_recorded_exactly_when_each_of_its_rings_can_be_turned_by_itself_and_it_is_one_piece_from_two_rings_up
import Theorems.Thm_APFSib_Two_rings_with_two_steps_and_only_sixteen_actions_are_one_piece_with_the_common_knock_and_tests_of_their_own_so_the_class_holds_more_than_the_drawn_example
import Definitions.Def_APFBuilder_WhatItIsToLeaveARecordAsItWasAndForALineOfThePageToLetARunByAndToDoAsMuchWhateverIsRecorded
import Definitions.Def_APFSib_TwoRingsWithTwoStepsAndNothingElse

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

theorem told_shape (u : List Bool) : Shape (ract (told u)) := by
  induction u with
  | nil => exact Or.inl ⟨by simp [told, ract], by simp [told, ract], Or.inl (by simp [told, ract])⟩
  | cons b u ih =>
    rw [told, ract_app]
    set A := ract (told u)
    cases b
    · rw [if_neg (by simp), matZ]
      rcases ih with ⟨p, q, s⟩ | ⟨p, q, s⟩
      · refine Or.inl ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, p], by simp [Matrix.mul_apply, Fin.sum_univ_two, q], ?_⟩
        rcases s with s | s
        · exact Or.inr (by simp [Matrix.mul_apply, Fin.sum_univ_two, s])
        · exact Or.inl (by simp [Matrix.mul_apply, Fin.sum_univ_two, s])
      · refine Or.inr ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, p], by simp [Matrix.mul_apply, Fin.sum_univ_two, q], ?_⟩
        rcases s with s | s
        · exact Or.inr (by simp [Matrix.mul_apply, Fin.sum_univ_two, s])
        · exact Or.inl (by simp [Matrix.mul_apply, Fin.sum_univ_two, s])
    · rw [if_pos rfl, matU]
      rcases ih with ⟨p, q, s⟩ | ⟨p, q, s⟩
      · refine Or.inr ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, p], by simp [Matrix.mul_apply, Fin.sum_univ_two, q], ?_⟩
        rcases s with s | s
        · exact Or.inl (by simp [Matrix.mul_apply, Fin.sum_univ_two, s, mul_comm])
        · exact Or.inr (by simp [Matrix.mul_apply, Fin.sum_univ_two, s, mul_comm])
      · refine Or.inl ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, p], by simp [Matrix.mul_apply, Fin.sum_univ_two, q], ?_⟩
        rcases s with s | s
        · exact Or.inl (by simp [Matrix.mul_apply, Fin.sum_univ_two, s, mul_comm])
        · exact Or.inr (by simp [Matrix.mul_apply, Fin.sum_univ_two, s, mul_comm])

/-- **4. The three conditions are not enough once a record is kept.** The context is in Sib's class. Let the first ring's outputs be recorded. The page can still turn the second ring a quarter by
itself, and merge that with doing nothing. No run of this context's own that leaves the record as it is will match it -/
theorem in_the_class_and_it_does_less : InClass sixteen ∧ ¬ DoesAsMuch sixteen (allBut 1) := by
  refine ⟨sixteen_is_in_the_class, fun h => ?_⟩
  obtain ⟨w, ⟨u, _, d⟩, e⟩ := it_turns_by_itself (F := sixteen) (r := 1) (s := 0) (by decide) h
  have m : ract (told u) = D 1 := by
    rw [← e]; exact one_matrix (F := sixteen) fun x => by rw [← d x]; exact (told_does u x).symm
  have s := told_shape u
  rw [m] at s
  rcases s with ⟨_, _, s | s⟩ | ⟨s, _, _⟩
  · have := congrArg Complex.re s; simp [D] at this
  · have := congrArg Complex.re s; simp [D] at this
  · simp [D] at s

/-- **5. The other way it fails too.** With three rings or more, and one of them recorded, a run that changes two others over leaves the record as it is. It is a run of the drawn example, taken as
a context. The page holds it back, and nothing that the page lets by matches it -/
theorem the_page_holds_back_more {n : ℕ} {a b c : Fin n} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ E : List (List (Own (APFSib.DrawnOccupant.onTheData n))), (∀ S ∈ E, ∀ u ∈ S, LeavesIt {(a, false), (a, true)} u) ∧
      ∀ (E' : APFSib.Lines.Ev n) (N L N' L' : ℕ), (∀ S ∈ E', ∀ u ∈ S, LetBy {(a, false), (a, true)} u) → ¬ Matches E N L E' N' L' := by
  obtain ⟨u, hu⟩ := own_of (F := APFSib.DrawnOccupant.onTheData n) (every_run_is_the_examples_own [.exch (Equiv.swap b c)])
  have mu : ract u.word = P (Equiv.swap b c) := by rw [hu]; simp [ract, rmat]
  have Pe : ∀ i j, P (Equiv.swap b c) i j = if j = Equiv.swap b c i then 1 else 0 := fun i j => rfl
  refine ⟨[[u]], fun S hS v hv => ?_, fun E' N L N' L' let_by m => ?_⟩
  · rw [List.mem_singleton] at hS; subst hS; rw [List.mem_singleton] at hv; subst hv
    rintro x ⟨r, i⟩ ho
    have ra : r = a := by simp at ho; rcases ho with h | h <;> exact h.1
    subst ra
    have := congrFun (a_run_does_what_its_matrix_does v.word ((APFSib.DrawnOccupant.onTheData n).reads x)) r
    rw [← Own.does, mu, mulVec, dotProduct, Finset.sum_eq_single r (fun j _ hj => by rw [Pe, Equiv.swap_apply_of_ne_of_ne ab ac, if_neg hj, zero_mul]) (by simp), Pe,
      Equiv.swap_apply_of_ne_of_ne ab ac, if_pos rfl, one_mul] at this
    have t := ph_tells _ _ _ _ this
    cases i; exacts [t.1, t.2]
  · let Z : List (List (Outs n)) := [APFSib.Joined.byItself b true true]
    have z : famNum (APFSib.Joined.byItself b true true) = Pi.single b (2 * ph true true) := APFSib.Joined.number_by_itself b true true
    have two : (2 : ℂ) * ph true true ≠ 0 := by simp [ph]
    have oZ : ∀ i j, outerOf Z i j = if i = b ∧ j = b then (2 * ph true true) * star (2 * ph true true) else 0 := fun i j => by
      simp only [Z, outerOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, z, vecMulVec_apply, Pi.star_apply, Pi.single_apply]
      by_cases hi : i = b <;> by_cases hj : j = b <;> simp [hi, hj]
    have kept : ∃ P ∈ Z, famNum P ≠ 0 := ⟨_, List.mem_singleton.2 rfl, fun e => two (by have := congrFun e b; rwa [z, Pi.single_eq_same] at this)⟩
    obtain ⟨G, hG⟩ := states_read_anything (F := APFSib.DrawnOccupant.onTheData n) Z
    obtain ⟨G', hG'⟩ := APFSib.Lines.every_state_is_read ⟨Z, kept⟩
    have rd : readsOf G = G'.1.map (List.map data) := by rw [hG]; exact (congrArg Subtype.val hG').symm
    have d := m.leaves G G'.1 rd
    rw [densityOf, APFSib.Lines.densityOf, made_reads, APFSib.Lines.made_eq, ← rd, hG, rho, rho, outerOf_ends, outerOf_ends] at d
    have ent : ∀ M : Matrix (Fin n) (Fin n) ℂ, ∀ i, (M * outerOf Z * Mᴴ) i i = M i b * ((2 * ph true true) * star (2 * ph true true)) * star (M i b) := fun M i => by
      rw [Matrix.mul_apply, Finset.sum_eq_single b (fun j _ hj => by rw [Matrix.mul_apply, Finset.sum_eq_zero fun k _ => by rw [oZ, if_neg fun h => hj h.2, mul_zero], zero_mul]) (by simp), Matrix.mul_apply,
        Finset.sum_eq_single b (fun j _ hj => by rw [oZ, if_neg fun h => hj h.1, mul_zero]) (by simp), oZ, if_pos ⟨rfl, rfl⟩, conjTranspose_apply]
    have right : ((E'.map APFSib.DrawnOccupant.words).map fun S => runNum S * outerOf Z * (runNum S)ᴴ).sum c c = 0 := by
      have g : ∀ l : List (Matrix (Fin n) (Fin n) ℂ), (∀ X ∈ l, X c c = 0) → l.sum c c = 0 := fun l hl => by
        induction l with
        | nil => simp
        | cons X l ih => rw [List.sum_cons, Matrix.add_apply, hl X (by simp), ih fun Y hY => hl Y (by simp [hY]), add_zero]
      refine g _ fun X hX => ?_
      rw [List.map_map] at hX
      obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hX
      have q : runNum (APFSib.DrawnOccupant.words S) c b = 0 := by
        have h : ∀ T : List (DataRun n), (∀ v ∈ T, LetBy {(a, false), (a, true)} v) → runNum (APFSib.DrawnOccupant.words T) c b = 0 := fun T hT => by
          induction T with
          | nil => simp [runNum, APFSib.DrawnOccupant.words]
          | cons v T ih =>
            obtain ⟨e, _, he⟩ := let_by_is_turns ⟨_, Finset.mem_insert_self _ _⟩ (hT v (by simp))
            have := ih fun x hx => hT x (by simp [hx])
            rw [show runNum (APFSib.DrawnOccupant.words (v :: T)) = v.mat + runNum (APFSib.DrawnOccupant.words T) by simp [runNum, APFSib.DrawnOccupant.words, DataRun.mat], Matrix.add_apply, this, he, turns,
              diagonal_apply_ne _ bc.symm, add_zero]
        exact h S (let_by S hS)
      show (runNum (APFSib.DrawnOccupant.words S) * outerOf Z * (runNum (APFSib.DrawnOccupant.words S))ᴴ) c c = 0
      rw [ent, q]; simp
    have one : runNum (words [u]) = P (Equiv.swap b c) := by simp [runNum, words, mu]
    have d' := congrFun (congrFun d c) c
    rw [Matrix.smul_apply, Matrix.smul_apply, right, smul_zero] at d'
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one] at d'
    have norm : ∀ i, (P (Equiv.swap b c) * outerOf Z * (P (Equiv.swap b c))ᴴ) i i = if i = c then (2 * ph true true) * star (2 * ph true true) else 0 := fun i => by
      rw [ent, Pe]
      by_cases ic : i = c
      · subst ic; rw [Equiv.swap_apply_right, if_pos rfl, if_pos rfl]; simp
      · rw [if_neg ic, if_neg fun e => ic ?_]
        · simp
        · have := congrArg (Equiv.swap b c) e; rw [Equiv.swap_apply_left, Equiv.swap_apply_self] at this; exact this.symm
    have tr : (P (Equiv.swap b c) * outerOf Z * (P (Equiv.swap b c))ᴴ).trace = (2 * ph true true) * star (2 * ph true true) := by
      rw [trace]; simp only [diag_apply, norm]; simp
    rw [norm, if_pos rfl, tr, smul_eq_mul, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ (fun e => two (Complex.normSq_eq_zero.1 e))] at d'
    simp at d'

end APFBuilder.OnceARecordIsKept
