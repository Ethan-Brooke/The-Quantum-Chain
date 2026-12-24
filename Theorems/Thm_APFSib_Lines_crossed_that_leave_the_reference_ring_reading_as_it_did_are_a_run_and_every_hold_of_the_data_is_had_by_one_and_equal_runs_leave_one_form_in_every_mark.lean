/-
name: APFSib_Lines_crossed_that_leave_the_reference_ring_reading_as_it_did_are_a_run_and_every_hold_of_the_data_is_had_by_one_and_equal_runs_leave_one_form_in_every_mark
title: Lines crossed that leave the reference ring reading as it did are a run and every hold of the data is had by one and equal runs leave one form in every mark
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The form has data rings and a reference ring, ring 0, and two movers. A run is lines crossed after which the reference reads what it read before, from whatever settled form (Auditor 327, 328). Two runs that do one thing to the data leave one form, the same in every mark.
 Proved here: crossed_append, data_reads_anything, a_word_is_one_hold, phases_tell, holds_on_the_data_are_crossed, outOf_crossed, outOf_restAt, ph_on, phases_data, does_if_the_reference_stays, DataRun.ok, settled_by_the_readings, one_matrix, one_matrixZ, holds_of_append, own_line_does, data_lines_keep, two_runs_that_do_one_thing_leave_one_form, one_form_exactly_when_all_reads_alike.
note: Research, carried under record 196. It stands under no end by itself. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ARunOnTheDataAsLinesCrossedThatBringTheReferenceBackToItsReading
import Theorems.Thm_APFSib_On_the_form_drawn_in_marks_the_runs_of_crossings_do_to_the_outputs_just_what_record_193_says_holds_do_and_two_movers_reach_every_exchange_of_rings
import Theorems.Thm_APFSib_K1_to_K5_and_the_closing_theorem_hold_on_the_occupant_whose_rings_and_movers_are_both_drawn_in_marks_and_whose_every_hold_is_a_run_of_crossings
import Theorems.Thm_APFSib_A_hop_that_can_be_hopped_back_is_a_hold_and_some_hold_carries_across_from_a_set_of_rings_to_the_rest_exactly_when_some_question_tells_how_the_two_stand
import Theorems.Thm_APFSib_On_any_context_whatever_it_is_made_of_the_ends_hold_with_its_own_holds_exactly_when_it_is_one_piece_and_every_reading_can_be_reached
import Theorems.Thm_APFSib_In_any_context_that_is_one_piece_and_reached_its_two_members_compose_as_the_tree_has_it_with_the_holds_of_the_context_alone
import Definitions.Def_APFSib_WhatADrawnFormReadsAndTheRingMovesARunOfCrossingsMakesOnItWithTheTwoMovers
import Definitions.Def_APFSib_TheOccupantWhoseEveryHoldIsARunOfCrossingsOfOneFormDrawnInMarksStartedSettled
import Definitions.Def_APFSib_AHopFromOnePlaceToAnotherAndWhatItIsForAQuestionToTellHowASetOfRingsStands
import Definitions.Def_APFSib_AContextWithStatesRingsThatAreReadAndStepsAndItsHoldsAndWhenItIsOnePieceAndReached
import Definitions.Def_APFSib_TwoMembersOfAnyOneContextTogetherWithItsOwnHolds

set_option autoImplicit false

namespace APFSib.DrawnOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.TheMoverDrawn

variable {n : ℕ}

theorem crossed_append (u v : List (Name (n + 1) 2)) (x : Settled' n) : crossed (u ++ v) x = crossed v (crossed u x) := Subtype.ext (run_append _ u v x.1)

/-- **The data can read anything.** -/
theorem data_reads_anything (o : Outs n) : ∃ x : Settled' n, data x = o := by
  let O : Outs (n + 1) := fun q => Fin.cases (motive := fun _ => Bool) false (fun r => o (r, q.2)) q.1
  refine ⟨⟨rest (twoMovers n) fun r => (O (r, false), O (r, true)), a_rest_is_settled _ _⟩, ?_⟩
  have e : reads (rest (twoMovers n) fun r => (O (r, false), O (r, true))) = O := by
    rw [reads_rest]; funext ⟨r, b⟩; cases b <;> simp [asOuts]
  show readAgainst (reads _) = o
  rw [e]; funext ⟨r, b⟩
  have t : ∀ a c : Bool, against false false a c = (a, c) := by decide
  cases b <;> simp [readAgainst, O, t]

theorem a_word_is_one_hold (w : List (RMove n)) : ∃ H : Hold n, ∀ o, doneTo (holdsOf w) o = H.act o := by
  let I : APFSib.EveryContext.Context n := ⟨Outs n, id, fun o => ⟨o, rfl⟩, Empty, fun e => e.elim⟩
  have all : ∀ l : List (Hold n), APFSib.EveryContext.IsHold I (doneTo l) := fun l => by
    induction l with
    | nil => exact ⟨fun P P' => by rw [show (doneTo [] : I.X → I.X) = id from rfl, List.map_id, List.map_id], fun _ _ e => e⟩
    | cons h l ih => exact APFSib.EveryContext.holds_after_holds I (APFSib.EveryContext.what_rearranges_is_a_hold I (f := h.act) h fun _ => rfl) ih
  exact APFSib.EveryContext.every_hold_rearranges_the_outputs I (all _)

theorem phases_tell (o o' : Outs n) (h : phases o = phases o') : o = o' := by
  funext ⟨r, b⟩
  have := congrFun h r
  have t : ∀ a b c d : Bool, ph a b = ph c d → a = c ∧ b = d := fun a b c d h => by
    revert h; cases a <;> cases b <;> cases c <;> cases d <;> simp [ph, Complex.ext_iff] <;> norm_num
  have := t _ _ _ _ this
  cases b; exacts [this.1, this.2]

/-- **2. Whatever holds are done to the data, lines crossed do it, and leave the reference ring as it was.** -/
theorem holds_on_the_data_are_crossed (l : List (Hold n)) :
    ∃ u : List (Name (n + 1) 2), (∀ x : Settled' n, data (crossed u x) = doneTo l (data x)) ∧ ∀ x : Settled' n, refOf (crossed u x) = refOf x := by
  induction l with
  | nil => exact ⟨[], fun x => rfl, fun _ => rfl⟩
  | cons h l ih =>
    obtain ⟨v, hv, kv⟩ := ih
    obtain ⟨u, hu⟩ := every_hold_is_a_run_of_crossings (twoMovers n) (two_movers_reach_every_exchange n) (lift h)
    refine ⟨u ++ v, fun x => ?_, fun x => ?_⟩
    · rw [crossed_append, hv]
      show doneTo l (readAgainst (reads (run (twoMovers n) u x.1))) = doneTo l (h.act (data x))
      rw [hu x.1 x.2, a_lifted_hold_acts_on_the_readings]; rfl
    · rw [crossed_append, kv]
      have g : reads (crossed u x).1 = (lift h).act (reads x.1) := hu x.1 x.2
      rw [reads_out, reads_out] at g
      have g1 : (outOf (crossed u x).1 0).1 = (outOf x.1 0).1 := by simpa [asOuts, Hold.act, mono, lift] using congrFun g (0, false)
      have g2 : (outOf (crossed u x).1 0).2 = (outOf x.1 0).2 := by simpa [asOuts, Hold.act, mono, lift] using congrFun g (0, true)
      exact Prod.ext g1 g2

theorem outOf_crossed (u : List (Name (n + 1) 2)) (x : Settled' n) : outOf (crossed u x).1 = runs (twoMovers n) u (outOf x.1) := by
  have h := reads_run (twoMovers n) u x.2
  rw [reads_out] at h; exact asOuts_inj h

theorem outOf_restAt (p : Fin (n + 1) → Out) : outOf (restAt p).1 = p := asOuts_inj (by rw [← reads_out]; exact reads_rest (twoMovers n) p)

theorem ph_on (k : ℕ) (p : Out) : ph (on^[k] p).1 (on^[k] p).2 = Complex.I ^ k * ph p.1 p.2 := by
  have one : ∀ p : Out, ph (on p).1 (on p).2 = Complex.I * ph p.1 p.2 := fun ⟨a, b⟩ => by cases a <;> cases b <;> simp [on, ph]
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', one, ih, pow_succ]; ring

/-- a data ring's number is the ring's own, turned back by the reference's -/
theorem phases_data (x : Settled' n) (r : Fin n) : phases (data x) r = star (ph (outOf x.1 0).1 (outOf x.1 0).2) * ph (outOf x.1 r.succ).1 (outOf x.1 r.succ).2 := by
  have t : ∀ a b c d : Bool, ph (against a b c d).1 (against a b c d).2 = star (ph a b) * ph c d := by
    intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> simp [against, ph]
  show ph (readAgainst (reads x.1) (r, false)) (readAgainst (reads x.1) (r, true)) = _
  rw [reads_out]; exact t _ _ _ _

/-- lines crossed that bring the reference ring to the reference's own place do to the data what a run of ring moves does -/
theorem does_if_the_reference_stays {u : List (Name (n + 1) 2)} {σ : Equiv.Perm (Fin (n + 1))} {e : Fin (n + 1) → ℕ} (h : ∀ p, runs (twoMovers n) u p = fun r => on^[e r] (p (σ r))) (s0 : σ 0 = 0) :
    ∃ w, DoesOnData u w := by
  have ne : ∀ r : Fin n, σ r.succ ≠ 0 := fun r c => Fin.succ_ne_zero r (σ.injective (c.trans s0.symm))
  let f : Fin n → Fin n := fun r => (σ r.succ).pred (ne r)
  have fs : ∀ r, (f r).succ = σ r.succ := fun r => Fin.succ_pred _ _
  have fi : Function.Injective f := fun r r' c => Fin.succ_injective _ (σ.injective (by rw [← fs, ← fs, c]))
  let σ' : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 fi)
  obtain ⟨w, hw⟩ := APFSib.K2OnTheOccupant.turns_after_an_exchange_are_a_run (fun r => e r.succ + 3 * e 0) σ'
  refine ⟨w, fun x => phases_tell _ _ (funext fun r => ?_)⟩
  rw [a_run_does_what_its_matrix_does, hw, phases_data, outOf_crossed, h]
  simp only [ph_on, s0]
  rw [← mulVec_mulVec, mulVec_diagonal, show (P σ' *ᵥ phases (data x)) r = phases (data x) (f r) by simp [P, mulVec, dotProduct]; rfl, phases_data, fs]
  have i3 : star (Complex.I ^ e 0) = Complex.I ^ (3 * e 0) := by
    rw [star_pow, pow_mul]; congr 1; simp [pow_succ]
  rw [star_mul', i3, pow_add]; ring

/-- **2. And every run does to the data as some run of ring moves does.** Nothing of the kind was supposed, and nothing was said of families, or of the knock. -/
theorem DataRun.ok (u : DataRun n) : ∃ w, DoesOnData u.lines w := by
  obtain ⟨σ, e, h⟩ := a_run_on_outputs (twoMovers n) u.lines
  have k : ∀ p : Fin (n + 1) → Out, on^[e 0] (p (σ 0)) = p 0 := fun p => by
    have := u.kept (restAt p)
    rw [refOf, refOf, outOf_crossed, outOf_restAt, h] at this; exact this
  refine does_if_the_reference_stays h ?_
  by_contra c
  -- else the reference would come to read what some data ring read, and that can be anything
  have k1 := k fun _ => (false, false)
  have k2 := k (Function.update (fun _ => (false, false)) 0 (true, true))
  rw [Function.update_of_ne c, Function.update_self, k1] at k2
  simp at k2

/-- a matrix is settled by what it does to the numbers of readings -/
theorem settled_by_the_readings (M M' : Matrix (Fin n) (Fin n) ℂ) (h : ∀ o : Outs n, M *ᵥ phases o = M' *ᵥ phases o) : M = M' := by
  have fam : ∀ L : List (Outs n), M *ᵥ famNum L = M' *ᵥ famNum L := fun L => by
    induction L with
    | nil => simp [famNum]
    | cons o L ih =>
      have c : famNum (o :: L) = phases o + famNum L := by simp [famNum]
      rw [c, mulVec_add, mulVec_add, h, ih]
  ext a r
  have := congrFun (fam (APFSib.Joined.byItself r true true)) a
  rw [APFSib.Joined.number_by_itself] at this
  have ne : (2 * ph true true) ≠ 0 := by simp [ph]
  simp only [mulVec, dotProduct_single] at this
  exact mul_right_cancel₀ ne this

theorem one_matrix {u : List (Name (n + 1) 2)} {w w' : List (RMove n)} (h : DoesOnData u w) (h' : DoesOnData u w') : ract w = ract w' :=
  settled_by_the_readings _ _ fun o => by
    obtain ⟨x, rfl⟩ := data_reads_anything o
    rw [← a_run_does_what_its_matrix_does, ← a_run_does_what_its_matrix_does, ← h x, ← h' x]

theorem one_matrixZ {w w' : List (RMove n)} (h : ract w = ract w') : ractZ w = ractZ w' := by
  rw [← ractZ_map, ← ractZ_map] at h
  ext1 a b
  exact GaussianInt.toComplex_injective (congrFun (congrFun h a) b)

theorem holds_of_append (w w' : List (RMove n)) : holdsOf (w ++ w') = holdsOf w' ++ holdsOf w := by
  induction w with
  | nil => simp [holdsOf]
  | cons k w ih => simp [holdsOf, ih]

theorem own_line_does (r : Fin n) (k : ℕ) : DoesOnData (ownLine r k) (List.replicate k (.knock r)) := by
  have one : DoesOnData (n := n) [.inl r.succ] [.knock r] := fun x => by
    show readAgainst (reads (run (twoMovers n) [.inl r.succ] x.1)) = (holdOf (.knock r)).act (readAgainst (reads x.1))
    rw [← a_lifted_hold_acts_on_the_readings]
    congr 1
    rw [reads_run _ _ x.2, reads_out x.1]
    funext ⟨q, b⟩
    show asOuts (Function.update (outOf x.1) r.succ (on (outOf x.1 r.succ))) (q, b) = _
    refine Fin.cases ?_ (fun q => ?_) q
    · have : (0 : Fin (n + 1)) ≠ r.succ := (Fin.succ_ne_zero r).symm
      cases b <;> simp [asOuts, Hold.act, mono, lift, holdOf, Function.update_of_ne this]
    · by_cases c : q = r
      · subst c; cases b <;> simp [asOuts, Hold.act, mono, lift, holdOf, on]
      · have : q.succ ≠ r.succ := fun h => c (Fin.succ_injective _ h)
        cases b <;> simp [asOuts, Hold.act, mono, lift, holdOf, c]
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro x
    rw [ownLine, List.replicate_succ', crossed_append, one, show List.replicate k (Sum.inl r.succ) = ownLine r k from rfl, ih, List.replicate_succ]
    show doneTo [holdOf (.knock r)] (doneTo _ _) = doneTo (holdsOf (List.replicate k (.knock r)) ++ [holdOf (.knock r)]) (data x)
    rw [doneTo_append]

/-- the data rings' own lines leave the reference ring as it was -/
theorem data_lines_keep (l : List (Fin n)) (x : Settled' n) : refOf (crossed (l.map fun r => Sum.inl r.succ) x) = refOf x := by
  induction l generalizing x with
  | nil => rfl
  | cons r l ih =>
    rw [List.map_cons, show (Sum.inl r.succ :: l.map fun r => Sum.inl r.succ : List (Name (n + 1) 2)) = [Sum.inl r.succ] ++ l.map fun r => Sum.inl r.succ from rfl, crossed_append, ih, refOf, outOf_crossed]
    exact Function.update_of_ne (Fin.succ_ne_zero r).symm (on (outOf x.1 r.succ)) (outOf x.1)

/-- **No mark of the settled form says which run was taken.** Two runs that do one thing to the data leave one form, mark for mark, the reference's marks and the movers' among them -/
theorem two_runs_that_do_one_thing_leave_one_form (u v : DataRun n) (h : ∀ x : Settled' n, data (crossed u.lines x) = data (crossed v.lines x)) (x : Settled' n) :
    crossed u.lines x = crossed v.lines x := by
  have o : outOf (crossed u.lines x).1 = outOf (crossed v.lines x).1 := funext fun r => by
    have k : refOf (crossed u.lines x) = refOf (crossed v.lines x) := by rw [u.kept, v.kept]
    refine Fin.cases k (fun r => ?_) r
    have g := congrFun (congrArg phases (h x)) r
    rw [phases_data, phases_data, show outOf (crossed u.lines x).1 0 = outOf (crossed v.lines x).1 0 from k] at g
    have ne : star (ph (outOf (crossed v.lines x).1 0).1 (outOf (crossed v.lines x).1 0).2) ≠ 0 := by
      have t : ∀ a b : Bool, star (ph a b) ≠ 0 := by intro a b; cases a <;> cases b <;> simp [ph]
      exact t _ _
    have t : ∀ a b c d : Bool, ph a b = ph c d → a = c ∧ b = d := fun a b c d h => by
      revert h; cases a <;> cases b <;> cases c <;> cases d <;> simp [ph, Complex.ext_iff] <;> norm_num
    exact Prod.ext_iff.2 (t _ _ _ _ (mul_left_cancel₀ ne g))
  exact Subtype.ext (no_mark_tells_which_run_was_taken (twoMovers n) u.lines v.lines x.2 x.2 (by have := o; exact this))

/-- **Two settled forms are one, mark for mark, exactly when every output reads alike,** the reference's and the data's -/
theorem one_form_exactly_when_all_reads_alike (x y : Settled' n) : x = y ↔ refOf x = refOf y ∧ data x = data y := by
  refine ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun ⟨h, k⟩ => ?_⟩
  have o : outOf x.1 = outOf y.1 := funext fun r => by
    refine Fin.cases h (fun r => ?_) r
    have g := congrFun (congrArg phases k) r
    rw [phases_data, phases_data, show outOf x.1 0 = outOf y.1 0 from h] at g
    have t1 : ∀ a b : Bool, star (ph a b) ≠ 0 := by intro a b; cases a <;> cases b <;> simp [ph]
    have t : ∀ a b c d : Bool, ph a b = ph c d → a = c ∧ b = d := fun a b c d h => by
      revert h; cases a <;> cases b <;> cases c <;> cases d <;> simp [ph, Complex.ext_iff] <;> norm_num
    exact Prod.ext_iff.2 (t _ _ _ _ (mul_left_cancel₀ (t1 _ _) g))
  exact Subtype.ext (((settled_is_told_by_the_outputs (twoMovers n) x.1).1 x.2).trans ((congrArg (rest (twoMovers n)) o).trans ((settled_is_told_by_the_outputs (twoMovers n) y.1).1 y.2).symm))

end APFSib.DrawnOccupant
