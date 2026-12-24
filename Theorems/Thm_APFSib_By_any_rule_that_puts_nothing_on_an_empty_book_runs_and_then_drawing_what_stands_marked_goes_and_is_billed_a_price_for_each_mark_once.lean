/-
name: APFSib_By_any_rule_that_puts_nothing_on_an_empty_book_runs_and_then_drawing_what_stands_marked_goes_and_is_billed_a_price_for_each_mark_once
title: By any rule that puts nothing on an empty book runs and then drawing what stands marked goes and is billed a price for each mark once
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 A trial is a list of acts, each one whole run or one output drawn. The rule of the book is asked once for each whole run. That a run by itself puts nothing on an empty book and is billed nothing is part of the example, and is not shown (Auditor 328, 328A).
 Proved here: goes_app, drawn_app, runs_go, draws_go, drawn_draws, drawn_runs, drawn_in_a_trial, bill_of_a_trial, a_trial_goes, no_bill_is_more, what_follows, the_whole_drawing, crossed_onto, goes_from_everywhere_exactly_when_nothing_is_drawn, one_thing_exactly_when_one_future, the_unit_matters.
note: The scope, in the words the author approved (record 283, Auditor 328): "We work in one example. At each occupied width we start Spencer-Brown's eight-mark modulators settled, with a reference ring beside the data rings and two wired movers. We cross selected lines in four stages per line, settling after each stage. A whole action acts on the full form. To act on the data we use completed lists that bring the reference back to its initial reading from every settled start. We read gates 3 and 7 against the reference. Every data action we use is available in this way. For a fixed start the resulting data determine every settled mark, including those of the reference and the movers. We apply the book rule once to a completed action. In this example we assign that action no record. From an empty book it is available and leaves the book empty. A positive draw leaves the rings alone and uses its listed record. We count each distinct output drawn anywhere in the whole history once, at ε. We keep the original B06 occupant, the entire task, the original joint protocol and its admission, the capacity bound, and the stated family score. A continuation must execute from the reached state and fit together with what was already spent. This says how the example is built. We make no claim about who chooses the lines, what an outside controller records or costs, or what may be seen during a crossing. Record 193 remains for the broader claim about holds of a context." That a completed action is assigned no record is a choice of the example, and is not derived from B06 (Auditor 328A). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TrialsMadeOfWholeRunsAndDrawingsAndARuleOfTheBookAskedOnceForEach
import Theorems.Thm_APFSib_Bills_scores_and_matrices_read_off_settled_forms_after_lines_are_crossed_are_the_ones_the_tree_has
import Theorems.Thm_APFSib_A_hold_of_the_data_brings_the_reference_back_turned_by_one_number_of_knocks_and_asking_that_the_number_be_nought_loses_nothing_and_is_needed
import Definitions.Def_APFSib_FamiliesRunsMergedBillsScoresAndTheMatrixOfARunInLinesCrossed
import Definitions.Def_APFSib_EveryLineCrossedOnceAndTheExchangeMadeByTheTwoMovers

set_option autoImplicit false

namespace APFSib.Lines

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings

open APFSib.HeldRingWorld hiding D lift

open APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.DrawnOccupant

variable {n : ℕ} {eps : ℝ}

theorem goes_app (ρ : Rule n) (w w' : List (Act n)) (s t : Stand n) : Goes ρ (w ++ w') s t ↔ ∃ r, Goes ρ w s r ∧ Goes ρ w' r t := by
  induction w generalizing s with
  | nil => exact ⟨fun h => ⟨s, rfl, h⟩, fun ⟨r, h, k⟩ => by rw [show r = s from h] at k; exact k⟩
  | cons a w ih =>
    constructor
    · rintro ⟨q, h, k⟩; obtain ⟨r, h', k'⟩ := (ih q).1 k; exact ⟨r, ⟨q, h, h'⟩, k'⟩
    · rintro ⟨r, ⟨q, h, h'⟩, k⟩; exact ⟨q, h, (ih q).2 ⟨r, h', k⟩⟩

theorem drawn_app (w w' : List (Act n)) : drawnIn (w ++ w') = drawnIn w ∪ drawnIn w' := by
  induction w with
  | nil => simp [drawnIn]
  | cons a w ih => cases a <;> simp [drawnIn, ih, Finset.insert_union]

/-- whole runs, with nothing on the book, always go, and leave nothing there -/
theorem runs_go (ρ : Rule n) (us : List (DataRun n)) (x : Settled' n) : Goes ρ (us.map .cross) (x, ∅) (through' us x, ∅) := by
  induction us generalizing x with
  | nil => rfl
  | cons u us ih => exact ⟨(crossed u.lines x, ∅), ⟨ρ.free _ _, by rw [ρ.none]⟩, ih _⟩

theorem draws_go (ρ : Rule n) (os : List (Rd n)) (y : Settled' n) (K : Finset (Rd n)) (h : ∀ o ∈ os, data y o = true) : ∃ K', Goes ρ (os.map .draw) (y, K) (y, K') := by
  induction os generalizing K with
  | nil => exact ⟨K, rfl⟩
  | cons o os ih =>
    obtain ⟨K', g⟩ := ih (ρ.drew K o (data y)) fun o' ho => h o' (by simp [ho])
    exact ⟨K', _, ⟨h o (by simp), rfl⟩, g⟩

theorem drawn_draws (os : List (Rd n)) : drawnIn (os.map Act.draw) = os.toFinset := by
  induction os with
  | nil => rfl
  | cons o os ih => simp [drawnIn, ih]

theorem drawn_runs (us : List (DataRun n)) : drawnIn (us.map Act.cross) = ∅ := by
  induction us with
  | nil => rfl
  | cons u us ih => exact ih

/-- **2.** What a trial draws is what stands marked, -/
theorem drawn_in_a_trial (us : List (DataRun n)) (x : Settled' n) : drawnIn (trial us x) = marks (through' us x) := by
  rw [trial, drawn_app, drawn_runs, drawn_draws, Finset.empty_union, Finset.toList_toFinset]

/-- **2.** its bill is `ε` for each, -/
theorem bill_of_a_trial (us : List (DataRun n)) (x : Settled' n) : billOf eps (trial us x) = bill eps (through' us x) := by rw [billOf, drawn_in_a_trial]; rfl

/-- **2.** it goes, by any rule, -/
theorem a_trial_goes (ρ : Rule n) (us : List (DataRun n)) (x : Settled' n) : ∃ K, Goes ρ (trial us x) (x, ∅) (through' us x, K) := by
  obtain ⟨K, g⟩ := draws_go ρ (marks (through' us x)).toList (through' us x) ∅ fun o ho => by simpa [marks] using ho
  exact ⟨K, (goes_app ρ _ _ _ _).2 ⟨_, runs_go ρ us x, g⟩⟩

/-- **2.** and no trial at all is billed more than for the whole drawing, what was spent before counted with what follows -/
theorem no_bill_is_more (he : 0 ≤ eps) (w : List (Act n)) : billOf eps w ≤ eps * (2 * n) := by
  have : (drawnIn w).card ≤ 2 * n := (Finset.card_le_univ _).trans (by simp [mul_comm])
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) he

/-- **2.** What can follow a trial. Acts that go from where it ends go after it, and the bill is `ε` for each output drawn in either, those drawn in both counted once -/
theorem what_follows (ρ : Rule n) (us : List (DataRun n)) (x : Settled' n) {K : Finset (Rd n)} (g : Goes ρ (trial us x) (x, ∅) (through' us x, K)) {w : List (Act n)} {t : Stand n}
    (h : Goes ρ w (through' us x, K) t) : Goes ρ (trial us x ++ w) (x, ∅) t ∧ billOf eps (trial us x ++ w) = eps * (marks (through' us x) ∪ drawnIn w).card :=
  ⟨(goes_app ρ _ _ _ _).2 ⟨_, g, h⟩, by rw [billOf, drawn_app, drawn_in_a_trial]⟩

/-- **2. The whole drawing.** Some form has every output of the data marked. Drawing them all goes, by any rule, for the full bill, and nothing after it adds to the bill -/
theorem the_whole_drawing (ρ : Rule n) : ∃ x : Settled' n, (∀ o, data x o = true) ∧ (∃ K, Goes ρ (trial [] x) (x, ∅) (x, K)) ∧ drawnIn (trial [] x) = Finset.univ ∧ billOf eps (trial [] x) = eps * (2 * n) ∧
    ∀ w, billOf eps (trial [] x ++ w) = eps * (2 * n) := by
  obtain ⟨x, hx⟩ := data_reads_anything (n := n) fun _ => true
  have d : drawnIn (trial [] x) = Finset.univ := by rw [drawn_in_a_trial]; ext o; simp [marks, through', hx]
  have c : ((Finset.univ : Finset (Rd n)).card : ℝ) = 2 * n := by simp [mul_comm]
  exact ⟨x, fun o => congrFun hx o, a_trial_goes ρ [] x, d, by rw [billOf, d, c], fun w => by rw [billOf, drawn_app, d, Finset.union_eq_left.2 (Finset.subset_univ _), c]⟩

theorem crossed_onto (u : DataRun n) (y : Settled' n) : ∃ x, crossed u.lines x = y := by obtain ⟨v, b, _⟩ := every_run_goes_back u; exact ⟨_, (b y).2⟩

/-- **3. A trial goes from every form, with nothing on the book, exactly when it draws nothing** -/
theorem goes_from_everywhere_exactly_when_nothing_is_drawn (ρ : Rule n) (w : List (Act n)) : (∀ x : Settled' n, ∃ t, Goes ρ w (x, ∅) t) ↔ drawnIn w = ∅ := by
  induction w with
  | nil => exact ⟨fun _ => rfl, fun _ x => ⟨_, rfl⟩⟩
  | cons a w ih =>
    cases a with
    | cross u =>
      rw [show drawnIn (Act.cross u :: w) = drawnIn w from rfl, ← ih]
      constructor
      · intro h y
        obtain ⟨x, rfl⟩ := crossed_onto u y
        obtain ⟨t, r, ⟨_, hr⟩, g⟩ := h x
        rw [hr, ρ.none] at g; exact ⟨t, g⟩
      · intro h x
        obtain ⟨t, g⟩ := h (crossed u.lines x)
        exact ⟨t, _, ⟨ρ.free _ _, rfl⟩, by rw [ρ.none]; exact g⟩
    | draw o =>
      constructor
      · intro h
        obtain ⟨x, hx⟩ := data_reads_anything (n := n) fun _ => false
        obtain ⟨t, r, ⟨m, _⟩, _⟩ := h x
        rw [hx] at m; simp at m
      · intro h; simp [drawnIn] at h

/-- **4. Two runs do one thing exactly when the same acts can follow them,** by any one rule. They leave one form, mark for mark, so nothing that follows can differ -/
theorem one_thing_exactly_when_one_future (ρ : Rule n) (u v : DataRun n) :
    (∀ x : Settled' n, data (crossed u.lines x) = data (crossed v.lines x)) ↔ ∀ (w : List (Act n)) (x : Settled' n), (∃ t, Goes ρ (.cross u :: w) (x, ∅) t) ↔ ∃ t, Goes ρ (.cross v :: w) (x, ∅) t := by
  constructor
  · intro h w x
    have e := two_runs_that_do_one_thing_leave_one_form u v h x
    have one : ∀ (u : DataRun n) t, Goes ρ (.cross u :: w) (x, ∅) t ↔ Goes ρ w (crossed u.lines x, ∅) t := fun u t =>
      ⟨fun ⟨r, ⟨_, hr⟩, g⟩ => by rw [hr, ρ.none] at g; exact g, fun g => ⟨_, ⟨ρ.free _ _, rfl⟩, by rw [ρ.none]; exact g⟩⟩
    simp only [one, e]
  · intro h x
    have one : ∀ (u : DataRun n) (o : Rd n), (∃ t, Goes ρ [.cross u, .draw o] (x, ∅) t) ↔ data (crossed u.lines x) o = true := fun u o =>
      ⟨fun ⟨t, r, ⟨_, hr⟩, q, ⟨m, _⟩, _⟩ => by rw [hr] at m; exact m, fun m => ⟨_, _, ⟨ρ.free _ _, rfl⟩, _, ⟨m, rfl⟩, rfl⟩⟩
    funext o
    have := (one u o).symm.trans ((h [.draw o] x).trans (one v o))
    cases h1 : data (crossed u.lines x) o <;> cases h2 : data (crossed v.lines x) o <;> simp_all

/-- **5. The unit matters.** With an output of ring `r` on the book, that ring's line crossed four times may be done as one run, from every reading. Crossed once it may not, from some reading, so
the same four crossings as four runs are refused at the first -/
theorem the_unit_matters (r : Fin n) (b : Bool) : (∀ o : Outs n, (theTreesRule n).may {(r, b)} (own r 4) o) ∧ ∃ o : Outs n, ¬ (theTreesRule n).may {(r, b)} (own r 1) o := by
  have one : ∀ o : Outs n, doneTo (APFSib.K2OnTheOccupant.holdsOf [.knock r]) o = (APFSib.K2OnTheOccupant.holdOf (.knock r)).act o := fun o => rfl
  have at_ : ∀ (o : Outs n) (b : Bool), (APFSib.K2OnTheOccupant.holdOf (.knock r)).act o (r, b) = xor (o (r, !b)) (!b) := fun o b => by cases b <;> simp [Hold.act, mono, APFSib.K2OnTheOccupant.holdOf]
  have four : ∀ o : Outs n, doneTo (APFSib.K2OnTheOccupant.holdsOf (List.replicate 4 (.knock r))) o =
      (APFSib.K2OnTheOccupant.holdOf (.knock r)).act ((APFSib.K2OnTheOccupant.holdOf (.knock r)).act ((APFSib.K2OnTheOccupant.holdOf (.knock r)).act ((APFSib.K2OnTheOccupant.holdOf (.knock r)).act o))) := fun o => rfl
  refine ⟨fun o i hi => ?_, fun i => b && i.2, fun h => ?_⟩
  · rw [Finset.mem_singleton.1 hi, show (own r 4).lines = ownLine r 4 from rfl, own_line_does r 4, data_restOf, four]
    simp only [at_]; cases b <;> simp
  · have := h (r, b) (by simp)
    rw [show (own r 1).lines = ownLine r 1 from rfl, own_line_does r 1, data_restOf, show List.replicate 1 (APFOccupant.RingWordsSpread.RMove.knock r) = [.knock r] from rfl, one, at_] at this
    cases b <;> simp at this

end APFSib.Lines
