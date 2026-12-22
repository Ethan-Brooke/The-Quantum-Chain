/-
name: APFVoid_each_of_the_sixteen_sign_patterns_is_reached_and_gives_its_one_pair_in_both_settings_and_a_third_test_tells_the_two_kinds_of_pair_apart
title: Each of the sixteen sign patterns is reached and gives its one pair in both settings, and a third test tells the two kinds of pair apart
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316 with only the setting supplied, Closet 0d064b7f0, void/setting-only-316, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. variants: from any paid state, each of the sixteen patterns of starting signs is reached by a paid word, and in both settings the pair written is
    the opposite pair that the coordinate member's agreement bit names, at three epsilon.
 2. distinguish: a third fixed test is allowed exactly when the coordinate label is one.
note: Void: the sixteen patterns are preparations. Counting each once is not a frequency from one preparation. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFVoid_the_one_pair_written_from_the_setting_is_copied_and_read_back_by_the_same_two_tests_whatever_it_is_inside_the_original_whole_bill
import Definitions.Def_APFVoid_TheMarksOfTheTwoLabelsTheirCopiesTheTwoClosingTestsAndTheWordThatWritesAndReadsBackThePair

set_option autoImplicit false

namespace Astra.SettingOnly316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local)

open Seeker.Price086 (bill86)

open Astra.RawCrossed316

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

/-- Each of the sixteen physical variants is accessible from the same service
    launch. The same decoder and the same two terminal queries apply to them. -/
theorem variants (p : paid C hr x w s) (a b : Signs) :
    ∃ (v : Local) (t : Room), paid C hr x v t ∧ t.1 = s.1 ∧
    signAt t 0 = a ∧ signAt t 1 = b ∧ ∀ r,
    let z := prepared t false true
    let u := fromCut (startWord v false true) r
    let c := if r then sameBit a.1 a.2 else sameBit b.1 b.2
    Seeker.Persistence307.paid C hr x u (finish z r) ∧ (∀ ε, bill86 ε u = 3 * ε) ∧
    ∀ m label, (value ((finish z r).2.2 (pin m label)) = true ↔ label = memberBit r m (!c,c)) ∧
      (value ((finish z r).2.2 (mirror m label)) = true ↔ label = memberBit r m (!c,c)) := by
  obtain ⟨v,t,h,grid,l,q,_⟩ := Seeker.Keep233.sixteen p a b
  refine ⟨v,t,h,grid,l,q,?_⟩
  intro r z u c
  obtain ⟨endPaid,bill,_,output⟩ := trial h r
  refine ⟨endPaid,bill,?_⟩
  rw [readFamily t h.2.2.1.2.2,l,q,(families a b r).1] at output
  exact output

/-- A third, optional, fixed positive query reads label 1 on the coordinate
    bank. Reachability depends only on the record already present there. -/
theorem distinguish (p : paid C hr x w s) (r : Bool) :
    let z := prepared s false true
    let u := fromCut (startWord w false true) r
    let n := pin (!r) true
    InClass C gTwo x ⟨gTwo,u.append (query n)⟩ ↔ (answer (bits z) r).2 = true := by
  intro z u n
  obtain ⟨endPaid,_,_,output⟩ := trial p r
  have read : value ((finish z r).2.2 n) = true ↔ (answer (bits z) r).2 = true := by
    rw [(output (!r) true).1]
    cases r <;> exact eq_comm
  constructor
  · rintro ⟨⟨t,e⟩,_⟩
    obtain ⟨t0,pre,post⟩ := (executes_append step _ _ _ _).mp e
    have heq := fixedEnd u x t0 (finish z r) pre endPaid.1
    subst t0
    exact read.mp ((Seeker.Cells151.readIff (.inr n) _ _).mp post).1
  · intro one
    exact (Seeker.Meet317.attach endPaid _ (finish z r).2
      ((Seeker.Cells151.readIff (.inr n) _ _).mpr ⟨read.mpr one,rfl⟩)
      (fun _ => rfl) (Seeker.Cells151.cost (.inr n))).2.1

end Astra.SettingOnly316
