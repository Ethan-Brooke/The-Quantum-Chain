/-
name: APFVoid_the_one_pair_written_from_the_setting_is_copied_and_read_back_by_the_same_two_tests_whatever_it_is_inside_the_original_whole_bill
title: The one pair written from the setting is copied and read back by the same two tests, whatever it is, inside the original whole bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316 with only the setting supplied, Closet 0d064b7f0, void/setting-only-316, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 From any paid state of the original receiver.
 1. copy: a second fixed wire copies both labels and leaves the first marks as they were.
 2. trial and the statements before it: the whole word is allowed, with the same two closing tests for every setting and every outcome. The bill is
    three epsilon. Each label and its copy read the pair of the table, and after the meeting the two labels are opposite.
 3. fixedEnd: one word run from one state has one end.
note: Void: one state and one setting give one pair every time, so this is no draw and gives no frequency. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheMarksOfTheTwoLabelsTheirCopiesTheTwoClosingTestsAndTheWordThatWritesAndReadsBackThePair
import Theorems.Thm_APFVoid_given_only_which_member_takes_which_test_a_fixed_wire_reads_the_signs_already_there_and_writes_one_pair_of_labels_that_the_older_trial_allows
import Definitions.Def_APFVoid_TheAgreementBitTheLabelOfTheLiveSumOrDifferenceTheWireThatWritesThePairAndTheTableOfPairs

set_option autoImplicit false

namespace Astra.SettingOnly316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room keys)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local Lead runAt wireAt see applyWire attach)

open Seeker.Price086 (bill86)

open Astra.RawCrossed316

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

private theorem tapRail (s : Room) (m b : Bool) : see s (rail m b) = value (s.2.2 (pin m b)) := by
  cases m <;> cases b <;> rfl

theorem copy (s : Room) (m b : Bool) :
    value ((runAt readBoth s).2.2 (pin m b)) = value (s.2.2 (pin m b)) ∧
    value ((runAt readBoth s).2.2 (mirror m b)) = value (s.2.2 (pin m b)) := by
  cases m <;> cases b <;> exact ⟨rfl,rfl⟩

private theorem exclusive (u v label : Bool) (a : u=true ↔ false=label) (b : v=true ↔ true=label) :
    (!decide (u = v)) = true := by cases u <;> cases v <;> cases label <;> simp_all

theorem flags (z : Room) (r m : Bool) : value ((finish z r).2.2 (flag m)) = true := by
  have go : value ((finish z r).2.2 (flag m)) = see (record z r) (validE m) := by cases m <;> rfl
  rw [go,validE,Seeker.Meet317.invert,Seeker.Meet317.eqSignBit,tapRail,tapRail]
  exact exclusive _ _ _ (pointer z r m false) (pointer z r m true)

private theorem ask {v : Local} {z : Room} (p : Seeker.Persistence307.paid C hr x v z)
    (own : drawn z) (n : Fin 18) (h : value (z.2.2 n) = true) :
    Seeker.Persistence307.paid C hr x (v.append (query n)) z :=
  attach p _ z.2 ((Seeker.Cells151.readIff (.inr n) z z).mpr ⟨h,rfl⟩) own
    (Seeker.Cells151.cost (.inr n))

theorem recordAtCut {z : Room} {v : Local} (p : Seeker.Persistence307.paid C hr x v z) (r : Bool) :
    Seeker.Persistence307.paid C hr x (fromCut v r) (finish z r) ∧
    (∀ ε, bill86 ε (fromCut v r) = 3 * ε) ∧
    ∀ m b, (value ((finish z r).2.2 (pin m b)) = true ↔ b = memberBit r m (answer (bits z) r)) ∧
      (value ((finish z r).2.2 (mirror m b)) = true ↔ b = memberBit r m (answer (bits z) r)) := by
  have tagged := applyWire p (writePair r) (fun _ => rfl)
  have copied := applyWire tagged readBoth (fun _ => rfl)
  have left := ask copied (fun _ => rfl) 16 (flags z r false)
  have last := ask left (fun _ => rfl) 17 (flags z r true)
  refine ⟨last,last.2.2.2.2.1,?_⟩
  intro m b
  obtain ⟨keep,dup⟩ := copy (record z r) m b
  exact ⟨keep ▸ pointer z r m b, dup ▸ pointer z r m b⟩

theorem trial (p : paid C hr x w s) (r : Bool) :
    let z := prepared s false true
    let u := fromCut (startWord w false true) r
    let ab := answer (bits z) r
    Seeker.Persistence307.paid C hr x u (finish z r) ∧ (∀ ε, bill86 ε u = 3 * ε) ∧
    ab.1 ≠ ab.2 ∧ ∀ m b,
       (value ((finish z r).2.2 (pin m b)) = true ↔ b = memberBit r m ab) ∧
       (value ((finish z r).2.2 (mirror m b)) = true ↔ b = memberBit r m ab) := by
  intro z u ab
  obtain ⟨pEnd,bill,read⟩ := recordAtCut (beforeOffer p false true r).1 r
  refine ⟨pEnd,bill,?_,read⟩
  change (answer (bits (prepared s false true)) r).1 ≠ (answer (bits (prepared s false true)) r).2
  rw [readFamily s p.2.2.1.2.2, (families _ _ r).1]
  simp

theorem fixedEnd (u : Local) (x t t' : Room) (e : Executes step u x t) (e' : Executes step u x t') :
    t = t' := Seeker.Prediction312.uniqueEnd u e e'

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side r : Bool) :
    let x := APFOne.FirstPairRecord.start APFOne.TicksBeforePair.site side Seeker.Pair083.named83
    let w := Seeker.Domain089.serveThenSettle89
    let z := prepared original false true
    Seeker.Persistence307.paid C hr x (fromCut (startWord w false true) r) (finish z r) ∧
      ∀ ε, bill86 ε (fromCut (startWord w false true) r) = 3 * ε := by
  intro x w z
  have t := trial (RawCrossed316.namedStart C hc hr side).1 r
  exact ⟨t.1,t.2.1⟩

end Astra.SettingOnly316
