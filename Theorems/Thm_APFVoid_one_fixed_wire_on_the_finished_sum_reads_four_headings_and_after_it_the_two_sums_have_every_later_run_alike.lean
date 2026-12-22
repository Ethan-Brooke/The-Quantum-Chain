/-
name: APFVoid_one_fixed_wire_on_the_finished_sum_reads_four_headings_and_after_it_the_two_sums_have_every_later_run_alike
title: One fixed wire on the finished sum reads four headings, and after it the two sums have every later run alike
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what the original keeper requires of the two reference sums, Closet 3c1fa86c9, void/reference-duty-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. meaning, closedCell: the wire marks which of four headings the source product has: plus or minus four, along either part.
 2. closedPaid, sameFuture: it is run and paid, and after it every later word is allowed for one sum exactly when it is for the other, whenever the
    headings agree.
 3. readOut, headings, coverage: each heading is read by one fixed question; it is a function of the starting signs; and all four are reached.
note: Void: the wire is chosen. It keeps the heading and clears the rest. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheWireThatReadsTheHeadingOfTheSourceProductAndTheQuestionThatAsksForIt
import Theorems.Thm_APFVoid_the_registered_keeper_run_on_the_finished_sum_changes_no_later_run_and_the_same_question_still_tells_the_two_sums_apart
import Theorems.Thm_APFVoid_whatever_reads_the_two_sums_alike_for_every_source_reads_only_the_source_product_and_the_mixed_sum_holds_just_that
import Definitions.Def_APFVoid_TheRegisteredKeeperTheWordThatMakesEachSumAndTheQuestionAskedAfterIt
import Definitions.Def_APFVoid_TheTwoSumsAsArraysAndOneSourceForEachProduct

set_option autoImplicit false

namespace Astra.SumDetector316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Sheet222 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local Lead tap slot see runAt wireAt port asInt)

open Seeker.Test231 (allOf)

open APFSib.JointSheets APFSib.TwoSums

open Astra.SumKeeper316

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

-- The two sum rails at each position store +2 or -2; two zero codes are possible.

theorem single (s : Room) (n : Bool) (i j : Fin 2) :
    see s (signGate n i j) = true ↔ extremum n (port s false i j) := by
  change _ ↔ extremum n (asInt (see s (tap 0 i j)) (see s (tap 1 i j)))
  cases n <;> simp only [signGate,if_true, Bool.false_eq_true, if_false,Seeker.Meet317.both,Seeker.Meet317.invert] <;>
    cases see s (tap 0 i j) <;> cases see s (tap 1 i j) <;> unfold extremum <;> decide

theorem meaning (s : Room) (imag neg : Bool) :
    see s (gate imag neg) = true ↔ component (productReading (port s false)) imag = threshold neg := by
  have bound (i j : Fin 2) : -2 ≤ port s false i j ∧ port s false i j ≤ 2 := by
    change -2 ≤ asInt (see s (tap 0 i j)) (see s (tap 1 i j)) ∧
      asInt (see s (tap 0 i j)) (see s (tap 1 i j)) ≤ 2
    cases see s (tap 0 i j) <;> cases see s (tap 1 i j) <;> decide
  have a := bound 0 0
  have b := bound 0 1
  have c := bound 1 0
  have d := bound 1 1
  cases imag <;> cases neg <;>
    simp [gate,Seeker.Meet317.both,single,component,threshold,extremum,productReading] <;> omega

theorem headEq (p : paid C hr x w s) (o : Bool) :
    productReading (port (sumRoom o s) false) = head s := by
  rw [the_two_sums o s p.2.2.1.2.2]
  cases o
  · rfl
  · exact (product_and_mirror _).1

theorem closedCell (p : paid C hr x w s) (o : Bool) (j : Fin 18) :
    value ((closed o s).2.2 j) = true ↔
      component (head s) (decide (j.val % 4 ≥ 2)) = threshold (decide (j.val % 2 = 1)) := by
  change see (sumRoom o s) (gate _ _) = true ↔ _
  rw [meaning,headEq p o]

theorem closedPaid (p : paid C hr x w s) (o : Bool) :
    Seeker.Persistence307.paid C hr x (resultWord w o) (closed o s) :=
  Seeker.Meet317.applyWire (make p o) commonWire (fun _ => rfl)

theorem sameFuture (p : paid C hr x w s) {t : Room} {v : Local} (q : paid C hr x v t)
    (g : s.1 = t.1) (same : head s = head t) (o b : Bool) {k : Ctx} (u : Word Fr gTwo k) :
    InClass C gTwo x ⟨k,(resultWord w o).append u⟩ ↔
      InClass C gTwo x ⟨k,(resultWord v b).append u⟩ := by
  have agree : ReturnTest.agrees (closed o s) (closed b t) := by
    refine ⟨g,fun _ => rfl,?_⟩
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [closedCell p o j,closedCell q b j,same]
  rw [(closedPaid p o).2.2.2.2.2 u,(closedPaid q b).2.2.2.2.2 u]
  exact and_congr (Seeker.Return297.moves u agree).2 Iff.rfl

theorem readOut (p : paid C hr x w s) (o i n : Bool) :
    (InClass C gTwo x ⟨gTwo,(resultWord w o).append (probe i n)⟩ ↔ component (head s) i = threshold n) ∧
    (component (head s) i = threshold n → Seeker.Persistence307.paid C hr x
      ((resultWord w o).append (probe i n)) (closed o s)) := by
  have a := closedPaid p o
  have h : value ((closed o s).2.2 (addr i n)) = true ↔ component (head s) i = threshold n := by
    cases i <;> cases n <;> exact closedCell p o _
  have run (v : Room) : Executes step (probe i n) (closed o s) v ↔
      value ((closed o s).2.2 (addr i n)) = true ∧ v = closed o s :=
    Seeker.Cells151.readIff (.inr (addr i n)) (closed o s) v
  have yes (ok : component (head s) i = threshold n) :=
    Seeker.Meet317.attach a (probe i n) (closed o s).2 ((run _).mpr ⟨h.mpr ok,rfl⟩)
      (fun _ => rfl) (Seeker.Cells151.cost (.inr (addr i n)))
  refine ⟨⟨?_,fun ok => (yes ok).2.1⟩,yes⟩
  intro ad
  obtain ⟨⟨v,e⟩,_⟩ := (a.2.2.2.2.2 _).mp ad
  exact h.mp ((run _).mp e).1

theorem headings (s : Room) : head s = fromSigns (signAt s 0) (signAt s 1) := by
  unfold head fromSigns
  rw [Seeker.Meet317.raw]

theorem coverage :
    (∀ p q, ∃ i n, fromSigns p q = axis i n) ∧
    (∀ i n, ∃ p q, fromSigns p q = axis i n) := by decide

end Astra.SumDetector316
