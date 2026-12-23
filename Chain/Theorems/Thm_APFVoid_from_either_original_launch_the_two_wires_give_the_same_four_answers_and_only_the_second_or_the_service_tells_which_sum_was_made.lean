/-
name: APFVoid_from_either_original_launch_the_two_wires_give_the_same_four_answers_and_only_the_second_or_the_service_tells_which_sum_was_made
title: From either original launch the two wires give the same four answers, and only the second, or the service, tells which sum was made
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what the original keeper requires of the two reference sums, Closet 3c1fa86c9, void/reference-duty-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 namedControls: from either original launch, the four heading answers are the same after the two wires; the second wire's extra question tells which sum was
 made; and so does the question asked after any number of whole services, for three epsilon.
note: Void: P10 stays open. What is missing is a reason why the joint's use downstream must leave the extra bit out. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFVoid_a_second_fixed_wire_gives_the_same_four_answers_at_the_same_bill_and_keeps_which_sum_was_made_so_it_leaves_exactly_eight_cases
import Theorems.Thm_APFVoid_after_the_keeper_and_any_number_of_whole_registered_services_the_same_question_still_tells_the_two_sums_apart
import Definitions.Def_APFVoid_TheWireThatReadsTheHeadingAndKeepsWhichSumWasMade
import Definitions.Def_APFVoid_TheKeeperThenAnyNumberOfWholeServicesThenTheQuestion

set_option autoImplicit false

namespace Astra.ReferenceDuty316

open APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Sheet222 Seeker.Keep233

open Seeker.Meet317 (read seen)

open Seeker.Domain089 (serveThenSettle89 afterService89)

open Seeker.Pair083 (named83)

open Seeker.Source241 (initial)

open Astra.Launch316 Astra.SumKeeper316 Astra.SumDetector316

theorem namedControls (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side o : Bool) :
    let x := initial (realInput side)
    let s := afterService89 named83
    let w := serveThenSettle89
    (∀ i n, (InClass C gTwo x ⟨gTwo,(resultWord w o).append (probe i n)⟩ ↔
      InClass C gTwo x ⟨gTwo,(SumRival316.history w o).append (probe i n)⟩)) ∧
    (∀ d, InClass C gTwo x ⟨gTwo,(SumRival316.history w o).append (RawCrossed316.query (SumRival316.bin d))⟩ ↔ d=o) ∧
    (∀ n, let v := SumService316.again w o n
      (∀ d, InClass C gTwo x ⟨gTwo,v.append (read d)⟩ ↔ d=o) ∧
      Seeker.Persistence307.paid C hr x (v.append (read o)) (seen o (SumService316.final s o n)) ∧
      ∀ ε, Seeker.Price086.bill86 ε (v.append (read o)) = 3*ε) := by
  intro x s w
  let a : ℤ := if side then -1 else 1
  have p : paid C hr x w s := (launch C hc hr a 0 (-a) 0).2
  refine ⟨fun i n => (readOut p o i n).1.trans (SumRival316.sameHeading p o i n).1.symm,
    fun d => (SumRival316.separate p o d).1,?_⟩
  intro n v
  obtain ⟨_,test,done⟩ := SumService316.survives hc p rfl o n
  exact ⟨test,done,done.2.2.2.2.1⟩

end Astra.ReferenceDuty316
