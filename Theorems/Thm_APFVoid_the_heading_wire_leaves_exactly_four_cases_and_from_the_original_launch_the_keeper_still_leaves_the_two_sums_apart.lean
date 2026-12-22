/-
name: APFVoid_the_heading_wire_leaves_exactly_four_cases_and_from_the_original_launch_the_keeper_still_leaves_the_two_sums_apart
title: The heading wire leaves exactly four cases, and from the original launch the keeper still leaves the two sums apart
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what the original keeper requires of the two reference sums, Closet 3c1fa86c9, void/reference-duty-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. exact: after the heading wire two paid states have every later run alike exactly when their headings are the same.
 2. reachable: each of the four is reached by a paid preparation and read back, for three epsilon.
 3. original: from either original launch, the keeper leaves the two sums apart, and the heading wire leaves them alike.
note: Void: both hold of the same service, task and bill, so these do not choose between them. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFVoid_one_fixed_wire_on_the_finished_sum_reads_four_headings_and_after_it_the_two_sums_have_every_later_run_alike
import Definitions.Def_APFVoid_TheWireThatReadsTheHeadingOfTheSourceProductAndTheQuestionThatAsksForIt

set_option autoImplicit false

namespace Astra.ReferenceDuty316

open APFOne APFPaper1.Continuation LawsOfForm

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local)

open Seeker.Domain089 (serveThenSettle89 afterService89)

open Seeker.Pair083 (named83)

open Seeker.Source241 (initial)

open Astra.Launch316 Astra.SumKeeper316 Astra.SumDetector316

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}

private theorem key (s : Room) : ∃ i n, head s = axis i n := by
  rw [headings]
  apply coverage.1

private theorem detect (i n j k : Bool) :
    component (axis j k) i = threshold n ↔ axis i n = axis j k := by
  revert i n j k
  decide

theorem exact (p : paid C hr x w s) (q : paid C hr x v t) (g : s.1 = t.1) (o b : Bool) :
    (∀ {k : Ctx} (u : Word Fr gTwo k),
      InClass C gTwo x ⟨k,(resultWord w o).append u⟩ ↔
      InClass C gTwo x ⟨k,(resultWord v b).append u⟩) ↔ head s = head t := by
  refine ⟨?_,fun same _ u => sameFuture p q g same o b u⟩
  intro tests
  obtain ⟨i,n,h⟩ := key s
  obtain ⟨j,k,l⟩ := key t
  have eq := ((readOut p o i n).1.symm.trans (tests (probe i n))).trans (readOut q b i n).1
  rw [h,l] at eq ⊢
  exact (detect i n j k).mp (eq.mp ((detect i n i n).mpr rfl))

theorem reachable (p : paid C hr x w s) (i n : Bool) :
    ∃ (v : Local) (t : Room), paid C hr x v t ∧ t.1 = s.1 ∧
    ∀ o, Seeker.Persistence307.paid C hr x ((resultWord v o).append (probe i n)) (closed o t) ∧
      (∀ ε, Seeker.Price086.bill86 ε ((resultWord v o).append (probe i n)) = 3*ε) := by
  obtain ⟨a,b,h⟩ := coverage.2 i n
  obtain ⟨v,t,q,g,l,r,_⟩ := sixteen p a b
  refine ⟨v,t,q,g,?_⟩
  intro o
  have e : component (head t) i = threshold n := by
    rw [headings,l,r,h]
    exact (detect i n i n).mpr rfl
  have read := (readOut q o i n).2 e
  exact ⟨read,read.2.2.2.2.1⟩

theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side : Bool) :
    let x := initial (realInput side)
    let s := afterService89 named83
    let w := serveThenSettle89
    (∀ o d, let v := (made w o).append keeper
      (InClass C gTwo x ⟨gTwo,v.append (question d)⟩ ↔ d=o) ∧
      (∀ ε, Seeker.Price086.bill86 ε (v.append (question d))=3*ε) ∧
      Seeker.Persistence307.paid C hr x v (ServingMotion.finish (APFSib.TwoSums.sumRoom o s))) ∧
    (∀ o, Seeker.Persistence307.paid C hr x (resultWord w o) (closed o s)) ∧
    (∀ {k : Ctx} (u : Word Fr gTwo k), InClass C gTwo x ⟨k,(resultWord w false).append u⟩ ↔
      InClass C gTwo x ⟨k,(resultWord w true).append u⟩) ∧
    (∀ i n, ∃ (v : Local) (t : Room), paid C hr x v t ∧ t.1 = s.1 ∧ ∀ o,
      Seeker.Persistence307.paid C hr x ((resultWord v o).append (probe i n)) (closed o t) ∧
      (∀ ε, Seeker.Price086.bill86 ε ((resultWord v o).append (probe i n)) = 3*ε)) := by
  intro x s w
  let a : ℤ := if side then -1 else 1
  have p : paid C hr x w s := (launch C hc hr a 0 (-a) 0).2
  exact ⟨keptAnswer p originalBook,closedPaid p,fun {_} u => sameFuture p p rfl rfl false true u,reachable p⟩

end Astra.ReferenceDuty316
