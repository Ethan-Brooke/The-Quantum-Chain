/-
name: APFVoid_after_the_keeper_and_any_number_of_whole_registered_services_the_same_question_still_tells_the_two_sums_apart
title: After the keeper and any number of whole registered services, the same question still tells the two sums apart
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what the original keeper requires of the two reference sums, Closet 3c1fa86c9, void/reference-duty-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 survives: form either sum, run the keeper, run any number of whole registered services, and only then ask. The word is paid, the question tells the two
 sums apart, and its answer is read back.
note: Void: the grid moves on through the services and the inner cells stay. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheKeeperThenAnyNumberOfWholeServicesThenTheQuestion
import Theorems.Thm_APFVoid_the_registered_keeper_run_on_the_finished_sum_changes_no_later_run_and_the_same_question_still_tells_the_two_sums_apart
import Definitions.Def_APFVoid_TheRegisteredKeeperTheWordThatMakesEachSumAndTheQuestionAskedAfterIt

set_option autoImplicit false

namespace Astra.SumService316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room keys)

open Seeker.Self232 Seeker.Sheet222 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local tap slot see wireAt runAt port meet lit read seen applyWire)

open Seeker.Repeat098 (repeatWord98 end98)

open Seeker.Domain089 (afterService89 serveThenSettle89)

open Seeker.Pair083 (named83)

open Seeker.Derivation (flatFinish)

open APFOne.OccupiedFlight (charge charge_append)

open APFSib.TwoSums

open Astra.SumKeeper316

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

private theorem runServices (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Seeker.Contact.Memory) (n : ℕ) :
    Executes step (repeatWord98 n) (end98 0 m) (end98 (n+1) m) ∧
      Seeker.Return.satisfies C hr (end98 (n+1) m) := by
  induction n with
  | zero =>
    have a := Seeker.Repeat098.nextService98 C hc hr 0 m
    exact ⟨a.1,a.2.2⟩
  | succ n ih =>
    have a := Seeker.Repeat098.nextService98 C hc hr (n+1) m
    exact ⟨(executes_append step _ _ _ _).mpr ⟨_,ih.1,a.1⟩,a.2.2⟩

private theorem tapsAfter (z : Room) (n k : ℕ) (i j : Fin 2) :
    see (end98 n z.2) (tap k i j) = see z (tap k i j) := by
  have val (s : Room) : see s (tap k i j) = value (s.2.2 (slot k i j)) :=
    congrArg value (APFMark.Inside.a_cell_off_the_list_drawn_is_that_cell APFMark.Inside.twoModulators.dims s.2 (slot k i j))
  rw [val,val,Seeker.Repeat098.offList98]

private theorem flagAfter (z : Room) (n : ℕ) :
    see (end98 n z.2) allLive = see z allLive := by
  have out : port (end98 n z.2) false = port z false := by
    funext i j
    simp only [port,tapsAfter]
  simp only [allLive,Seeker.Meet317.both,live_bit,out]

theorem survives (hc : 1 ≤ C) (p : paid C hr x w s) (g : s.1 = (afterService89 named83).1)
    (o : Bool) (n : ℕ) :
    Seeker.Persistence307.paid C hr x (again w o n) (final s o n) ∧
    (∀ d, InClass C gTwo x ⟨gTwo,(again w o n).append (read d)⟩ ↔ d=o) ∧
    Seeker.Persistence307.paid C hr x ((again w o n).append (read o)) (seen o (final s o n)) := by
  let z := sumRoom o s
  have grid : z.1 = (flatFinish named83).1 :=
    g.trans (Seeker.Return.pairRun Seeker.Return.order (flatFinish named83)).2.2.1
  have book : booked z := by unfold booked; rw [grid]; rfl
  have k := (preserve (make p o) (fun _ => rfl) book).1
  have eq : ServingMotion.finish z = end98 0 z.2 := Prod.ext grid rfl
  rw [eq] at k
  obtain ⟨run,met⟩ := runServices C hc hr z.2 n
  let u := ((made w o).append keeper).append (repeatWord98 n)
  have go : Executes step u x (end98 (n+1) z.2) :=
    (executes_append step _ _ _ _).mpr ⟨_,k.1,run⟩
  have cost : charge u = keys := by
    rw [show charge u = _ from charge_append _ _,k.2.2.2.1,Seeker.Repeat098.resource98,Finset.union_self]
  have done : Seeker.Persistence307.paid C hr x u (end98 (n+1) z.2) := by
    refine ⟨go,⟨⟨_,go⟩,?_⟩,met,cost,Seeker.Service097.priced97 _ cost,?_⟩
    · change calibration gTwo (charge u) ≤ cap C gTwo
      rw [cost]; exact (ServingMotion.admitted_from_start C hc _ Finset.univ).2
    · intro h v
      rw [Seeker.Close124.fitsAfter C _ go,cost]
      rfl
  have paidEnd := applyWire done ask (fun _ => rfl)
  have old := the_test_of_the_sum o s p.2.2.1.2.2
  have good (d : Bool) : lit (final s o n) d = true ↔ d=o := by
    cases d
    · change see (end98 (n+1) z.2) allLive = true ↔ _
      rw [flagAfter]
      change lit (asked o s) false = true ↔ _
      rw [old.1]
      cases o <;> decide
    · change see (end98 (n+1) z.2) (.cross allLive) = true ↔ _
      rw [Seeker.Meet317.invert,flagAfter]
      change lit (asked o s) true = true ↔ _
      rw [old.2]
      exact eq_comm
  exact ⟨paidEnd,fun d => ((Seeker.Meet317.askFlag paidEnd d).1).trans (good d),
    (Seeker.Meet317.askFlag paidEnd o).2 ((good o).mpr rfl)⟩

end Astra.SumService316
