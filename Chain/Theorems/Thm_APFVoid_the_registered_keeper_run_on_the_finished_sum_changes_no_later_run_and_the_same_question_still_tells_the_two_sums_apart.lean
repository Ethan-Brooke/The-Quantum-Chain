/-
name: APFVoid_the_registered_keeper_run_on_the_finished_sum_changes_no_later_run_and_the_same_question_still_tells_the_two_sums_apart
title: The registered keeper, run on the finished sum, changes no later run, and the same question still tells the two sums apart
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what the original keeper requires of the two reference sums, Closet 3c1fa86c9, void/reference-duty-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The two sums keep the first member's turned array as the reference and add either that same array or the second member's.
 1. preserve: with the original book present the keeper runs on the finished sum, and every later word is allowed exactly when it was before.
 2. nativeAnswer, keptAnswer: one fixed question tells the two sums apart, before the keeper and after it. The whole bill is three epsilon.
 3. originalBook: the settled room reached from the original launch has that book.
note: Void: so the original keeper does not force the two sums to be one. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheRegisteredKeeperTheWordThatMakesEachSumAndTheQuestionAskedAfterIt
import Theorems.Thm_APFVoid_on_the_room_reached_from_the_original_launch_the_pair_of_labels_and_the_two_sums_with_a_kept_reference_are_two_tests_each_run_and_paid

set_option autoImplicit false

namespace Astra.SumKeeper316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room keys)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233

open Seeker.Meet317 (Local Lead runAt wireAt applyWire attach weaken meet lit read seen)

open Seeker.Domain089 (serveThenSettle89 afterService89)

open Seeker.Derivation (flatFinish)

open Seeker.Pair083 (named83)

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge)

open APFSib.TwoSums

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

theorem make (p : paid C hr x w s) (o : Bool) :
    Seeker.Persistence307.paid C hr x (made w o) (sumRoom o s) :=
  applyWire (applyWire (weaken p) (forkTwo o) (fun _ => rfl)) meet (fun _ => rfl)

theorem preserve {v : Local} {z : Room} (p : Seeker.Persistence307.paid C hr x v z)
    (own : drawn z) (book : booked z) :
    let t := ServingMotion.finish z
    Seeker.Persistence307.paid C hr x (v.append keeper) t ∧ ReturnTest.agrees z t ∧
    ∀ {k : Ctx} (u : Word Fr gTwo k),
      InClass C gTwo x ⟨k,(v.append keeper).append u⟩ ↔ InClass C gTwo x ⟨k,v.append u⟩ := by
  intro t
  have e := (ServingMotion.executes_iff site z t).mpr ⟨book,rfl⟩
  have all : drawn t := by intro j; fin_cases j <;> rfl
  have q := attach p keeper t.2 e all (show charge keeper ⊆ keys from Finset.Subset.refl _)
  have agree : ReturnTest.agrees z t := by
    refine ⟨rfl,fun j => (own j).trans (all j).symm,?_⟩
    intro j
    exact (congrArg value (APFMark.Inside.a_cell_off_the_list_drawn_is_that_cell
      APFMark.Inside.twoModulators.dims z.2 j)).symm
  refine ⟨q,agree,?_⟩
  intro k u
  rw [q.2.2.2.2.2 u,p.2.2.2.2.2 u]
  exact and_congr (Seeker.Return297.moves u agree).2.symm Iff.rfl

theorem nativeAnswer (p : paid C hr x w s) (o d : Bool) :
    InClass C gTwo x ⟨gTwo,(made w o).append (question d)⟩ ↔ d = o := by
  have h := each_answer_is_a_positive_paid_read p o
  change InClass C gTwo x ⟨gTwo,(made w o).append ((wireAt ask).append (read d))⟩ ↔ _
  rw [← Word.append_assoc]
  cases d
  · exact h.2.1.trans eq_comm
  · exact h.2.2.1.trans eq_comm

theorem keptAnswer (p : paid C hr x w s) (book : booked s) (o d : Bool) :
    let v := (made w o).append keeper
    (InClass C gTwo x ⟨gTwo,v.append (question d)⟩ ↔ d=o) ∧
    (∀ ε, Seeker.Price086.bill86 ε (v.append (question d)) = 3*ε) ∧
    Seeker.Persistence307.paid C hr x v (ServingMotion.finish (sumRoom o s)) := by
  intro v
  obtain ⟨q,_,preserved⟩ := preserve (make p o) (fun _ => rfl) book
  refine ⟨(preserved (question d)).trans (nativeAnswer p o d),?_,q⟩
  intro ε
  have sep := (each_answer_is_a_positive_paid_read p d).2.2.2
  have cover : charge (question d) ⊆ keys := by
    have c := sep.2.2.2.1
    change charge (((made w d).append (wireAt ask)).append (read d)) = keys at c
    rw [Word.append_assoc,OccupiedFlight.charge_append] at c
    exact c ▸ Finset.subset_union_right
  change ε * calibration gTwo (charge (v.append (question d))) = _
  have spent : charge v = keys := q.2.2.2.1
  rw [OccupiedFlight.charge_append,spent,Finset.union_eq_left.mpr cover,ServingMotion.exact_bill site,mul_comm]

theorem originalBook : booked (afterService89 named83) := by
  have g := (Seeker.Return.pairRun Seeker.Return.order (flatFinish named83)).2.2.1
  change (afterService89 named83).1 = (flatFinish named83).1 at g
  unfold booked
  rw [g]
  rfl

end Astra.SumKeeper316
