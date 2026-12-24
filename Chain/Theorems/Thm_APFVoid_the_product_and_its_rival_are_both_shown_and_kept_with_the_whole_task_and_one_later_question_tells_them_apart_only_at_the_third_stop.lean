/-
name: APFVoid_the_product_and_its_rival_are_both_shown_and_kept_with_the_whole_task_and_one_later_question_tells_them_apart_only_at_the_third_stop
title: The product and its rival are both shown and kept with the whole task, and one later question tells them apart only at the third stop
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. carried: either reading is shown on the held cells, kept by the original keeper, paid, with the task profile unchanged.
 2. query: a positive question of a kept cell runs exactly when it shows.
 3. lastProbe: one fixed question runs only at the third stop and only for the product.
 4. sameBeforeAB: at the first two stops the two have one paid future.
note: Both readers serve the original task. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheDisplayOfTheProductOrItsRivalAndWhatIsKept
import Theorems.Thm_APFVoid_at_the_three_stops_of_one_prepared_word_the_whole_original_task_reads_the_same_so_no_decoder_of_the_task_gives_the_first_two_values
import Definitions.Def_APFVoid_TheWordAndTheRoomAtTheThreeStopsAndTheWholeTaskProfile

set_option autoImplicit false

namespace Astra.DutyReaders316

open LawsOfForm APFOne APFPaper1.Continuation APFSib.JointSheets

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132 Seeker.Sheet222

open Seeker.Meet317 (Local Lead wireAt runAt see)

open Astra.ExchangeMates316 Astra.SumKeeper316 Astra.KnockAfterKeeper316

open Astra.CommonRead316 Astra.HeldCross316 Astra.Interactions316

open Astra.DutyTrace316 Astra.DutyRooms316

private theorem mux (s : Room) (k y n : Expr) :
    see s (SettingOnly316.mux k y n) = if see s k then see s y else see s n := by
  change (see s (Seeker.Test231.allOf k y) || see s (Seeker.Test231.allOf (.cross k) n)) = _
  rw [Seeker.Meet317.both,Seeker.Meet317.both,Seeker.Meet317.invert]
  cases see s k <;> simp

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

private theorem represented (alt : Bool) (a : Setting) :
    reader alt (array (representatives (vertex a))) = reader alt (array a) := by
  have t : ∀ u : Setting, array (representatives (vertex u)) = array u ∨
      array (representatives (vertex u)) = (array u).transpose := by decide
  rcases t a with e|e
  · exact congrArg (reader alt) e
  · exact (congrArg (reader alt) e).trans (symmetric _ _)

theorem carried (p : paid C hr x w s) (b : booked s) (alt : Bool) :
    Seeker.Persistence307.paid C hr x (finished alt w) (kept alt s) ∧
    profile C hr (kept alt s) = profile C hr s ∧
    ∀ j : Fin 18, answers (kept alt s) j = decide (reader alt (array (CommonRead316.signs s)) =
      headings ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩) := by
  let a := CommonRead316.signs s
  have ready := Seeker.Meet317.applyWire (funded p b true).1 (display alt) (fun _ => rfl)
  have own : drawn (out alt s) := by intro j; fin_cases j <;> rfl
  obtain ⟨keptPaid,ag,_⟩ := preserve ready own (show booked (out alt s) from b)
  have keptDraw : drawn (kept alt s) := fun j => (ag.2.1 j).symm.trans (own j)
  have known (g : Gate) : see (endRoom true s) g.expr = g.eval (bit true a.1 a.2) :=
    (interpretation _ g).trans (congrArg (fun v => g.eval v) (funext (keptBits p b true)))
  have tag : see (endRoom true s) (Gate.pin 16).expr = HeldControl316.diagonal a := known _
  refine ⟨keptPaid,allTasks (s := kept alt s) (t := s) rfl keptDraw p.2.2.1.2.1,?_⟩
  intro j
  have read (d : Bool) : see (endRoom true s) (askGate (table alt j d)).expr = table alt j d (lamp a) :=
    (known _).trans (askTruth _ a)
  refine (ag.2.2 j).symm.trans ?_
  change see _ (SettingOnly316.mux _ _ _) = _
  rw [mux,tag,read,read]
  have pick : (if HeldControl316.diagonal a then table alt j true (lamp a) else table alt j false (lamp a)) =
      table alt j (HeldControl316.diagonal a) (lamp a) := by cases HeldControl316.diagonal a <;> rfl
  rw [pick]
  exact congrArg (fun z => decide (z = headings ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩)) (represented alt a)

theorem query {v : Local} {t : Room} (p : Seeker.Persistence307.paid C hr x v t)
    (own : drawn t) (j : Fin 18) :
    (InClass C gTwo x ⟨gTwo,v.append (Astra.RawCrossed316.query j)⟩ ↔ answers t j = true) ∧
    (answers t j = true → Seeker.Persistence307.paid C hr x (v.append (Astra.RawCrossed316.query j)) t) := by
  have ok (h : answers t j = true) :=
    Seeker.Meet317.attach p (Astra.RawCrossed316.query j) t.2
      ((Seeker.Cells151.readIff (.inr j) t t).mpr ⟨h,rfl⟩) own (Seeker.Cells151.cost (.inr j))
  refine ⟨⟨?_, fun h => (ok h).2.1⟩,ok⟩
  intro adm
  obtain ⟨⟨z,go⟩,_⟩ := (p.2.2.2.2.2 _).mp adm
  exact ((Seeker.Cells151.readIff (.inr j) t z).mp go).1

/-- One and the same pointer and keeper on both physical readers. At AB
    only the forward display admits the preselected positive minus-2i query. -/
theorem lastProbe (p : paid C hr x w s) (b : booked s) (j : Fin 3)
    (sig : CommonRead316.signs s = cut j) (alt : Bool) :
    let v := (finished alt w).append (Astra.RawCrossed316.query 2)
    (InClass C gTwo x ⟨gTwo,v⟩ ↔ j = 2 ∧ alt = false) ∧
    (j = 2 ∧ alt = false → Seeker.Persistence307.paid C hr x v (kept alt s)) := by
  obtain ⟨paidEnd,_,val⟩ := carried p b alt
  have own : drawn (kept alt s) := by intro k; fin_cases k <;> rfl
  have ask := query paidEnd own 2
  have eq := val 2
  rw [sig,labels] at eq
  have h : answers (kept alt s) 2 = true ↔ j = 2 ∧ alt = false := by
    rw [eq]; fin_cases j <;> cases alt <;> decide
  exact ⟨ask.1.trans h,fun ok => ask.2 (h.mpr ok)⟩

/-- Equality includes every typed paid suffix on the complete original prefix. -/
theorem sameBeforeAB (p : paid C hr x w s) (b : booked s) (j : Fin 3) (before : j ≠ 2)
    (sig : CommonRead316.signs s = cut j) :
    futures C x (finished false w) (finished true w) := by
  obtain ⟨l,_,vl⟩ := carried p b false
  obtain ⟨r,_,vr⟩ := carried p b true
  have eq : ReturnTest.agrees (kept false s) (kept true s) := by
    refine ⟨rfl,fun i => ?_,fun i => ?_⟩
    · fin_cases i <;> rfl
    · change Fin 18 at i
      change answers (kept false s) i = answers (kept true s) i
      rw [vl i,vr i,sig,labels,labels]
      fin_cases j <;> first | rfl | contradiction
  intro k test
  exact (l.2.2.2.2.2 test).trans ((and_congr (Seeker.Return297.moves test eq).2 Iff.rfl).trans (r.2.2.2.2.2 test).symm)

end Astra.DutyReaders316
