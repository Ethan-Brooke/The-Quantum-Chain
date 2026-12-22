/-
name: APFSeeker_a_receiver_that_keeps_all_eight_raw_joints_passes_the_full_service_and_every_renewal_and_the_old_copy_keeps_at_most_four_of_them
title: A receiver that keeps all eight raw joints passes the full service and every renewal, and the old copy keeps at most four of them
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 320 of the packet 350 to 353 (251 sources), Closet seeker/320/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 1. A fixed wire packs which of the eight raw sign joints was met into the two held rings. It keeps them all apart by paid tests, with the full
    service, its task and three keys, and after any positive number of renewals. So these do not force a loss.
 2. The old copy leaves at most four settled answers for the eight, and no common later word parts two that it merged.
 3. If the four old answers are asked for and also the answer on a fifth preparation, no stable answer merges any two of the eight.
 Sources, in order: Held320, Pack320, Direct320, Trial320, Fifth320, Result320.
note: Said of the original two-ring occupant and its alignment (actualJointTwo, alignTwo), or of the finite inputs named. Rows 4020 and 4021 have what that occupant does not meet; so these stand as calculations on it. That the counted joint must do such a test is not claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S320_TheEightRawJointsPackedInTwoHeldRingsAndTheFifthPreparation
import Theorems.Thm_APFSeeker_one_fixed_wire_before_the_copy_keeps_the_product_through_it_and_another_that_keeps_the_conjugate_passes_the_same_three_endings_and_every_renewal
import Theorems.Thm_APFSeeker_one_ending_kept_and_two_merged_by_a_fixed_exchange_and_copy_on_one_paid_history_with_every_later_answer_of_the_kept_one_the_same
import Theorems.Thm_APFSeeker_three_paid_endings_share_one_raw_joint_after_the_copy_and_still_have_different_paid_futures
import Theorems.Thm_APFSeeker_a_detectable_simultaneous_turn_and_any_loss_force_both_the_product_and_the_shared_turn
import Theorems.Thm_APFSeeker_a_loss_and_two_surviving_distinctions_force_the_product_even_for_arbitrary_answers
import Theorems.Thm_APFSeeker_each_step_of_the_mark_meeting_preserves_the_carried_task_and_the_complete_three_key_bill
import Theorems.Thm_APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading
import Theorems.Thm_APFSeeker_the_eight_paid_histories_obey_the_knock_condition_for_every_choice_of_the_last_wire

set_option autoImplicit false

namespace Astra.Apparatus316
end Astra.Apparatus316
namespace Astra.RecordRefinement316
end Astra.RecordRefinement316
namespace Seeker.Direct320
end Seeker.Direct320
namespace Seeker.Fifth320
end Seeker.Fifth320
namespace Seeker.Pack320
end Seeker.Pack320
namespace Seeker.Serial319
end Seeker.Serial319
namespace Seeker.Trial320
end Seeker.Trial320

namespace Seeker.Held320
open Seeker.Close318
open APFOne APFPaper1.Continuation
open Seeker.Dispatch (Room)
open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132
open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316
open Seeker.Reuse116 (remaining)
open Seeker.Families090 (cellTest90)
open Astra.RecordRefinement316 Astra.Apparatus316
open APFSib.JointSheets
open Seeker.Frame194 (swapCtx exchangeRoom)
variable {t : Room} {v : Offer}
variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)
variable {y : Room}

theorem heldShape (p : paid C hr x w s) (j : Fin 2) :
    context89 s.2 j = stencil (signAt s j) := by
  obtain ⟨i,hi⟩ := (Seeker.Reentry303.heldPhase _).mp (p.2.2.1.2.2 j)
  unfold signAt
  rw [hi]
  fin_cases i <;> rfl

theorem contextAgrees (p : paid C hr x w s) (q : paid C hr y v t)
    (g : s.1 = t.1) (ctx : context89 s.2 = context89 t.2) : ReturnTest.agrees s t := by
  refine ⟨g,fun i => (p.2.2.1.2.1 i).trans (q.2.2.1.2.1 i).symm,?_⟩
  have part (j : Fin 2) (i : Fin 9) :=
    congrArg (fun z : APFPaper5.K1.SideAndRing.St => (Fin.cases z.1 z.2 i : Bool)) (congrFun ctx j)
  intro k
  fin_cases k
  · exact part 0 0
  · exact part 0 1
  · exact part 0 2
  · exact part 0 3
  · exact part 0 4
  · exact part 0 5
  · exact part 0 6
  · exact part 0 7
  · exact part 0 8
  · exact part 1 0
  · exact part 1 1
  · exact part 1 2
  · exact part 1 3
  · exact part 1 4
  · exact part 1 5
  · exact part 1 6
  · exact part 1 7
  · exact part 1 8

theorem samePattern (p : paid C hr x w s) (q : paid C hr y v t) (g : s.1 = t.1)
    (e : patternOf s = patternOf t) :
    ReturnTest.agrees s t ∧ remaining C x w = remaining C y v ∧
    ∀ A : Mx 2, chance s A = chance t A := by
  have ctx : context89 s.2 = context89 t.2 := by
    funext j
    rw [heldShape p,heldShape q]
    apply congrArg stencil
    fin_cases j
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  have ag := contextAgrees p q g ctx
  refine ⟨ag,samePaid p q (ReturnTest.agree_gives_same_profile C _ _ ag),?_⟩
  intro A
  unfold chance
  rw [ringNumber (s := s) (t := t) ctx]

theorem recoverPattern (p : paid C hr x w s) (q : paid C hr y v t)
    (e : remaining C x w = remaining C y v) : patternOf s = patternOf t := by
  have h (j : Fin 18) : (value (s.2.2 j) = true ↔ value (t.2.2 j) = true) :=
    (atCut p.1 p.2.1 (by rw [p.2.2.2.1]) j).1.symm.trans
      ((Iff.of_eq (congrFun e ⟨gTwo,cellTest90 j⟩)).trans
      (atCut q.1 q.2.1 (by rw [q.2.2.2.1]) j).1)
  exact Prod.ext (Prod.ext (Bool.eq_iff_iff.mpr (h 4)) (Bool.eq_iff_iff.mpr (h 8)))
    (Serial319.keepSigns p q e)

/-- Only the reached copy cut needs the held-ring hypotheses. -/
theorem twinsEqual {a b : Room} (p : paid C hr x w (coarseRoom a))
    (q : paid C hr y v (coarseRoom b)) (g : a.1 = b.1)
    (k : signAt (coarseRoom a) 1 = signAt (coarseRoom b) 1) :
    remaining C x w = remaining C y v := by
  have h (z : Room) : signAt (coarseRoom z) 0 = signAt (coarseRoom z) 1 := by
    unfold signAt coarseRoom
    rw [(copied _).2.1 0,(copied _).2.1 1]
  exact (samePattern p q g (Prod.ext ((h a).trans (k.trans (h b).symm)) k)).2.1

/-- Eight arrays enter the comparison. The copied interiors have at most
    four settled profiles. Any one common follow-up preserves a collision. -/
theorem loss {v : Index → Offer} {a : Index → Room}
    (runs : ∀ i, paid C hr x ((v i).append coarseWord) (coarseRoom (a i)))
    (grid : ∀ i j, (a i).1 = (a j).1) (u : Offer) :
    ¬ Function.Injective (post C x v u) := by
  intro inj
  let f := fun i => signAt (coarseRoom (a i)) 1
  have ei : Function.Injective f :=
    fun i j e => inj (common_suffix (twinsEqual (runs i) (runs j) (grid i j) e) u)
  have bound := Fintype.card_le_of_injective f ei
  norm_num [Index,Signs] at bound

theorem productForced (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    {v : Index → Offer} {a : Index → Room} {u : Offer}
    (runs : ∀ i, paid C hr x ((v i).append coarseWord) (coarseRoom (a i)))
    (grid : ∀ i j, (a i).1 = (a j).1)
    (cal : Duty319.tests C x w s (post C x v u))
    (st : stableAnswers (post C x v u)) :
    ∀ i j, post C x v u i = post C x v u j ↔
      productReading (point i) = productReading (point j) :=
  (Duty319.calibrated hc p l r cal st).mpr (loss runs grid u)

theorem integerForced {V : Type*} [AddCommGroup V] [IsAddTorsionFree V]
    {v : Index → Offer} {a : Index → Room} {u : Offer}
    (runs : ∀ i, paid C hr x ((v i).append coarseWord) (coarseRoom (a i)))
    (grid : ∀ i j, (a i).1 = (a j).1)
    (R : JointM →+ V) (st : Loss318.stable R)
    (reads : ∀ i j, post C x v u i = post C x v u j ↔ R (point i) = R (point j))
    (signal : post C x v u 0 ≠ post C x v u togetherStep) :
    Loss318.exactOn R true ∧ ∀ X, R (knockFirst X) = R (knockSecond X) ∧
      R (knockFirst (knockSecond X)) = -R X := by
  have merges : ¬ Function.Injective R :=
    fun inj => loss runs grid u (fun i j h => different (inj ((reads i j).mp h)))
  exact Loss318.derived st merges ⟨point 0,fun e => signal ((reads _ _).mpr e.symm)⟩

end Seeker.Held320

namespace Seeker.Pack320
open Seeker.Meet317
open Seeker.Close318
open APFOne APFPaper1.Continuation
open Seeker.Dispatch (Room)
open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132
open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316
open Seeker.Reuse116 (remaining)
open Seeker.Families090 (cellTest90)
open Astra.RecordRefinement316 Astra.Apparatus316
open APFSib.JointSheets
open Seeker.Frame194 (swapCtx exchangeRoom)
variable {t : Room} {v : Offer}
variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)
variable {y : Room}

theorem storedBits (p : Pattern) : three p = entries (array p) := by
  rcases p with ⟨⟨a,b⟩,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem roundTrip (p : Pattern) : array (arrange (three p)) = array p := by
  rcases p with ⟨⟨a,b⟩,c,d⟩
  ext i j
  fin_cases i <;> fin_cases j <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem originalArray (s : Room) : array (patternOf s) = joint s.2 := (Void318.raw s).symm

theorem eval4 (s : Room) (f : Pattern → Bool) : bitAt s (table4 f) = f (patternOf s) := by
  change _ = f ((bitAt s (.var 6),bitAt s (.var 10)),signAt s 1)
  simp only [table4,mux,Serial319.readBits]
  cases bitAt s (.var 6) <;> cases bitAt s (.var 10) <;> rfl

theorem copiedBits (s : Room) : bits (copiedRoom s) = three (patternOf s) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact eval4 s (fun u => (three u).1)
  · exact eval4 s (fun u => (three u).2.1)
  · exact eval4 s (fun u => (three u).2.2)

theorem offHeld (s : Room) : ¬ held (context89 (copiedRoom s).2 1) := by
  intro h
  have e : (context89 (copiedRoom s).2 1).2 6 = (context89 (copiedRoom s).2 1).2 7 := rfl
  obtain ⟨k,hk⟩ := (Seeker.Reentry303.heldPhase _).mp h
  rw [hk] at e
  fin_cases k <;> contradiction

theorem eval3 (s : Room) (f : Trio → Bool) : bitAt s (table3 f) = f (bits s) := by
  change _ = f (bitAt s (.var 14),signAt s 1)
  simp only [table3,mux,Serial319.readBits]
  cases bitAt s (.var 14) <;> rfl

theorem restored (s : Room) (j : Fin (gTwo.2.dims.2 + 1)) :
    value ((receivedRoom s).2.2 j) = showPair (arrange (three (patternOf s))) j := by
  change bitAt (copiedRoom s) (table3 (fun t => showPair (arrange t) j)) = _
  rw [eval3,copiedBits]

theorem positions (s : Room) :
    context89 (receivedRoom s).2 0 = stencil (arrange (three (patternOf s))).1 ∧
    context89 (receivedRoom s).2 1 = stencil (arrange (three (patternOf s))).2 := by
  let z := receivedRoom s
  let u := arrange (three (patternOf s))
  have a (i : Fin 9) :
      value ((firstOf z.2).2 i) = Fin.cases (stencil u.1).1 (stencil u.1).2 i := by
    change value ((receivedRoom s).2.2 ⟨i.val,_⟩) = _
    rw [restored]
    fin_cases i <;> rfl
  have b (i : Fin 9) :
      value ((secondOf z.2).2 i) = Fin.cases (stencil u.2).1 (stencil u.2).2 i := by
    change value ((receivedRoom s).2.2 ⟨i.val+9,_⟩) = _
    rw [restored]
    fin_cases i <;> rfl
  refine ⟨Prod.ext (a 0) (funext fun j => ?_), Prod.ext (b 0) (funext fun j => ?_)⟩
  · exact a j.succ
  · exact b j.succ

theorem pattern (s : Room) :
    patternOf (receivedRoom s) = arrange (three (patternOf s)) := by
  conv => lhs; unfold patternOf signAt
  rw [(positions s).1,(positions s).2]
  generalize arrange (three (patternOf s)) = u
  rcases u with ⟨⟨a,b⟩,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

open Seeker.Frame194 (exchangeWord exchangeCost exchangeRuns)

/-- Every intermediate cut retains execution, service, all three keys
    and the full suffix test. Heldness is restored at the output. -/
theorem cuts (p : paid C hr x w s) :
    Persistence307.paid C hr x (w.append (wireAt packWire)) (packed s) ∧
    Persistence307.paid C hr x ((w.append (wireAt packWire)).append exchangeWord)
      (exchangeRoom (packed s)) ∧
    Persistence307.paid C hr x (viaCopy w) (copiedRoom s) ∧
    paid C hr x (receive w) (receivedRoom s) := by
  have a : Persistence307.paid C hr x (w.append (wireAt packWire)) (packed s) :=
    applyWire (Meet317.weaken p) packWire (fun _ => rfl)
  have b : Persistence307.paid C hr x ((w.append (wireAt packWire)).append exchangeWord)
      (exchangeRoom (packed s)) :=
    attach a exchangeWord (exchangeRoom (packed s)).2 (exchangeRuns _) (fun _ => rfl) exchangeCost
  have c : Persistence307.paid C hr x (viaCopy w) (copiedRoom s) := by
    rw [viaCopy,coarseWord,← Word.append_assoc]
    exact applyWire b Self232.duplicate (copied _).2.2
  have f : Persistence307.paid C hr x (receive w) (receivedRoom s) :=
    applyWire c readWire (fun _ => rfl)
  refine ⟨a,b,c,f.1,f.2.1,⟨f.2.2.1,fun _ => rfl,?_⟩,f.2.2.2⟩
  have liveR (u : Signs) : held (stencil u) := by
    rcases u with ⟨a,b⟩
    rw [APFOccupant.HeldRing.held_iff]
    cases a <;> cases b <;> simp [stencil]
  intro j
  fin_cases j
  · exact (positions s).1.symm ▸ liveR _
  · exact (positions s).2.symm ▸ liveR _

theorem run (p : paid C hr x w s) : paid C hr x (receive w) (receivedRoom s) :=
  (cuts p).2.2.2

theorem arraySaved (s : Room) : joint (receivedRoom s).2 = joint s.2 := by
  rw [← originalArray,pattern,roundTrip,originalArray]

theorem sameIff (p : paid C hr x w s) (q : paid C hr y v t) (g : s.1 = t.1) :
    remaining C x (receive w) = remaining C y (receive v) ↔ joint s.2 = joint t.2 := by
  constructor
  · intro e
    have m := Held320.recoverPattern (run p) (run q) e
    rw [← arraySaved s,← arraySaved t,← originalArray,← originalArray,m]
  · intro e
    have pat : patternOf (receivedRoom s) = patternOf (receivedRoom t) := by
      rw [pattern,pattern,storedBits,storedBits,originalArray,originalArray,e]
    exact (Held320.samePattern (run p) (run q) g pat).2.1

theorem fixed (p : paid C hr x w s)
    (a : arrange (three (patternOf s)) = patternOf s) :
    ReturnTest.agrees (receivedRoom s) s ∧ remaining C x (receive w) = remaining C x w ∧
    ∀ E : Mx 2, chance (receivedRoom s) E = chance s E :=
  Held320.samePattern (run p) p rfl ((pattern s).trans a)

end Seeker.Pack320

namespace Seeker.Direct320
open Seeker.Pack320 Seeker.Meet317
open Seeker.Close318
open APFOne APFPaper1.Continuation
open Seeker.Dispatch (Room)
open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132
open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316
open Seeker.Reuse116 (remaining)
open Seeker.Families090 (cellTest90)
open Astra.RecordRefinement316 Astra.Apparatus316
open APFSib.JointSheets
open Seeker.Frame194 (swapCtx exchangeRoom)
variable {t : Room} {v : Offer}
variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)
variable {y : Room}

theorem fastBits (s : Room) (j : Fin (gTwo.2.dims.2 + 1)) :
    value ((output s).2.2 j) = value ((receivedRoom s).2.2 j) := by
  rw [restored]
  exact eval4 s (fun p => showPair (arrange (three p)) j)

theorem fastContext (s : Room) : context89 (output s).2 = context89 (receivedRoom s).2 := by
  have a (i : Fin 9) :
      value ((firstOf (output s).2).2 i) = value ((firstOf (receivedRoom s).2).2 i) :=
    fastBits s ⟨i.val,by change i.val < 18; omega⟩
  have b (i : Fin 9) :
      value ((secondOf (output s).2).2 i) = value ((secondOf (receivedRoom s).2).2 i) :=
    fastBits s ⟨i.val+9,by change i.val+9 < 18; omega⟩
  funext j
  fin_cases j
  · exact Prod.ext (a 0) (funext fun k => a k.succ)
  · exact Prod.ext (b 0) (funext fun k => b k.succ)

theorem runDirect (p : paid C hr x w s) :
    paid C hr x (fast w) (output s) ∧
    ReturnTest.agrees (output s) (receivedRoom s) ∧
    remaining C x (fast w) = remaining C x (receive w) ∧
    ∀ E : Mx 2, chance (output s) E = chance (receivedRoom s) E := by
  have c := fastContext s
  have a := applyWire (Meet317.weaken p) direct (fun _ => rfl)
  have h : ∀ j, held (context89 (output s).2 j) := by
    rw [c]
    exact (Pack320.run p).2.2.1.2.2
  have q : paid C hr x (fast w) (output s) :=
    ⟨a.1,a.2.1,⟨a.2.2.1,fun _ => rfl,h⟩,a.2.2.2⟩
  refine ⟨q,Held320.samePattern q (Pack320.run p) rfl ?_⟩
  unfold patternOf signAt
  rw [c]

theorem fastIff (p : paid C hr x w s) (q : paid C hr y v t) (g : s.1 = t.1) :
    remaining C x (fast w) = remaining C y (fast v) ↔ joint s.2 = joint t.2 := by
  rw [(runDirect p).2.2.1,(runDirect q).2.2.1,sameIff p q g]

theorem directFixed (p : paid C hr x w s) (h : arrange (three (patternOf s)) = patternOf s) :
    ReturnTest.agrees (output s) s ∧ remaining C x (fast w) = remaining C x w ∧
    ∀ E : Mx 2, chance (output s) E = chance s E := by
  apply Held320.samePattern (runDirect p).1 p rfl
  have e : patternOf (output s) = patternOf (receivedRoom s) := by
    unfold patternOf signAt
    rw [fastContext]
  exact e.trans ((Pack320.pattern s).trans h)

end Seeker.Direct320

namespace Seeker.Trial320
open Seeker.Direct320
open Seeker.Serial319 (fine doubleRoom doubleWord)
open Seeker.Pack320 Seeker.Meet317
open Seeker.Close318
open APFOne APFPaper1.Continuation
open Seeker.Dispatch (Room)
open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132
open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316
open Seeker.Reuse116 (remaining)
open Seeker.Families090 (cellTest90)
open Astra.RecordRefinement316 Astra.Apparatus316
open APFSib.JointSheets
open Seeker.Frame194 (swapCtx exchangeRoom)
variable {t : Room} {v : Offer}
variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)
variable {y : Room}

theorem repeated (p : paid C hr x w s) (n : ℕ) :
    paid C hr x (turnsOf n w) (moved n s) ∧ (moved n s).1 = s.1 ∧
    joint (moved n s).2 = knockFirst^[n] (joint s.2) := by
  induction n with
  | zero => exact ⟨p,rfl,rfl⟩
  | succ n h =>
    refine ⟨turnPaid h.1 0,h.2.1,?_⟩
    rw [Function.iterate_succ_apply',← h.2.2]
    exact (pairAction _ h.1.2.2.1.2.2).1

theorem gridAfter (s : Room) (i : Fin 2) : (after i s).1 = s.1 := rfl

theorem gridDouble (s : Room) : (doubleRoom s).1 = s.1 :=
  (gridAfter (after 0 s) 1).trans (gridAfter s 0)

theorem gridReset (s : Room) (n : ℕ) : (resetTo n s).1 = s.1 := by
  induction n with
  | zero => rfl
  | succ n h => exact (gridAfter (resetTo n s) 0).trans h

theorem gridLanded (s y : Room) (n : ℕ) : (landed s n y).1 = y.1 :=
  (gridReset (result s y) n).trans (show (result s y).1 = y.1 from rfl)

theorem gridFinish (s : Room) (j : Ending) : (finish s j).1 = s.1 := by
  have h : (atControl (after 0 s) 3).1 = s.1 := by
    unfold atControl
    rw [gridLanded]
    exact (gridAfter (after 0 (after 0 s)) 0).trans
      ((gridAfter (after 0 s) 0).trans (gridAfter s 0))
  cases j <;> simp only [finish, gridReset, gridLanded, h]

theorem inputRuns (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Index) :
    paid C hr x (lane w s i) (arrived s i) ∧
    (arrived s i).1 = s.1 ∧ joint (arrived s i).2 = point i := by
  obtain ⟨a,b,c,d,_⟩ := Duty319.controls hc p l r
  have h (j : Ending) : paid C hr x (fine w s j) (finish s j) := (readings hc p l r j).1
  unfold lane arrived
  by_cases f : i = firstStep
  · simp only [if_pos f]
    rw [f]
    exact ⟨h .oneKnock,gridFinish s .oneKnock,c⟩
  by_cases g : i = (3,0)
  · simp only [if_neg f,if_pos g]
    rw [g]
    exact ⟨h .threeKnocks,gridFinish s .threeKnocks,d⟩
  simp only [if_neg f,if_neg g]
  by_cases e : i.2 = 0
  · simp only [if_pos e]
    obtain ⟨k,m,n⟩ := repeated (h .kept) i.1.val
    refine ⟨k,m.trans (gridFinish s .kept),?_⟩
    rw [n,a]
    change _ = knockFirst^[i.1.val] (if i.2 = 0 then seedJ else bothJ)
    rw [if_pos e]
    rfl
  · simp only [if_neg e]
    have t : paid C hr x (doubleWord (fine w s .kept)) (doubleRoom (finish s .kept)) :=
      turnPaid (turnPaid (h .kept) 0) 1
    obtain ⟨k,m,n⟩ := repeated t i.1.val
    refine ⟨k,m.trans ((gridDouble _).trans (gridFinish s .kept)),?_⟩
    rw [n,b]
    change _ = knockFirst^[i.1.val] (if i.2 = 0 then seedJ else bothJ)
    rw [if_neg e]
    rfl

theorem injective (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    Function.Injective (answers C x w s) ∧
    bypass C x w s = answers C x w s := by
  have f := inputRuns hc p l r
  constructor
  · intro i j e
    have h := (sameIff (f i).1 (f j).1 ((f i).2.1.trans (f j).2.1.symm)).mp e
    rw [(f i).2.2,(f j).2.2] at h
    exact different h
  · funext i
    exact (runDirect (f i).1).2.2.1

theorem threeOriginal (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Ending) :
    let u := fine w s i
    let z := finish s i
    paid C hr x u z ∧
    paid C hr x (receive u) (receivedRoom z) ∧
    paid C hr x (fast u) (output z) ∧
    remaining C x (receive u) = remaining C x u ∧
    remaining C x (fast u) = remaining C x u ∧
    (∀ E : Mx 2, chance (receivedRoom z) E = chance z E ∧ chance (output z) E = chance z E) := by
  intro u z
  have a : paid C hr x u z := (readings hc p l r i).1
  have pat : patternOf z = Serial319.ports (Serial319.label i) := (Serial319.original hc p l r i).1
  have eq : arrange (three (patternOf z)) = patternOf z := by
    rw [pat]
    cases i <;> decide
  have b := Pack320.fixed a eq
  have c := directFixed a eq
  exact ⟨a,Pack320.run a,(runDirect a).1,b.2.1,c.2.1,fun E => ⟨b.2.2 E,c.2.2 E⟩⟩

theorem fourth (p : paid C hr x w s) (a : patternOf s = ((true,true),(true,true))) :
    let v := doubleWord w
    let z := doubleRoom s
    paid C hr x v z ∧
    paid C hr x (receive v) (receivedRoom z) ∧
    paid C hr x (fast v) (output z) ∧
    remaining C x (receive v) = remaining C x v ∧
    remaining C x (fast v) = remaining C x v ∧
    (∀ E : Mx 2, chance (receivedRoom z) E = chance z E ∧ chance (output z) E = chance z E) ∧
    remaining C x (receive v) Duty319.cellQ := by
  intro v z
  have e : paid C hr x v z := turnPaid (turnPaid p 0) 1
  have h0 : signAt s 0 = (true,true) := congrArg Prod.fst a
  have h1 : signAt s 1 = (true,true) := congrArg Prod.snd a
  have pat : patternOf z = ((false,true),(false,true)) := by
    unfold patternOf z doubleRoom
    rw [signOther _ 1 0 (by decide),signTurn _ p.2.2.1.2.2 0,
      signTurn _ (turnPaid p 0).2.2.1.2.2 1,signOther _ 0 1 (by decide),h0,h1]
    rfl
  have eq : arrange (three (patternOf z)) = patternOf z := by rw [pat]; decide
  have b := Pack320.fixed e eq
  have c := directFixed e eq
  refine ⟨e,Pack320.run e,(runDirect e).1,b.2.1,c.2.1,fun E => ⟨b.2.2 E,c.2.2 E⟩,?_⟩
  rw [b.2.1]
  apply (atCut e.1 e.2.1 (by rw [e.2.2.2.1]) 12).1.mpr
  change (context89 z.2 1).2 2 = true
  have h : signAt z 1 = (false,true) := congrArg Prod.snd pat
  rw [Held320.heldShape e,h]
  rfl

theorem faithful (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    Duty319.tests C x w s (answers C x w s) ∧
    stableAnswers (answers C x w s) ∧ Function.Injective (answers C x w s) := by
  have f := (injective hc p l r).1
  refine ⟨?_,fun i j e => by rw [f e]; exact ⟨rfl,rfl⟩,f⟩
  have a : patternOf (finish s .kept) = ((true,true),(true,true)) := (Serial319.original hc p l r .kept).1
  have g (i : Ending) := (threeOriginal hc p l r i).2.2.2.1
  have pos := (fourth (threeOriginal hc p l r .kept).1 a).2.2.2.2.2.2
  obtain ⟨_,_,_,_,no,yes,_⟩ := Duty319.controls hc p l r
  have neg : ¬ remaining C x (receive (fine w s .kept)) Duty319.cellQ := by
    rw [g .kept]
    exact fun h => (alternative_pointer hc p l r .kept).1.mp h rfl
  refine ⟨iff_of_false neg no,iff_of_true pos yes,?_,?_⟩
  · exact Iff.of_eq (congrFun (g .oneKnock) (Duty319.oldQ s))
  · exact Iff.of_eq (congrFun (g .threeKnocks) (Duty319.oldQ s))

end Seeker.Trial320

namespace Seeker.Fifth320
open Seeker.Trial320
open Seeker.Direct320
open Seeker.Serial319 (fine doubleRoom doubleWord)
open Seeker.Pack320 Seeker.Meet317
open Seeker.Close318
open APFOne APFPaper1.Continuation
open Seeker.Dispatch (Room)
open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132
open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316
open Seeker.Reuse116 (remaining)
open Seeker.Families090 (cellTest90)
open Astra.RecordRefinement316 Astra.Apparatus316
open APFSib.JointSheets
open Seeker.Frame194 (swapCtx exchangeRoom)
variable {t : Room} {v : Offer}
variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)
variable {y : Room}

theorem codeBook (i : Index) : (arrange (entries (point i))).2.1 = anchor i := by
  rcases i with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> decide

theorem recover (p : Pattern) :
    (arrange (three p)).2.1 = p.2.1 → arrange (three p) = p := by
  rcases p with ⟨⟨a,b⟩,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem right (s : Room) (n : ℕ) : signAt (moved n s) 1 = signAt s 1 := by
  induction n with
  | zero => rfl
  | succ n h => exact (signOther _ 0 1 (by decide)).trans h

theorem orientation (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Index) :
    (signAt (arrived s i) 1).1 = anchor i := by
  have a (j : Ending) : signAt (finish s j) 1 = (Serial319.ports (Serial319.label j)).2 :=
    congrArg Prod.snd (Serial319.original hc p l r j).1
  have h := (readings hc p l r .kept).1
  unfold arrived anchor
  by_cases f : i = firstStep
  · simp only [if_pos f,a]
    rfl
  by_cases g : i = (3,0)
  · simp only [if_neg f,if_pos g,a]
    rfl
  simp only [if_neg f,if_neg g,right]
  by_cases e : i.2 = 0
  · rw [if_pos e,a,decide_eq_true e]
    rfl
  · rw [if_neg e,decide_eq_false e,doubleRoom,signTurn _ (turnPaid h 0).2.2.1.2.2 1,
        signOther _ 0 1 (by decide),a]
    rfl

theorem allEight (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Index) :
    let z := arrived s i
    let u := lane w s i
    paid C hr x u z ∧
    paid C hr x (receive u) (receivedRoom z) ∧
    paid C hr x (fast u) (output z) ∧
    ReturnTest.agrees (receivedRoom z) z ∧ ReturnTest.agrees (output z) z ∧
    remaining C x (receive u) = remaining C x u ∧
    remaining C x (fast u) = remaining C x u ∧
    (∀ E : Mx 2, chance (receivedRoom z) E = chance z E ∧ chance (output z) E = chance z E) := by
  intro z u
  obtain ⟨q,_,e⟩ := inputRuns hc p l r i
  have a : arrange (three (patternOf z)) = patternOf z := by
    apply recover
    rw [storedBits,originalArray,show joint z.2 = point i from e,codeBook]
    exact (orientation hc p l r i).symm
  have b := Pack320.fixed q a
  have d := directFixed q a
  exact ⟨q,Pack320.run q,(runDirect q).1,b.1,d.1,b.2.1,d.2.1,fun E => ⟨b.2.2 E,d.2.2 E⟩⟩

theorem read12 (p : paid C hr x w s) :
    remaining C x w Duty319.cellQ ↔ (signAt s 1).1 = false := by
  refine (atCut p.1 p.2.1 (by rw [p.2.2.2.1]) 12).1.trans ?_
  change (context89 s.2 1).2 2 = true ↔ _
  rw [Held320.heldShape p]
  rcases signAt s 1 with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem oldAndNew (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Index) :
    let u := lane w s i
    paid C hr x (u.append coarseWord) (coarseRoom (arrived s i)) ∧
    (remaining C x (u.append coarseWord) Duty319.cellQ ↔ anchor i = false) ∧
    (Trial320.answers C x w s i Duty319.cellQ ↔ anchor i = false) ∧
    (bypass C x w s i Duty319.cellQ ↔ anchor i = false) ∧
    charge ((receive u).append (cellTest90 12)) = keys ∧
    ∀ ε, bill86 ε ((receive u).append (cellTest90 12)) = 3 * ε := by
  intro u
  obtain ⟨q,d,_,_,_,b,c,_⟩ := allEight hc p l r i
  have e (z : Room) : signAt (coarseRoom z) 1 = signAt z 1 := by
    unfold coarseRoom signAt
    rw [(copied _).2.1 1,(swapCtx z).1]
  refine ⟨coarsePaid q,?_,?_,?_,Serial319.pointerBill d 12⟩
  · rw [read12 (coarsePaid q),e,orientation hc p l r]
  · unfold Trial320.answers
    rw [b,read12 q,orientation hc p l r]
  · unfold bypass
    rw [c,read12 q,orientation hc p l r]

theorem sameProduct : productReading (point 0) = productReading (point hiddenStep) :=
  (products 0 hiddenStep).mpr (Or.inr (sub_zero _))

/-- Extending the old pointer obligation by just this fifth comparison
    rules out *all* collisions under the four calibrations and stability. -/
theorem fifthForces (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    {R : Index → WordFrom Fr gTwo → Prop}
    (cal : Duty319.tests C x w s R) (st : stableAnswers R)
    (fifth : R hiddenStep Duty319.cellQ ↔
      remaining C x ((lane w s hiddenStep).append coarseWord) Duty319.cellQ) :
    Function.Injective R := by
  by_contra loss
  have eq := ((Duty319.calibrated hc p l r cal st).mpr loss 0 hiddenStep).mpr sameProduct
  have ok := fifth.mpr ((oldAndNew hc p l r hiddenStep).2.1.mpr (by decide))
  rw [← eq] at ok
  exact (Duty319.controls hc p l r).2.2.2.2.1 (cal.1.mp ok)

end Seeker.Fifth320

namespace Seeker.Result320
open Seeker.Fifth320
open Seeker.Trial320
open Seeker.Direct320
open Seeker.Serial319 (fine doubleRoom doubleWord)
open Seeker.Pack320 Seeker.Meet317
open Seeker.Close318
open APFOne APFPaper1.Continuation
open Seeker.Dispatch (Room)
open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132
open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316
open Seeker.Reuse116 (remaining)
open Seeker.Families090 (cellTest90)
open Astra.RecordRefinement316 Astra.Apparatus316
open APFSib.JointSheets
open Seeker.Frame194 (swapCtx exchangeRoom)
variable {t : Room} {v : Offer}
variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)
variable {y : Room}

/-- The right duty to add cannot be inferred from permission to offer a
    word. A mandatory held copy with a common suffix fails this extra test. -/
theorem incompatible (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    {v : Index → Offer} {a : Index → Room} {u : Offer}
    (runs : ∀ i, paid C hr x ((v i).append coarseWord) (coarseRoom (a i)))
    (grid : ∀ i j, (a i).1 = (a j).1)
    (cal : Duty319.tests C x w s (Held320.post C x v u))
    (st : stableAnswers (Held320.post C x v u)) :
    ¬ (Held320.post C x v u hiddenStep Duty319.cellQ ↔
      remaining C x ((lane w s hiddenStep).append coarseWord) Duty319.cellQ) :=
  fun h => Held320.loss runs grid u (fifthForces hc p l r cal st h)

theorem exampleOn (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    certificate C hr x w s := by
  obtain ⟨cal,st,inj⟩ := faithful hc p l r
  have e := oldAndNew hc p l r
  refine ⟨cal,st,inj,(Trial320.injective hc p l r).2,sameProduct,?_,?_,?_⟩
  · exact fun h => (by decide : anchor 0 ≠ false) ((e 0).2.2.1.mp h)
  · exact (e hiddenStep).2.2.1.mpr (by decide)
  intro i
  obtain ⟨q,g,u⟩ := inputRuns hc p l r i
  obtain ⟨_,d,f,_,_,b,c,a⟩ := allEight hc p l r i
  obtain ⟨o,h,k,_,cost⟩ := e i
  exact ⟨q,g,u,o,d,f,b,c,a,k.trans h.symm,cost⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    let hr := respects hc
    let x := start site b named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    satisfies C hr (flatFinish named83) ∧
    paid C hr x serveThenSettle89 (afterService89 named83) ∧
    ∃ (extra : Offer) (s : Room),
      let w := serveThenSettle89.append extra
      paid C hr x w s ∧ s.1 = (afterService89 named83).1 ∧
      signAt s 0 = (false,false) ∧ signAt s 1 = (false,false) ∧
      certificate C hr x w s := by
  intro hr x
  obtain ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,e,l,r,_⟩ := Seeker.Certain316.named C hc b
  exact ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,e,l,r,exampleOn hc p l r⟩

end Seeker.Result320
