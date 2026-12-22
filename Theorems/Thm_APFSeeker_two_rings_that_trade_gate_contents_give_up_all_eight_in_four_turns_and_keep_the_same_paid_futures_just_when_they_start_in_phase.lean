/-
name: APFSeeker_two_rings_that_trade_gate_contents_give_up_all_eight_in_four_turns_and_keep_the_same_paid_futures_just_when_they_start_in_phase
title: Two rings that trade gate contents give up all eight in four turns and keep the same paid futures just when they start in phase
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 344 of the packet 350 to 353 (251 sources), Closet seeker/344/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 1. A settled forward quarter turn of a ring is one fixed renaming of its eight gates, and no other fixed renaming gives it at every phase. It does
    not commute with a single update.
 2. A fixed wire takes two gates of each ring from the other ring. After four uses each gate holds what the other ring had at that place, and after eight
    its own again. This holds for any contents.
 3. On two held rings that start in phase, each use gives each ring its own knock and the same whole paid future, on the original trial. For this
    wire the whole return asks for equal phases, and only that.
 4. The incoming contents can be made different in form from all that were there, without a change of any value.
 Sources, in order: Orbit344, Mesh344, Wire344, Swap344, Routes344, History344, Form344, Result344, Batch344.
note: Said of the original two-ring occupant and its alignment (actualJointTwo, alignTwo), or of the finite inputs named. Rows 4020 and 4021 have what that occupant does not meet; so these stand as calculations on it. That the counted joint must do such a test is not claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S344_TheKnockAsARenamingOfGatesAndTheWireThatTradesThem
import Definitions.Def_APFSeeker_S343_TheUpdatesARingNeedsBetweenTwoSettledAnswers_part_1
import Theorems.Thm_APFSeeker_the_first_change_a_ring_shows_is_forward_and_a_joint_whose_first_settled_answer_is_backward_has_already_shown_the_forward_one_part_1
import Definitions.Def_APFSeeker_S331_TheTwoLinksThatSampleTheSourceAsItStands_part_1
import Theorems.Thm_APFSeeker_one_crossing_at_a_settled_modulator_is_one_forward_quarter_turn_and_one_fixed_wire_gives_it_to_both_rings_from_either_side
import Theorems.Thm_APFSeeker_a_receiver_that_keeps_all_eight_raw_joints_passes_the_full_service_and_every_renewal_and_the_old_copy_keeps_at_most_four_of_them
import Definitions.Def_APFSeeker_S339_TheMovesOfTheAnswerThatCarryATurnOfEachMember
import Definitions.Def_APFSeeker_S319_TheWiresThatWriteTheProductOrTheConjugateBeforeTheCopyAndTheRenewedService
import Definitions.Def_APFSib_TheRenamingOfE4sEightMarksThatExchangesItsTwoHalves
import Theorems.Thm_APFOccupant_the_raw_joint_of_two_ways_folds_onto_the_paper_6_joint_the_raw_pair_to_the_pair_both_knocks_to_its_quarter_turn_the_factor_of_two_kept_and_sibs_steps_on_it
import Theorems.Thm_APFPaper5_K1_the_two_ends_of_a_mark_make_the_wave_and_the_modulator_turns_a_quarter_for_each_crossing_of_its_input
import Theorems.Thm_APFSeeker_a_detectable_simultaneous_turn_and_any_loss_force_both_the_product_and_the_shared_turn
import Theorems.Thm_APFSeeker_a_loss_and_two_surviving_distinctions_force_the_product_even_for_arbitrary_answers
import Theorems.Thm_APFSeeker_each_step_of_the_mark_meeting_preserves_the_carried_task_and_the_complete_three_key_bill
import Theorems.Thm_APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading
import Theorems.Thm_APFSeeker_the_eight_paid_histories_obey_the_knock_condition_for_every_choice_of_the_last_wire

set_option autoImplicit false

namespace Seeker.Actual335
end Seeker.Actual335
namespace Astra.Apparatus316
end Astra.Apparatus316
namespace Astra.RecordRefinement316
end Astra.RecordRefinement316
namespace Seeker.Clock341
end Seeker.Clock341
namespace Seeker.Contact326
end Seeker.Contact326
namespace Seeker.Cycle326
end Seeker.Cycle326
namespace Seeker.Flag321
end Seeker.Flag321
namespace Seeker.History344
end Seeker.History344
namespace Seeker.Mesh344
end Seeker.Mesh344
namespace Seeker.Moments340
end Seeker.Moments340
namespace Seeker.Motion330
end Seeker.Motion330
namespace Seeker.Moves339
end Seeker.Moves339
namespace Seeker.Native331
end Seeker.Native331
namespace Seeker.Orbit344
end Seeker.Orbit344
namespace Seeker.Pair339
end Seeker.Pair339
namespace Seeker.Cancel321
end Seeker.Cancel321
namespace Seeker.Duty321
end Seeker.Duty321
namespace Seeker.Effects321
end Seeker.Effects321
namespace Seeker.Other319
end Seeker.Other319
namespace Seeker.Pack320
end Seeker.Pack320
namespace Seeker.Serial319
end Seeker.Serial319
namespace Seeker.Trial320
end Seeker.Trial320
namespace Seeker.Spread340
end Seeker.Spread340
namespace Seeker.Swap344
end Seeker.Swap344
namespace Seeker.Whole335
end Seeker.Whole335
namespace Seeker.Wire344
end Seeker.Wire344

namespace Seeker.Orbit344
open Seeker.Cancel321
open Seeker.Effects321 Seeker.Duty321
open Seeker.Trial320
open Seeker.Other319 (mirror lead)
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
open Cycle326 Contact326 Whole335 Actual335
open Pair339 Moves339 Flag321
open Moments340 Spread340 Clock341
open APFPaper5.K1
open Motion330 (Raw seen)
open Interface149 (Phase eight)
open SideAndRing (knock)

theorem half (i : Fin 8) : src (src i) = APFSib.TwoModulators.halfTurnRenaming i := by
  fin_cases i <;> rfl

theorem period (i : Fin 8) : src (src (src (src i))) = i := by
  fin_cases i <;> rfl

/-- The full eight gate readings of a settled knock agree with the routing. -/
theorem shift (r : Raw) (d : held r) : knock r = route r := by
  obtain ⟨p,rfl⟩ := Motion330.state _ d
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases p <;> fin_cases i <;> rfl

theorem separate (i j : Fin 8) (e : ∀ p : Phase, eight p i = eight p j) : i = j := by
  have a := e 0
  have b := e 1
  have c := e 2
  have d := e 3
  clear e
  revert a b c d
  fin_cases i <;> fin_cases j <;> decide

/-- No second fixed source map on the eight roles gives these readings. -/
theorem unique (f : Fin 8 → Fin 8)
    (h : ∀ r : Raw, held r → ∀ i, (knock r).2 i = r.2 (f i)) : f = src := by
  funext i
  apply separate
  intro p
  have g := h (Pulse330.ring p) (Interface149.eightHeld p) i
  rw [shift (Pulse330.ring p) (Interface149.eightHeld p)] at g
  exact g.symm

theorem threeDrawn (r : Raw) (d : held r) : weight r = 3 := by
  obtain ⟨p,rfl⟩ := Motion330.state _ d
  fin_cases p <;> decide

/-- The quarter route does not commute with the next internal update.
    Even the number of drawn gates varies during an ordinary knock. -/
theorem cut :
    weight (Motion330.go (Pulse330.ring 0) true) = 2 ∧
    weight (Motion330.go (Pulse330.ring 1) true) = 4 ∧
    Motion330.go (route (Pulse330.ring 0)) true ≠
      route (Motion330.go (Pulse330.ring 0) true) := by
  refine ⟨by decide,by decide,?_⟩
  intro e
  have g := congrArg weight e
  revert g
  decide

end Seeker.Orbit344

namespace Seeker.Mesh344
open Seeker.Cancel321
open Seeker.Effects321 Seeker.Duty321
open Seeker.Trial320
open Seeker.Other319 (mirror lead)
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
open Cycle326 Contact326 Whole335 Actual335
open Pair339 Moves339 Flag321
open Moments340 Spread340 Clock341
open APFPaper5.K1
open Motion330 (Raw seen)
open Interface149 (Phase eight)
open SideAndRing (knock)
open Orbit344
variable {I : Type}

theorem allCorners : (∀ i j, corner i = corner j → i = j) ∧
    (∀ a b c, ∃ i, corner i = (a,b,c)) := by decide

theorem quarter (i : Fin 8) :
    corner (src i) = ((corner i).2.1,!(corner i).1,(corner i).2.2) := by
  fin_cases i <;> rfl

theorem conserved (P : Fin 8 → Equiv.Perm I) : Function.Bijective (feeder P) := by
  have si : Function.Injective src :=
    (show Function.LeftInverse (fun i => src (src (src i))) src from period).injective
  constructor
  · rintro ⟨a,i⟩ ⟨b,j⟩ h
    have e : i = j := si (congrArg Prod.snd h)
    subst j
    exact Prod.ext ((P i).injective (congrArg Prod.fst h)) rfl
  · rintro ⟨a,i⟩
    let j := src (src (src i))
    exact ⟨⟨(P j).symm a,j⟩,Prod.ext ((P j).apply_symm_apply _) (period i)⟩

theorem compatible (P : Fin 8 → Equiv.Perm I) (p : I → Raw) (a : I) (h : held (p a)) :
    bank P p a = knock (p a) ↔ ∀ i, (p (P i a)).2 (src i) = (p a).2 (src i) := by
  rw [shift _ h]
  exact ⟨fun e i => congrFun (congrArg Prod.snd e) i,fun d => Prod.ext rfl (funext d)⟩

end Seeker.Mesh344

namespace Seeker.Wire344
open Seeker.Cancel321
open Seeker.Effects321 Seeker.Duty321
open Seeker.Trial320
open Seeker.Other319 (mirror lead)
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
open Cycle326 Contact326 Whole335 Actual335
open Pair339 Moves339 Flag321
open Moments340 Spread340 Clock341
open APFPaper5.K1
open Motion330 (Raw seen)
open Interface149 (Phase eight)
open SideAndRing (knock)
open Native331
open Return304 (push instruction oneWire runOne)
open APFMark.Inside (a_listed_cell_drawn_is_that_cell)

theorem runs (s : Room) : runWith send s (next s) := by
  refine ⟨runOne _ _,?_,rfl,funext (a_listed_cell_drawn_is_that_cell twoModulators.dims s.2)⟩
  change keptFrag gTwo gTwo gTwo (oneWire wire) ∪ ∅ ⊆ _
  rw [Finset.union_empty]
  exact Dispatch.wireCost _

/-- No argument about Boolean values or labels enters this equality. -/
theorem raw (s : Room) (j : Fin 18) (a : j ≠ 0) (b : j ≠ 9) :
    (next s).2.2 j = s.2.2 (address j) := by
  fin_cases j <;> first | rfl | contradiction

theorem transfer (s : Room) (b : Bool) (i : Fin 8) :
    atGate (next s) b i = s.2.2 (address (index b i)) := by
  cases b <;> fin_cases i <;> rfl

theorem bijective : Function.Bijective address := by
  have undo (i : Fin 18) : address^[8] i = i := by fin_cases i <;> rfl
  have r : Function.LeftInverse (address^[7]) address := fun i => undo i
  have l : Function.RightInverse (address^[7]) address := fun i =>
    (Function.iterate_succ_apply' address 7 i).symm.trans (undo i)
  exact ⟨r.injective,l.surjective⟩

end Seeker.Wire344

namespace Seeker.Swap344
open Seeker.Cancel321
open Seeker.Effects321 Seeker.Duty321
open Seeker.Trial320
open Seeker.Other319 (mirror lead)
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
open Cycle326 Contact326 Whole335 Actual335
open Pair339 Moves339 Flag321
open Moments340 Spread340 Clock341
open APFPaper5.K1
open Motion330 (Raw seen)
open Interface149 (Phase eight)
open SideAndRing (knock)
open Native331 Mesh344

theorem action (s : Room) (k : Fin 2) :
    readAt (Wire344.next s) k = bank links (readAt s) k := by
  fin_cases k <;> refine Prod.ext rfl (funext fun i => ?_) <;> fin_cases i <;> rfl

theorem agree {r t : Raw} (h : held r) (g : held t) (e : seen r = seen t) : r = t := by
  obtain ⟨i,rfl⟩ := Motion330.state _ h
  obtain ⟨j,rfl⟩ := Motion330.state _ g
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert e; decide)

theorem aligned (p : paid C hr x w s) (h : signAt s 0 = signAt s 1) : synced s :=
  agree (p.2.2.1.2.2 0) (p.2.2.1.2.2 1) h

theorem advance (p : paid C hr x w s) (g : synced s) (k : Fin 2) :
    readAt (Wire344.next s) k = knock (readAt s k) := by
  have a (i j : Fin 2) : readAt s i = readAt s j := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact g | exact Eq.symm g
  rw [action]
  apply (compatible _ _ _ (p.2.2.1.2.2 k)).2
  intro i
  exact congrFun (congrArg Prod.snd (a _ _)) _

theorem hop (p : paid C hr x w s) (g : synced s) :
    paid C hr x (w.append Wire344.send) (Wire344.next s) ∧ synced (Wire344.next s) ∧
    (Wire344.next s).1 = s.1 ∧ patternOf (Wire344.next s) = Pair339.both (patternOf s) ∧
    ∀ i, remaining C x (w.append Wire344.send) = remaining C x (w.append (Flow342.give i)) := by
  have eq (i : Fin 2) : rings (Wire344.next s) = rings (Flow342.reached i s) :=
    (show rings (Wire344.next s) = (knock (rings s).1,knock (rings s).2) from
      Prod.ext (advance p g 0) (advance p g 1)).trans (Flow342.receive p i).2.2.1.symm
  have h := Paid342.responds p 0
  have n := Wire344.runs s
  have q := Paid342.close p n (by rw [eq 0]; exact h.1.2.2.1.2.2 0)
    (by rw [eq 0]; exact h.1.2.2.1.2.2 1)
  have same (i : Fin 2) : patternOf (Wire344.next s) = patternOf (Flow342.reached i s) :=
    congrArg (fun z : Cycle331.Rings => (Cross342.bits z.1.2,Cross342.bits z.2.2)) (eq i)
  refine ⟨q,(advance p g 0).trans ((congrArg knock g).trans (advance p g 1).symm),
    n.2.2.1,(same 0).trans h.2.2,?_⟩
  intro i
  obtain ⟨r,k,_⟩ := Paid342.responds p i
  exact (Held320.samePattern q r (n.2.2.1.trans k.symm) (same i)).2.1

end Seeker.Swap344

namespace Seeker.Routes344
open Seeker.Cancel321
open Seeker.Effects321 Seeker.Duty321
open Seeker.Trial320
open Seeker.Other319 (mirror lead)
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
open Cycle326 Contact326 Whole335 Actual335
open Pair339 Moves339 Flag321
open Moments340 Spread340 Clock341
open APFPaper5.K1
open Motion330 (Raw seen)
open Interface149 (Phase eight)
open SideAndRing (knock)
open Wire344 (atGate address index)

theorem follow (s : Room) (n : ℕ) (j : Fin 18) (a : j ≠ 0) (b : j ≠ 9) :
    (Wire344.next^[n] s).2.2 j = s.2.2 (address^[n] j) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Wire344.raw _ j a b,Function.iterate_succ_apply address]
    exact ih _ (fun e => a (Wire344.bijective.1 (e.trans (show 0 = address 0 from rfl))))
      (fun e => b (Wire344.bijective.1 (e.trans (show 9 = address 9 from rfl))))

theorem nonpin (b : Bool) (i : Fin 8) : index b i ≠ 0 ∧ index b i ≠ 9 := by
  cases b <;> fin_cases i <;> decide

theorem four (s : Room) (b : Bool) (i : Fin 8) :
    atGate (Wire344.next^[4] s) b i = atGate s (!b) i := by
  unfold atGate
  rw [follow _ _ _ (nonpin b i).1 (nonpin b i).2]
  cases b <;> fin_cases i <;> rfl

theorem eightBack (s : Room) (b : Bool) (i : Fin 8) :
    atGate (Wire344.next^[8] s) b i = atGate s b i := by
  rw [show 8 = 4 + 4 from rfl,Function.iterate_add_apply,four,four,Bool.not_not]

end Seeker.Routes344

namespace Seeker.History344
open Seeker.Cancel321
open Seeker.Effects321 Seeker.Duty321
open Seeker.Trial320
open Seeker.Other319 (mirror lead)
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
open Cycle326 Contact326 Whole335 Actual335
open Pair339 Moves339 Flag321
open Moments340 Spread340 Clock341
open APFPaper5.K1
open Motion330 (Raw seen)
open Interface149 (Phase eight)
open SideAndRing (knock)
open Swap344
open Wire344 (send)

theorem series (p : paid C hr x w s) (g : synced s) (n : ℕ) :
    paid C hr x (path w n) (Wire344.next^[n] s) ∧ synced (Wire344.next^[n] s) ∧
    (Wire344.next^[n] s).1 = s.1 ∧ patternOf (Wire344.next^[n] s) = Pair339.both^[n] (patternOf s) := by
  induction n with
  | zero => exact ⟨p,g,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,b,c,d⟩ := ih
    obtain ⟨u,v,k,h,_⟩ := hop a b
    rw [path,Function.iterate_succ_apply',Function.iterate_succ_apply' Pair339.both]
    exact ⟨u,v,k.trans c,h.trans (congrArg Pair339.both d)⟩

theorem flipped (s : Room) : patternOf (Wire344.next^[4] s) = (patternOf s).swap := by
  have f := Routes344.four s
  exact Prod.ext (Prod.ext (congrArg value (f false 3)) (congrArg value (f false 7)))
    (Prod.ext (congrArg value (f true 3)) (congrArg value (f true 7)))

/-- For this particular word, exact preservation through full turnover
    tests agreement. The reverse implication needs no assumption of synchrony. -/
theorem criterion (p : paid C hr x w s) :
    (paid C hr x (path w 4) (Wire344.next^[4] s) ∧ remaining C x (path w 4) = remaining C x w)
      ↔ synced s := by
  constructor
  · rintro ⟨q,e⟩
    have h := (Held320.recoverPattern q p e).symm.trans (flipped s)
    exact aligned p (congrArg Prod.fst h)
  · intro g
    obtain ⟨q,_,k,h⟩ := series p g 4
    have r : Pair339.both^[4] (patternOf s) = patternOf s :=
      Prod.ext (Rigidity342.period _) (Rigidity342.period _)
    exact ⟨q,(Held320.samePattern q p k (h.trans r)).2.1⟩

end Seeker.History344

namespace Seeker.Form344
open Seeker.Cancel321
open Seeker.Effects321 Seeker.Duty321
open Seeker.Trial320
open Seeker.Other319 (mirror lead)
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
open Cycle326 Contact326 Whole335 Actual335
open Pair339 Moves339 Flag321
open Moments340 Spread340 Clock341
open APFPaper5.K1
open Motion330 (Raw seen)
open Interface149 (Phase eight)
open SideAndRing (knock)
open Native331
open Wire344 (atGate)
open Return304 (push instruction oneWire runOne)
open APFMark.Inside (a_listed_cell_drawn_is_that_cell)

theorem distinct (f : Form) : Form.cross (Form.cross f) ≠ f := by
  intro e
  have h := congrArg sizeOf e
  simp at h
  omega

theorem preparation (s : Room) : runWith label s (alter s) ∧ rings (alter s) = rings s ∧
    atGate (alter s) false 0 = Form.cross (Form.cross (atGate s false 0)) ∧
    atGate (alter s) true 0 = atGate s true 0 := by
  refine ⟨⟨runOne _ _,?_,rfl,funext (a_listed_cell_drawn_is_that_cell twoModulators.dims s.2)⟩,
    ?_,rfl,rfl⟩
  · change keptFrag gTwo gTwo gTwo (oneWire (wrap 1)) ∪ ∅ ⊆ _
    rw [Finset.union_empty]
    exact Dispatch.wireCost _
  · refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (Prod.ext rfl (funext fun i => ?_))
    · fin_cases i <;> first | rfl | exact Bool.not_not _
    · fin_cases i <;> rfl

theorem different (p : paid C hr x w s) :
    ∃ (v : Offer) (t : Room), paid C hr x v t ∧ t.1 = s.1 ∧ patternOf t = patternOf s ∧
      remaining C x v = remaining C x w ∧ atGate t false 0 ≠ atGate t true 0 ∧
      (v = w ∨ v = w.append label) := by
  by_cases eq : atGate s false 0 = atGate s true 0
  · obtain ⟨m,r,f,g⟩ := preparation s
    have q := Paid342.close p m (by rw [r];exact p.2.2.1.2.2 0) (by rw [r];exact p.2.2.1.2.2 1)
    have h : patternOf (alter s) = patternOf s :=
      congrArg (fun z : Cycle331.Rings => (Cross342.bits z.1.2,Cross342.bits z.2.2)) r
    refine ⟨_,_,q,m.2.2.1,h,(Held320.samePattern q p m.2.2.1 h).2.1,?_,Or.inr rfl⟩
    rw [f,g,eq]
    exact distinct _
  · exact ⟨_,_,p,rfl,rfl,rfl,eq,Or.inl rfl⟩

end Seeker.Form344

namespace Seeker.Result344
open Seeker.Cancel321
open Seeker.Effects321 Seeker.Duty321
open Seeker.Trial320
open Seeker.Other319 (mirror lead)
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
open Cycle326 Contact326 Whole335 Actual335
open Pair339 Moves339 Flag321
open Moments340 Spread340 Clock341
open APFPaper5.K1
open Motion330 (Raw seen)
open Interface149 (Phase eight)
open SideAndRing (knock)
open Swap344 History344
open Wire344 (atGate send)

theorem execute (p : paid C hr x w s) (l : signAt s 0 = signAt s 1) :
    trial C hr x w s := by
  obtain ⟨v,t,q,h,d,k,ne,choice⟩ := Form344.different p
  have sync : synced t := aligned q ((congrArg Prod.fst d).trans (l.trans (congrArg Prod.snd d).symm))
  refine ⟨v,t,choice,q,h,k,ne,?_,fun b i => ⟨Routes344.four _ _ _,Routes344.eightBack _ _ _⟩,
    ?_,((criterion q).2 sync).2.trans k⟩
  · intro n
    obtain ⟨a,b,c,e⟩ := series q sync n
    exact ⟨a,c,e.trans (congrArg (Pair339.both^[n]) d),advance a b,(hop a b).2.2.2.2⟩
  · intro y
    have e := Routes344.four t false 0
    rw [y] at e
    exact ne e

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
      trial C hr x w s := by
  intro hr x
  obtain ⟨a,d,g,t,wr,cl,keep,task,first,extra,s,p,e,l,r,_⟩ := Result342.named C hc b
  exact ⟨a,d,g,t,wr,cl,keep,task,first,extra,s,p,e,l,r,execute p (l.trans r.symm)⟩

end Seeker.Result344

namespace Seeker.Batch344
open Seeker.Cancel321
open Seeker.Effects321 Seeker.Duty321
open Seeker.Trial320
open Seeker.Other319 (mirror lead)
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
open Cycle326 Contact326 Whole335 Actual335
open Pair339 Moves339 Flag321
open Moments340 Spread340 Clock341
open APFPaper5.K1
open Motion330 (Raw seen)
open Interface149 (Phase eight)
open SideAndRing (knock)
open Native331 Swap344 History344
open Wire344 (atGate)
open Return304 (push instruction oneWire runOne)
open APFMark.Inside (a_listed_cell_drawn_is_that_cell)

theorem prepare (s : Room) : runWith mark s (markedRoom s) ∧ rings (markedRoom s) = rings s := by
  refine ⟨⟨runOne _ _,?_,rfl,funext (a_listed_cell_drawn_is_that_cell twoModulators.dims s.2)⟩,?_⟩
  · change keptFrag gTwo gTwo gTwo (oneWire sleeve) ∪ ∅ ⊆ _
    rw [Finset.union_empty]
    exact Dispatch.wireCost _
  · refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (Prod.ext rfl (funext fun i => ?_))
    · fin_cases i <;> exact Bool.not_not _
    · fin_cases i <;> rfl

theorem disjoint (s : Room) (i j : Fin 8) :
    atGate (markedRoom s) false i ≠ atGate (markedRoom s) true j := by
  have a : atGate (markedRoom s) false i = Form.cross (Form.cross (atGate s false i)) := by
    fin_cases i <;> rfl
  have b : atGate (markedRoom s) true j = Form.beside .blank (atGate s true j) := by
    fin_cases j <;> rfl
  rw [a,b]
  intro e
  cases e

theorem changed (s : Room) (b : Bool) (i j : Fin 8) :
    atGate (Wire344.next^[4] (markedRoom s)) b i ≠ atGate (markedRoom s) b j := by
  rw [Routes344.four]
  cases b
  · exact (disjoint s j i).symm
  · exact disjoint s i j

theorem allGates (p : paid C hr x w s) (l : signAt s 0 = signAt s 1) :
    full C hr x w s := by
  obtain ⟨m,r⟩ := prepare s
  have q := Paid342.close p m (by rw [r];exact p.2.2.1.2.2 0) (by rw [r];exact p.2.2.1.2.2 1)
  have d : patternOf (markedRoom s) = patternOf s :=
    congrArg (fun z : Cycle331.Rings => (Cross342.bits z.1.2,Cross342.bits z.2.2)) r
  have g := aligned q ((congrArg Prod.fst d).trans (l.trans (congrArg Prod.snd d).symm))
  have k := (Held320.samePattern q p m.2.2.1 d).2.1
  refine ⟨q,m.2.2.1,r,k,?_,fun b i => ⟨Routes344.four _ _ _,changed s b i,Routes344.eightBack _ _ _⟩,
    ((criterion q).2 g).2.trans k⟩
  intro n
  obtain ⟨a,h,c,e⟩ := series q g n
  exact ⟨a,c.trans m.2.2.1,e.trans (congrArg (Pair339.both^[n]) d),(hop a h).2.2.2.2⟩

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
      full C hr x w s := by
  intro hr x
  obtain ⟨a,d,g,t,wr,cl,keep,task,first,extra,s,p,e,l,r,_⟩ := Result342.named C hc b
  exact ⟨a,d,g,t,wr,cl,keep,task,first,extra,s,p,e,l,r,allGates p (l.trans r.symm)⟩

end Seeker.Batch344
