/-
name: APFSeeker_which_of_four_fixed_references_cancels_the_held_pair_fixes_the_shared_turn_for_a_receiver_that_answers_by_one_held_pair
title: Which of four fixed references cancels the held pair fixes the shared turn, for a receiver that answers by one held pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 321 of the packet 350 to 353 (251 sources), Closet seeker/321/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 1. Compared with four fixed references, a held pair cancels against just one. Which one it is settles the reading of every valid effect on the
    pair, and four paid cell tests recover it on the original trial.
 2. If the joint answers only by such effects on one held pair, whatever pair each input is given, then a turn of either member gives one answer,
    and a turn of both gives the answer of a half turn of one, which is not the starting one.
 3. This holds of the panel before any final answer is written, and of all paid futures after.
 4. Extra marks passed through the panel can still be read by paid tests.
 Sources, in order: Cancel321, Flag321, Decode321, Fifth321, Duty321, Effects321, Selection321, Result321, Turn321, Panel321.
note: Said of the original two-ring occupant and its alignment (actualJointTwo, alignTwo), or of the finite inputs named. Rows 4020 and 4021 have what that occupant does not meet; so these stand as calculations on it. That the counted joint must do such a test is not claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S321_TheFourReferencesTheCancellationPanelAndTheAnswersOfOneHeldPair
import Theorems.Thm_APFSeeker_a_receiver_that_keeps_all_eight_raw_joints_passes_the_full_service_and_every_renewal_and_the_old_copy_keeps_at_most_four_of_them
import Theorems.Thm_APFSeeker_one_fixed_wire_before_the_copy_keeps_the_product_through_it_and_another_that_keeps_the_conjugate_passes_the_same_three_endings_and_every_renewal
import Definitions.Def_APFSeeker_S316_ThreeEndingsOfAFixedFamilyAndTheExchangeAndCopyThatMergesTwoOfThem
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
namespace Seeker.Cancel321
end Seeker.Cancel321
namespace Seeker.Duty321
end Seeker.Duty321
namespace Seeker.Effects321
end Seeker.Effects321
namespace Seeker.Fifth321
end Seeker.Fifth321
namespace Seeker.Flag321
end Seeker.Flag321
namespace Seeker.Other319
end Seeker.Other319
namespace Seeker.Pack320
end Seeker.Pack320
namespace Seeker.Serial319
end Seeker.Serial319
namespace Seeker.Trial320
end Seeker.Trial320
namespace Seeker.Turn321
end Seeker.Turn321

namespace Seeker.Cancel321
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

theorem unique (p : Pattern) (k : Signs) : hit p k = true ↔ quiet p = k := by
  rcases p with ⟨⟨a,b⟩,c,d⟩
  rcases k with ⟨e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem cancel (p : Pattern) (k : Signs) :
    quiet p = k ↔ component k * component p.2 - component base * component p.1 = 0 := by
  rw [← unique,hit,differs,Bool.not_eq_true',decide_eq_false_iff_not,not_ne_iff,sub_eq_zero]

theorem reversed (s : Room) : patternOf (mirror s) = reverseRight (patternOf s) := by
  have a : signAt (mirror s) 0 = signAt s 0 := by unfold signAt; rw [(Other319.layoutOther s).1]
  have b : signAt (mirror s) 1 = (signAt s 1).swap := by
    change ((context89 (mirror s).2 1).2 3,(context89 (mirror s).2 1).2 7) = _
    rw [(Other319.layoutOther s).2]
    generalize signAt s 1 = u
    rcases u with ⟨a,b⟩
    cases a <;> cases b <;> rfl
  exact Prod.ext a b

theorem decodeZero (p : Pattern) :
    decode (quiet (reverseRight p)) = productReading (array p) := by
  rcases p with ⟨⟨a,b⟩,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem product (s : Room) : quiet (patternOf (mirror s)) = code s := by
  apply Keep233.injective
  rw [reversed,decodeZero,originalArray]
  exact (correct s).symm

theorem opposite (s : Room) : quiet (patternOf s) = code (mirror s) := by
  apply Keep233.injective
  rw [correct,reading,← originalArray,reversed,← decodeZero]
  rfl

theorem allQuestions (p q : Pattern) :
    (∀ a : Pattern, differs a p = differs a q) ↔ quiet p = quiet q := by
  constructor
  · intro e
    apply (unique p _).mp
    unfold hit
    rw [e]
    exact (unique q _).mpr rfl
  intro e a
  have agree (v u : Pattern) : differs v u = false ↔ quiet v = quiet u := by
    rcases v with ⟨⟨a,b⟩,c,d⟩
    rcases u with ⟨⟨f,g⟩,j,k⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> cases g <;> cases j <;> cases k <;> decide
  exact Bool.eq_iff_iff.mpr (by simp only [← Bool.not_eq_false,agree,e])

end Seeker.Cancel321

namespace Seeker.Flag321
open Seeker.Cancel321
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

theorem active (keep : Bool) (s : Room) (k : Signs) :
    value ((marked keep s).2.2 (place k)) = hit (patternOf s) k := by
  change bitAt s ((panel keep).2 (place k)) = _
  have f : (place k).val < 4 := by rcases k with ⟨a,b⟩; cases a <;> cases b <;> decide
  have g : reference (place k) = k := by rcases k with ⟨a,b⟩; cases a <;> cases b <;> decide
  simp only [panel,if_pos f,g]
  change (!bitAt s (Odds313.question (k,base))) = _
  rw [Odds313.reads]
  rfl

theorem liveMark (p : paid C hr x w s) (keep : Bool) :
    Persistence307.paid C hr x (setting keep w) (marked keep s) :=
  applyWire (Meet317.weaken p) (panel keep) (fun _ => rfl)

theorem fired (keep : Bool) (s : Room) (k : Signs) (z : Room) :
    Executes step (readFlag k) (marked keep s) z ↔
      quiet (patternOf s) = k ∧ z = marked keep s := by
  unfold readFlag
  rw [Cells151.readIff]
  change (value ((marked keep s).2.2 (place k)) = true ∧ _) ↔ _
  rw [active,Cancel321.unique]

theorem readPaid (p : paid C hr x w s) (keep : Bool) (k : Signs) :
    Persistence307.paid C hr x ((setting keep w).append (readFlag k)) (marked keep s) ↔
      component k * component (patternOf s).2 - component base * component (patternOf s).1 = 0 := by
  rw [← Cancel321.cancel]
  have a := liveMark p keep
  constructor
  · intro h
    obtain ⟨⟨u,h2⟩,_⟩ := (a.2.2.2.2.2 (readFlag k)).mp h.2.1
    exact ((fired keep s k u).mp h2).1
  intro e
  exact attach a (readFlag k) (marked keep s).2 ((fired keep s k _).mpr ⟨e,rfl⟩)
    (fun _ => rfl) (Cells151.cost (.inr (place k)))

theorem liveIff (p : paid C hr x w s) (keep : Bool) (k : Signs) :
    remaining C x (setting keep w) ⟨gTwo,readFlag k⟩ ↔ quiet (patternOf s) = k := by
  constructor
  · intro h
    obtain ⟨⟨z,r⟩,_⟩ := ((liveMark p keep).2.2.2.2.2 (readFlag k)).mp h
    exact ((fired keep s k z).mp r).1
  · intro h
    exact ((readPaid p keep k).mpr ((Cancel321.cancel _ _).mp h)).2.1

theorem residue (s : Room) : patternOf (marked true s) = patternOf s := rfl

theorem sole (s t : Room) (e : s.1 = t.1) (h : quiet (patternOf s) = quiet (patternOf t)) :
    ReturnTest.agrees (marked false s) (marked false t) := by
  refine ⟨e,fun _ => rfl,?_⟩
  have f (k : Signs) :
      value ((marked false s).2.2 (place k)) = value ((marked false t).2.2 (place k)) := by
    apply Bool.eq_iff_iff.mpr
    rw [active,active,Cancel321.unique,Cancel321.unique,h]
  intro j
  fin_cases j
  · exact f (false,false)
  · exact f (true,false)
  · exact f (false,true)
  · exact f (true,true)
  all_goals rfl

end Seeker.Flag321

namespace Seeker.Decode321
open Seeker.Cancel321
open Seeker.Flag321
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

theorem lookup (s : Room) (keep : Bool) (f : Signs → Bool) :
    bitAt (marked keep s) (choose f) = f (quiet (patternOf s)) := by
  have li (b : Bool) : bitAt (marked keep s) (Keep233.literal b) = b := by cases b <;> rfl
  have a : bitAt (marked keep s) (.var 2) = hit (patternOf s) base := active keep s base
  have b : bitAt (marked keep s) (.var 3) = hit (patternOf s) (true,false) := active keep s (true,false)
  have c : bitAt (marked keep s) (.var 4) = hit (patternOf s) (false,true) := active keep s (false,true)
  simp only [choose,mux,li,a,b,c,quiet]
  cases hit (patternOf s) base <;>
    cases hit (patternOf s) (true,false) <;>
    cases hit (patternOf s) (false,true) <;> rfl

theorem shown (s : Room) (keep : Bool) (j : Fin 18) :
    value ((resultAt keep s).2.2 j) = value ((Serial319.finalRoom s).2.2 j) := by
  refine Eq.trans ?_ (Serial319.displayed s j).symm
  change bitAt (marked keep (mirror s)) (choose (fun k => Serial319.display k j)) = _
  rw [lookup,Cancel321.product]

theorem equivalent (s : Room) (keep : Bool) :
    ReturnTest.agrees (resultAt keep s) (Serial319.finalRoom s) :=
  ⟨rfl,fun _ => rfl,shown s keep⟩

theorem emit (p : paid C hr x w s) (keep : Bool) {u : Offer}
    (c : Persistence307.paid C hr x u (marked keep (mirror s))) :
    paid C hr x (finishWire u) (resultAt keep s) ∧
    remaining C x (finishWire u) = remaining C x (Serial319.complete w) ∧
    ∀ E : Mx 2, chance (resultAt keep s) E = chance (Serial319.finalRoom s) E := by
  have d : Persistence307.paid C hr x (finishWire u) (resultAt keep s) :=
    applyWire c out (fun _ => rfl)
  have a := (Serial319.runComplete p).1
  have eq : context89 (resultAt keep s).2 = context89 (Serial319.finalRoom s).2 := by
    have left (i : Fin 9) :
        value ((firstOf (resultAt keep s).2).2 i) =
          value ((firstOf (Serial319.finalRoom s).2).2 i) := shown s keep ⟨i.val,by omega⟩
    have right (i : Fin 9) :
        value ((secondOf (resultAt keep s).2).2 i) =
          value ((secondOf (Serial319.finalRoom s).2).2 i) := shown s keep ⟨i.val+9,by omega⟩
    funext j
    fin_cases j
    · exact Prod.ext (left 0) (funext fun k => left k.succ)
    · exact Prod.ext (right 0) (funext fun k => right k.succ)
  have h : ∀ j, held (context89 (resultAt keep s).2 j) := by
    rw [eq]
    exact a.2.2.1.2.2
  have f : paid C hr x (finishWire u) (resultAt keep s) :=
    ⟨d.1,d.2.1,⟨d.2.2.1,fun _ => rfl,h⟩,d.2.2.2⟩
  refine ⟨f,(Held320.samePattern f a rfl ?_).2⟩
  unfold patternOf signAt
  rw [eq]

theorem complete (p : paid C hr x w s) (keep : Bool) :
    paid C hr x (run keep w) (resultAt keep s) ∧
    remaining C x (run keep w) = remaining C x (Serial319.complete w) ∧
    ∀ E : Mx 2, chance (resultAt keep s) E = chance (Serial319.finalRoom s) E :=
  emit p keep (liveMark (Other319.enter p) keep)

theorem profileIff (hc : 1 ≤ C) (p : paid C hr x w s) (q : paid C hr y v t)
    (g : s.1 = t.1) (keep : Bool) :
    remaining C x (run keep w) = remaining C y (run keep v) ↔
      productReading (joint s.2) = productReading (joint t.2) := by
  rw [(complete p keep).2.1,(complete q keep).2.1]
  exact Serial319.completeProfile hc p q g

end Seeker.Decode321

namespace Seeker.Fifth321
open Seeker.Cancel321
open Seeker.Flag321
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

theorem afterZero (p : paid C hr x w s) (k : Signs) (e : quiet (patternOf (mirror s)) = k)
    (keep : Bool) :
    let u := (setting keep (w.append lead)).append (readFlag k)
    Persistence307.paid C hr x u (aux keep s) ∧
    paid C hr x (Decode321.finishWire u) (Decode321.resultAt keep s) ∧
    remaining C x (Decode321.finishWire u) = remaining C x (Serial319.complete w) ∧
    ∀ E : Mx 2, chance (Decode321.resultAt keep s) E = chance (Serial319.finalRoom s) E := by
  intro u
  have a := (readPaid (Other319.enter p) keep k).mpr ((Cancel321.cancel _ _).mp e)
  exact ⟨a,Decode321.emit p keep a⟩

theorem commonFlag (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Index)
    (d : i = 0 ∨ i = hiddenStep) :
    quiet (patternOf (mirror (arrived s i))) = base := by
  rw [Cancel321.product]
  apply Keep233.injective
  rw [correct,reading,(inputRuns hc p l r i).2.2]
  rcases d with d|d
  · subst i; decide
  · subst i; rw [← Fifth320.sameProduct]; decide

theorem carriedSign (s : Room) :
    value ((aux true s).2.2 17) = (signAt s 1).1 := by
  have e : patternOf (aux true s) = reverseRight (patternOf s) :=
    (residue _).trans (reversed s)
  exact congrArg (fun p : Pattern => p.2.2) e

theorem tryOld (q : Persistence307.paid C hr x w (aux true s)) :
    (remaining C x w ⟨gTwo,oldBit⟩ ↔ (signAt s 1).1 = true) ∧
    ((signAt s 1).1 = true → Persistence307.paid C hr x (w.append oldBit) (aux true s)) := by
  constructor
  · refine (Close318.test q 17).trans ?_
    exact (congrArg (· = true) (carriedSign s)).to_iff
  intro yes
  have ex : Executes step oldBit (aux true s) (aux true s) :=
    (Cells151.readIff _ _ _).mpr ⟨(carriedSign s).trans yes,rfl⟩
  exact attach q oldBit (aux true s).2 ex (fun _ => rfl) (Cells151.cost _)

theorem residueSurvives (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Index)
    (d : i = 0 ∨ i = hiddenStep) :
    let u := withRead true (lane w s i)
    Persistence307.paid C hr x u (aux true (arrived s i)) ∧
    (remaining C x u ⟨gTwo,oldBit⟩ ↔ i = 0) ∧
    (i = 0 → Persistence307.paid C hr x (u.append oldBit) (aux true (arrived s i))) := by
  intro u
  have q := (afterZero (inputRuns hc p l r i).1 base (commonFlag hc p l r i d) true).1
  have a : (signAt (arrived s i) 1).1 = true ↔ i = 0 := by
    rw [Fifth320.orientation hc p l r]
    rcases d with h|h <;> rw [h] <;> decide
  have h := tryOld (s := arrived s i) q
  exact ⟨q,h.1.trans a,fun e => h.2 (a.mpr e)⟩

theorem agreePaid (p : Persistence307.paid C hr x w s)
    (q : Persistence307.paid C hr x v t) (g : ReturnTest.agrees s t) :
    remaining C x w = remaining C x v := by
  have h : Close318.future C x w v := (withBits p q g.1 g.2.1).mpr (funext g.2.2)
  funext z
  rcases z with ⟨k,u⟩
  exact propext (h u)

theorem lose (p : paid C hr x w s) (q : paid C hr x v t) (g : s.1 = t.1)
    (e : quiet (patternOf (mirror s)) = base) (f : quiet (patternOf (mirror t)) = base) :
    remaining C x (withRead false w) = remaining C x (withRead false v) := by
  have u := (afterZero p base e false).1
  have z := (afterZero q base f false).1
  have h : ReturnTest.agrees (aux false s) (aux false t) :=
    sole (mirror s) (mirror t) g (e.trans f.symm)
  exact agreePaid u z h

theorem withoutResidue (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    remaining C x (withRead false (lane w s 0)) =
      remaining C x (withRead false (lane w s hiddenStep)) := by
  have a := inputRuns hc p l r 0
  have b := inputRuns hc p l r hiddenStep
  exact lose a.1 b.1 (a.2.1.trans b.2.1.symm)
    (commonFlag hc p l r 0 (.inl rfl)) (commonFlag hc p l r hiddenStep (.inr rfl))

end Seeker.Fifth321

namespace Seeker.Duty321
open Seeker.Cancel321
open Seeker.Flag321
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

theorem tests (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (keep : Bool) :
    Duty319.tests C x w s (responding keep C x w s) := by
  have f := Serial319.recovered hc p l r
  have a := (Serial319.original hc p l r .kept).1
  obtain ⟨d,_,_,_,_,_,no,yes,n,q⟩ := Serial319.contrast (f .kept).1 a
  have e (i : Ending) :
      remaining C x (Decode321.run keep (fine w s i)) = remaining C x (fine w s i) :=
    ((Decode321.complete (f i).1 keep).2.1).trans (f i).2.2.2.1
  have k : ¬ remaining C x (Decode321.run keep (fine w s .kept)) Duty319.cellQ := by
    rw [(Decode321.complete (f .kept).1 keep).2.1]
    exact n
  have v : remaining C x (Decode321.run keep (doubleWord (fine w s .kept))) Duty319.cellQ := by
    rw [(Decode321.complete d keep).2.1]
    exact q
  exact ⟨iff_of_false k no,iff_of_true v yes,
    Iff.of_eq (congrFun (e .oneKnock) (Duty319.oldQ s)),
    Iff.of_eq (congrFun (e .threeKnocks) (Duty319.oldQ s))⟩

theorem partition (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (keep : Bool)
    (i j : Index) :
    responding keep C x w s i = responding keep C x w s j ↔
      productReading (point i) = productReading (point j) := by
  have a := inputRuns hc p l r i
  have b := inputRuns hc p l r j
  unfold responding
  rw [Decode321.profileIff hc a.1 b.1 (a.2.1.trans b.2.1.symm),a.2.2,b.2.2]

theorem stable (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (keep : Bool) :
    stableAnswers (responding keep C x w s) := by
  have h (i j : Index) :=
    (partition hc p l r keep i j).trans (products i j)
  intro i j e
  rw [h] at e
  rw [h,h,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  exact ⟨e,e⟩

end Seeker.Duty321

namespace Seeker.Effects321
open Seeker.Cancel321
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

theorem zero (s t : Room) : quiet (patternOf s) = quiet (patternOf t) →
    chance s (screen t) = 0 := by
  intro e
  have h : differs (patternOf t) (patternOf s) = false := by
    rw [(allQuestions _ _).mpr e (patternOf t)]
    simp [differs,mul_comm]
  rw [differs,decide_eq_false_iff_not,not_ne_iff] at h
  rw [determinant,h,sub_self,zero_div,map_zero]

theorem full (hc : 1 ≤ C) (p : paid C hr x w s) (t : Room) :
    equalEffects s t ↔ quiet (patternOf s) = quiet (patternOf t) := by
  constructor
  · intro e
    have u (r : Room) : differs (patternOf r) (patternOf s) = differs (patternOf r) (patternOf t) := by
      apply Bool.eq_iff_iff.mpr
      rw [← Odds313.lit,← Odds313.lit,e (screen r) (flipValid (rayData (received r)).2.2.1)]
    have z : differs (patternOf t) (patternOf s) = false := by
      rw [u t]
      simp [differs,mul_comm]
    have eq (a b : Pattern) : differs a b = false → quiet b = quiet a := by
      have u (a : Pattern) : component a.2 ≠ 0 := by
        rcases a with ⟨_,j,k⟩
        change component (j,k) ≠ 0
        cases j <;> cases k <;> decide
      intro d
      rw [differs,decide_eq_false_iff_not,not_ne_iff] at d
      apply (Cancel321.cancel _ _).mpr
      have f := (Cancel321.cancel a (quiet a)).mp rfl
      rw [sub_eq_zero] at f ⊢
      apply mul_right_cancel₀ (u a)
      calc
        _ = component (quiet a) * component a.2 * component b.2 := by ac_rfl
        _ = component base * (component a.1 * component b.2) := by rw [f,mul_assoc]
        _ = _ := by rw [d]; ac_rfl
    exact eq _ _ z
  intro e A h
  exact (Odds313.fixed (by decide) (uniqueReading hc p).1 (received t) (zero s t e) h).trans
    (halved t A)

theorem reversedIff (hc : 1 ≤ C) (p : paid C hr x w s) (t : Room) :
    equalEffects (mirror s) (mirror t) ↔
      productReading (joint s.2) = productReading (joint t.2) := by
  rw [full hc (Other319.enter p),Cancel321.product,Cancel321.product]
  exact codes s t

theorem plainIff (hc : 1 ≤ C) (p : paid C hr x w s) (t : Room) :
    equalEffects s t ↔ reading (mirror s) = reading (mirror t) := by
  rw [full hc p,Cancel321.opposite,Cancel321.opposite]
  exact codes _ _

/-- Any assignment of one held pair to each input. No convention is
    imposed on the map from input arrays to these physical rooms. -/
theorem restricted {V : Type*} (hc : 1 ≤ C)
    {u : Index → Offer} {z : Index → Room} {R : Index → V}
    (runs : ∀ i, paid C hr x (u i) (z i))
    (uses : ∀ i j, equalEffects (z i) (z j) → R i = R j) :
    ¬ Function.Injective R := by
  intro inj
  have f : Function.Injective (fun i => quiet (patternOf (z i))) := by
    intro i j e
    exact inj (uses i j ((full hc (runs i) (z j)).mpr e))
  have bad := Fintype.card_le_of_injective _ f
  norm_num [Index,Signs] at bad

theorem forced (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    {u : Index → Offer} {z : Index → Room} {R : Index → WordFrom Fr gTwo → Prop}
    (runs : ∀ i, paid C hr x (u i) (z i))
    (uses : ∀ i j, equalEffects (z i) (z j) → R i = R j)
    (cal : Duty319.tests C x w s R) (st : stableAnswers R) :
    ∀ i j, R i = R j ↔ productReading (point i) = productReading (point j) :=
  (Duty319.calibrated hc p l r cal st).mpr (restricted hc runs uses)

theorem integer {V : Type*} [AddCommGroup V] [IsAddTorsionFree V] (hc : 1 ≤ C)
    {u : Index → Offer} {z : Index → Room}
    (runs : ∀ i, paid C hr x (u i) (z i))
    (R : JointM →+ V) (st : Loss318.stable R)
    (uses : ∀ i j, equalEffects (z i) (z j) → R (point i) = R (point j))
    (contrast : R (point 0) ≠ R (point togetherStep)) :
    Loss318.exactOn R true ∧ ∀ X, R (knockFirst X) = R (knockSecond X) ∧
      R (knockFirst (knockSecond X)) = -R X := by
  have bad := restricted (R := fun i => R (point i)) hc runs uses
  exact Loss318.derived st (fun h => bad (fun _ _ e => Close318.different (h e)))
    ⟨point 0,fun e => contrast e.symm⟩

end Seeker.Effects321

namespace Seeker.Selection321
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

theorem same (hc : 1 ≤ C) (p : paid C hr x w s) (t : Room)
    (a : joint s.2 = point 0) (b : joint t.2 = point togetherStep) :
    equalEffects s t := by
  apply (plainIff hc p t).mpr
  have eq : conjReading (joint s.2) = conjReading (joint t.2) := by
    rw [a,b]
    decide
  exact (Other319.rotateConjugate s).trans
    ((congrArg Other319.quarter eq).trans (Other319.rotateConjugate t).symm)

theorem rejects (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    {R : Index → WordFrom Fr gTwo → Prop} {z : Index → Room}
    (cal : Duty319.tests C x w s R)
    (e : equalEffects (z 0) (z togetherStep)) : ¬ through z R := by
  intro st
  obtain ⟨_,_,_,_,no,yes,_⟩ := Duty319.controls hc p l r
  have pos := cal.2.1.mpr yes
  rw [← st 0 togetherStep e] at pos
  exact no (cal.1.mp pos)

theorem precise (hc : 1 ≤ C) (p : paid C hr x w s) (t : Room) (i j : Index)
    (a : joint s.2 = point i) (b : joint t.2 = point j) :
    equalEffects (mirror s) (mirror t) ↔ productReading (point i) = productReading (point j) := by
  rw [reversedIff hc p,a,b]

theorem choose (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (keep : Bool) :
    ¬ through (arrived s) (responding keep C x w s) ∧
    through (fun i => mirror (arrived s i)) (responding keep C x w s) := by
  have f := inputRuns hc p l r
  have a := f 0
  have b := f togetherStep
  refine ⟨rejects hc p l r (z := arrived s) (Duty321.tests hc p l r keep)
    (same hc a.1 _ a.2.2 b.2.2),?_⟩
  intro i j e
  exact (Duty321.partition hc p l r keep i j).mpr
    ((precise hc (f i).1 (arrived s j) i j (f i).2.2 (f j).2.2).mp e)

theorem allEight (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i j : Index) :
    equalEffects (mirror (arrived s i)) (mirror (arrived s j)) ↔
      j - i = 0 ∨ j - i = hiddenStep := by
  have f := inputRuns hc p l r
  exact (precise hc (f i).1 (arrived s j) i j (f i).2.2 (f j).2.2).trans (products i j)

end Seeker.Selection321

namespace Seeker.Result321
open Seeker.Cancel321
open Seeker.Flag321 Seeker.Fifth321 Seeker.Effects321 Seeker.Duty321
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

theorem comparison (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    checkPair C hr x w s := by
  have a := residueSurvives hc p l r 0 (.inl rfl)
  have b := residueSurvives hc p l r hiddenStep (.inr rfl)
  have no : hiddenStep ≠ (0 : Index) := by decide
  refine ⟨(Selection321.allEight hc p l r 0 hiddenStep).mpr (.inr (sub_zero _)),
    withoutResidue hc p l r,a.2.2 rfl,fun h => no (b.2.1.mp h),?_⟩
  intro i e k
  have f := commonFlag hc p l r i e
  exact ⟨f,afterZero (inputRuns hc p l r i).1 base f k⟩

theorem applied (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    result C hr x w s := by
  refine ⟨comparison hc p l r,?_⟩
  intro keep
  refine ⟨Duty321.tests hc p l r keep,Duty321.stable hc p l r keep,
    Selection321.choose hc p l r keep,Duty321.partition hc p l r keep,?_⟩
  intro i
  obtain ⟨a,_,eq⟩ := inputRuns hc p l r i
  have b := Other319.enter a
  exact ⟨a,eq,b,liveMark b keep,Decode321.complete a keep⟩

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
      result C hr x w s := by
  intro hr x
  obtain ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,e,l,r,_⟩ := Seeker.Certain316.named C hc b
  exact ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,e,l,r,applied hc p l r⟩

end Seeker.Result321

namespace Seeker.Turn321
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

theorem shifts {V : Type*} {R : Index → V}
    (q : ∀ i j, R i = R j ↔ j - i = 0 ∨ j - i = hiddenStep) :
    shared R := by
  intro i
  refine ⟨(q _ _).mpr ?_,(q _ _).mpr ?_,?_⟩
  · rw [add_sub_add_left_eq_sub]
    decide
  · rw [add_sub_add_left_eq_sub]
    decide
  · intro h
    have e := (q _ _).mp h.symm
    rw [add_sub_cancel_left] at e
    exact (by decide : ¬ (togetherStep = 0 ∨ togetherStep = hiddenStep)) e

/-- No prior choice of complex product, contact order, or injection
    failure is a hypothesis of this implication. -/
theorem viaOnePair (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    {u : Index → Offer} {z : Index → Room} {R : Index → WordFrom Fr gTwo → Prop}
    (runs : ∀ i, paid C hr x (u i) (z i))
    (uses : Selection321.through z R)
    (cal : Duty319.tests C x w s R) (st : stableAnswers R) :
    shared R := by
  have h := Effects321.forced hc p l r runs uses cal st
  exact shifts (fun i j => (h i j).trans (products i j))

theorem measured (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (keep : Bool) :
    shared (responding keep C x w s) :=
  viaOnePair hc p l r (u := fun i => (lane w s i).append lead)
    (z := fun i => mirror (arrived s i)) (fun i => Other319.enter (inputRuns hc p l r i).1)
    (Selection321.choose hc p l r keep).2 (Duty321.tests hc p l r keep) (Duty321.stable hc p l r keep)

/-- The same rule for every valid numerical effect on the contacted
    pair before the cancellation flags or any closing wire. -/
theorem beforeStore (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    shared (fun i => fun A : {A : Mx 2 // valid A} => chance (mirror (arrived s i)) A.val) := by
  apply shifts
  intro i j
  rw [← Selection321.allEight hc p l r]
  constructor
  · intro e A h
    exact congrFun e ⟨A,h⟩
  · intro e
    funext A
    exact e _ A.property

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
      Result321.result C hr x w s ∧
      shared (fun i => fun A : {A : Mx 2 // valid A} => chance (mirror (arrived s i)) A.val) ∧
      ∀ keep, shared (responding keep C x w s) := by
  intro hr x
  obtain ⟨a,d,g,t,wr,cl,k,task,initial,extra,s,p,e,l,r,h⟩ := Result321.named C hc b
  exact ⟨a,d,g,t,wr,cl,k,task,initial,extra,s,p,e,l,r,h,beforeStore hc p l r,measured hc p l r⟩

end Seeker.Turn321

namespace Seeker.Panel321
open Seeker.Cancel321
open Seeker.Flag321 Seeker.Effects321 Seeker.Fifth321 Seeker.Turn321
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

theorem sameFlags (p : paid C hr x w s) (q : paid C hr x v t) (keep : Bool) :
    flags C x w keep = flags C x v keep ↔ quiet (patternOf s) = quiet (patternOf t) := by
  constructor
  · intro e
    have u : flags C x v keep (quiet (patternOf s)) := by
      rw [← e]
      exact (liveIff p keep _).mpr rfl
    exact ((liveIff q keep _).mp u).symm
  intro e
  funext k
  exact propext ((liveIff p keep k).trans ((congrArg (· = k) e).to_iff.trans
    (liveIff q keep k).symm))

theorem exactTests (hc : 1 ≤ C) (p : paid C hr x w s) (q : paid C hr x v t) (keep : Bool) :
    flags C x w keep = flags C x v keep ↔ equalEffects s t :=
  (sameFlags p q keep).trans (full hc p t).symm

theorem allPaid (p : paid C hr x w s) (q : paid C hr x v t) (g : s.1 = t.1) :
    remaining C x (setting false w) = remaining C x (setting false v) ↔
      flags C x w false = flags C x v false := by
  constructor
  · intro e
    funext k
    exact congrFun e ⟨gTwo,readFlag k⟩
  intro d
  exact agreePaid (liveMark p false) (liveMark q false) (sole s t g ((sameFlags p q false).mp d))

/-- After a single contact and panel, before any layout or closing wire. -/
theorem atPanel (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    (∀ keep, shared (fun i => flags C x ((lane w s i).append lead) keep)) ∧
    shared (fun i => remaining C x (setting false ((lane w s i).append lead))) := by
  have a := inputRuns hc p l r
  have q (i : Index) := Other319.enter (a i).1
  have d (keep : Bool) (i j : Index) :=
    (exactTests hc (q i) (q j) keep).trans (Selection321.allEight hc p l r i j)
  refine ⟨fun k => shifts (d k),shifts ?_⟩
  intro i j
  have g : (mirror (arrived s i)).1 = (mirror (arrived s j)).1 :=
    (a i).2.1.trans (a j).2.1.symm
  exact (allPaid (q i) (q j) g).trans (d false i j)

/-- Holding the same numerical information still allows extra paid tests
    when unused marks are passed through. -/
theorem strict (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    let u := (lane w s 0).append lead
    let v := (lane w s hiddenStep).append lead
    flags C x u true = flags C x v true ∧
    remaining C x (withRead true (lane w s 0)) ≠
      remaining C x (withRead true (lane w s hiddenStep)) := by
  intro u v
  have f := inputRuns hc p l r
  have h := Result321.comparison hc p l r
  refine ⟨(exactTests hc (Other319.enter (f 0).1) (Other319.enter (f hiddenStep).1) true).mpr h.1,?_⟩
  intro e
  apply h.2.2.2.1
  rw [← e]
  exact (residueSurvives hc p l r 0 (.inl rfl)).2.1.mpr rfl

end Seeker.Panel321
