/-
name: APFVoid_Meeting_only_the_two_straight_pairs_each_twice_gives_an_answer_that_every_member_changes_when_it_is_reversed_and_still_leaves_the_two_crossed_pairs_unmet
title: Meeting only the two straight pairs, each twice, gives an answer that every member changes when it is reversed, and still leaves the two crossed pairs unmet
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 042, durability, cancellation and how often the members meet on 096 (Closet void/durability-096), 23 December 2026, 15:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. prefixAt, terminal, completes, paid, port: any list of pairs, run to the end.
 2. effect, eachMatters, common, checkFour: the control of the title.
note: So that each member counts does not show that all pairs met. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ARunThroughAListOfPairsToTheEndAndTheTwoStraightPairsTwice
import Theorems.Thm_APFVoid_Any_one_of_the_four_pairs_can_be_met_by_a_guarded_word_that_runs_only_with_the_right_sign_and_leaves_the_four_places_as_they_were
import Definitions.Def_APFVoid_AGuardedMeetingOfOneChosenPairAndARowOfThem

set_option autoImplicit false

noncomputable section

namespace Astra.Diagonal096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W source kept)

open Once096 (live launch)

open JointReading096 (Family finalRoom measured unit)

open Complete096 (input)

open NativeGuard096 (data)

open LineWire096 (tab)

open TwoInputs096 (Phase answer)

open Selected096 (Cut tape contact)

open PassBy096 (move swap)

open JointFlight096 (Slot)

variable (order : FourChecks096.Trace)

theorem prefixAt (a b : Family) (l : FourChecks096.Trace) :
    let s := Selected096.after (live a b) (input a b) l
    let w := (launch a b).append (tape (input a b) l)
    Executes step w source s ∧ charge w=keys ∧ Cut s (input a b) (l.map fun i => contact i (input a b)) := by
  have e := Once096.once a b
  have k := Selected096.holds (s:=live a b) (t:=input a b)
    ⟨e.2.2.1,Written096.drawn a b,e.2.2.2⟩ l
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,e.1,k.1⟩,
    by rw [charge_append,e.2.1,Finset.union_eq_left.mpr k.2.1],k.2.2⟩

theorem terminal (a b : Family) :
    Executes step (present order a b) source (gate order a b) ∧ charge (present order a b)=keys ∧
    (gate order a b).1=(finalRoom (slots order a b)).1 ∧ swap (tab (gate order a b))=input a b ∧
      Line096.stop (tab (gate order a b))=true := by
  have k : Executes step (line order a b) source (stage order a b) ∧ charge (line order a b)=keys ∧
      Cut (stage order a b) (input a b) (slots order a b) := prefixAt _ _ order
  have h := Shield096.literal move (stage order a b)
  have e : tab (gate order a b)=swap (input a b) :=
    (PassBy096.moveOn _ k.2.2.2.1).2.1.trans (congrArg swap k.2.2.2.2)
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,k.1,h.1⟩,
    by rw [present,charge_append,k.2.1,Shield096.free,Finset.union_empty],
    h.2.1.trans k.2.2.1,by rw [e]; rfl,by rw [e]; rfl⟩

theorem completes (a b : Family) : SameStop096.Ends (finished order a b) (slots order a b) := by
  have h := terminal order a b
  have k := (LineWire096.endTest (gate order a b) (finalRoom (slots order a b))).mpr
    ⟨h.2.2.2.2,Prod.ext h.2.2.1.symm (ContactRun096.booked _)⟩
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,h.1,k⟩,
    by rw [finished,charge_append,h.2.1,Finset.union_eq_left.mpr LineWire096.endFee]⟩

theorem paid (a b : Family) (C : NNReal) :
    InClass C gTwo source ⟨gTwo,finished order a b⟩ ↔ 3≤cap C gTwo :=
  (Banks096.price (completes order a b).2 C).trans (and_iff_right ⟨_,(completes order a b).1⟩)

theorem port (a b : Family) (C : NNReal) (way : Bool) (p : APFPaper6.TurnRule3.V3) (q : Bool) :
    InClass C gTwo source ⟨gTwo,(finished order a b).append (.single (TwoRouteCounts096.probe way p q))⟩ ↔
    runs (TwoRouteCounts096.probe way p q) (finalRoom (slots order a b)) ∧ 4≤cap C gTwo :=
  (SameStop096.same (completes order a b) (JointFlight096.whole (slots order a b)) rfl C _).trans
    (JointReading096.paid _ C way p q)

variable (C : NNReal) (ok : 4≤cap C gTwo)

include ok

theorem effect (x y z w : Phase) :
    score C x y z w=2*answer (x,z)+2*answer (y,w) := by
  have k : slots diagonal [x,y] [z,w] = [some (y,w),some (y,w),some (x,z),some (x,z)] := rfl
  rw [score,JointReading096.decoded C ok,k]
  simp [unit]
  ring

theorem eachMatters (x y z w : Phase) :
    score C x y z w ≠ score C (x+2) y z w ∧
    score C x y z w ≠ score C x (y+2) z w ∧
    score C x y z w ≠ score C x y (z+2) w ∧
    score C x y z w ≠ score C x y z (w+2) := by
  have a : answer (x,z) ≠0 := by unfold answer; split <;> decide
  have b : answer (y,w) ≠0 := by unfold answer; split <;> decide
  simp only [effect C ok,(TwoInputs096.turns x z).2.2.1,(TwoInputs096.turns x z).2.2.2,
    (TwoInputs096.turns y w).2.2.1,(TwoInputs096.turns y w).2.2.2]
  omega

theorem common (x y z w : Phase) : score C (x+1) (y+1) (z+1) (w+1) = -score C x y z w := by
  rw [effect C ok,effect C ok,(TwoInputs096.turns x z).2.1,(TwoInputs096.turns y w).2.1]
  ring

theorem checkFour : score C 0 0 0 0=4 ∧ score C 0 0 0 2=0 ∧
    score C 0 2 0 0=0 ∧ score C 0 2 0 2=4 ∧ Once096.reading [0,2] [0,2] C=0 := by
  have ref := (ContactTests096.cancel C ok 0 [0,2] (by simp)).1
  refine ⟨?_,?_,?_,?_,ref⟩ <;> rw [effect C ok] <;> decide +kernel

end Astra.Diagonal096
