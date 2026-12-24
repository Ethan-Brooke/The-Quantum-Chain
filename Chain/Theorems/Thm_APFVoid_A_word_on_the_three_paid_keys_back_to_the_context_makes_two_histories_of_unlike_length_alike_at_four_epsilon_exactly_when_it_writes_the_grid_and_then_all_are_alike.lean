/-
name: APFVoid_A_word_on_the_three_paid_keys_back_to_the_context_makes_two_histories_of_unlike_length_alike_at_four_epsilon_exactly_when_it_writes_the_grid_and_then_all_are_alike
title: A word on the three paid keys back to the context makes two histories of unlike length alike at four epsilon exactly when it writes the grid, and then all are alike
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 052, does the original merge on 096 forget a cancelled pair (Closet void/forget-096), 23 December 2026, 20:22. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 price, detect, classification.
note: The list of visits is made from the held experiment, and oriented multiplicity is not taken of any record. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AProbeWithItsAnswerTheEdgeOfTheReferenceAfterAWordAndAWordThatLeavesNoDifference
import Theorems.Thm_APFVoid_A_controller_that_sees_every_answer_the_three_paid_keys_can_give_and_keeps_any_memory_still_chooses_one_word_for_all_the_histories_delivered_to_the_same_cut_on_096
import Definitions.Def_APFVoid_ACutOf096AfterTheContactsARuleForAControllerWithAMemoryAndAWordThatSomeHistoryAccepts

set_option autoImplicit false

noncomputable section

namespace Astra.Leak052

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open Lone096 (Tap Tape add play done val cell)

open Lone096.Tap

open Divide047 (point atEnd equal)

open Balance046 (together)

open JointReading096 (finalRoom)

open LineWire096 (finish)

open LiveRounds096 (three four)

open Local046 (suffix)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal firstLap secondLap)

open TwoWaysGrid (JField tickFirst tickSecond)

open Reopen096 (Live)

open SingleReturn096 (single)

open Sweep096 (back)

open NativeGuard096 (data)

open Flight047 (R S)

open Erase047 (writes)

open Seeker.Cells151 (residual)

open Watch052 (Cut accepted every edge recover)

open RouteRim096 (level)

open Common048 (drift)

theorem price (u : W) (fee : charge u=keys) (a : V3) (b : Bool) :
    (charge (test u a b)).card=4 := by
  have p := TwoRouteCounts096.probeFee [] true a b
  rw [charge_append,(TwoRouteCounts096.supplied []).2] at p
  rw [test,charge_append,fee,p]

variable {x : Tape → W} {w : W}

theorem detect (X : Cut x) (h : accepted x w) (k : ¬writes w)
    (p q : Tape) (lt : q.length<p.length) :
    reveals ((x p).append w) ((x q).append w) (rim p w) := by
  obtain ⟨s,a,_,e,r,l,_⟩ := edge X h k p
  obtain ⟨t,c,_,f,j,m,_⟩ := edge X h k q
  rw [(Flight047.coordinates p).1] at l
  rw [(Flight047.coordinates q).1] at m
  simp only [level,diagonal] at l m
  have gt : level c < level a := by unfold level; omega
  obtain ⟨⟨b,yes⟩,_⟩ := Free047.sees (x:=s) r
  have no : ¬runs (probe true a b) t := by
    rintro ⟨i,z⟩
    change TwoWays.firstOpen b (t.1.2 a i) at z
    rw [j.first a i gt] at z
    cases b <;> exact z rfl
  have i := (every X h p).2.2
  have d := (every X h q).2.2
  have fp := price _ i a b
  have fq := price _ d a b
  refine ⟨a,b,by unfold level rim;omega,fp,fq,?_⟩
  intro C
  have good := (Order047.liveProbe e i true a b).mpr yes
  refine ⟨⟨fun g => ?_,fun g => ⟨good.1,?_⟩⟩,fun g => ?_⟩
  · have z : ((charge (test ((x p).append w) a b)).card:NNReal) ≤ cap C gTwo := g.2
    simpa only [fp,Nat.cast_ofNat] using z
  · change ((charge (test ((x p).append w) a b)).card:NNReal) ≤ cap C gTwo
    rw [fp];norm_cast
  · apply no
    apply (Order047.liveProbe f d true a b).mp
    refine ⟨g.1,?_⟩
    change ((charge (test ((x q).append w) a b)).card:NNReal) ≤ cap 2 gTwo
    rw [fq,four];norm_num

theorem classification (X : Cut x) (h : accepted x w) (p q : Tape) (lt : q.length<p.length) :
    (point 2 ((x p).append w)=point 2 ((x q).append w) ↔ writes w) ∧
    (writes w ↔ flat x w) ∧
    (¬writes w ↔ reveals ((x p).append w) ((x q).append w) (rim p w)) := by
  have all : writes w → flat x w := fun m C s t => X.wipe s t w (every X h p).2.1 m C
  have must : point 2 ((x p).append w)=point 2 ((x q).append w) → writes w := by
    intro e
    by_contra n
    exact lt.ne ((recover X h n p q e).1.symm)
  refine ⟨⟨must,fun m => all m 2 p q⟩,⟨all,fun z => must (z 2 p q)⟩,
    ⟨fun n => detect X h n p q lt,?_⟩⟩
  rintro ⟨a,b,_,_,_,r⟩ m
  exact (r 2).2 (((Divide047.paid _ _ _).mp (all m 2 p q) (.single (probe true a b))).mp
    ((r 2).1.mpr four.ge))

end Astra.Leak052
