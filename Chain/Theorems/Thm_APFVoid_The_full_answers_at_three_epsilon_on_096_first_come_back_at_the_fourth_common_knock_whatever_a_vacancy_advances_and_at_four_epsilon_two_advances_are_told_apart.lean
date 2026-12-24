/-
name: APFVoid_The_full_answers_at_three_epsilon_on_096_first_come_back_at_the_fourth_common_knock_whatever_a_vacancy_advances_and_at_four_epsilon_two_advances_are_told_apart
title: The full answers at three epsilon on 096 first come back at the fourth common knock whatever a vacancy advances, and at four epsilon two advances are told apart
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 053, does the first return supply common positions on 096 (Closet void/position-096), 23 December 2026, 20:40. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 bits, listed, alike, back, stop, earliest, later.
note: A return does not make the run stop there. What a vacancy must advance is not derived, and oriented multiplicity is not taken of any record. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ATestThatTheTwoBanksAreBackWhereTheyBegan
import Theorems.Thm_APFVoid_The_two_banks_on_096_are_first_back_where_they_began_at_the_fourth_common_knock_whatever_a_vacancy_advances_and_four_knocks_with_one_gate_read_give_nought_in_all
import Definitions.Def_APFVoid_FourCommonKnocksWithTheirResponsesAndTheVisitsThatTheyMake

set_option autoImplicit false

noncomputable section

namespace Astra.Live053

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W kept)

open Divide047 (point)

open JointReading096 (Family grid finalRoom measured unit)

open JointFlight096 (Slot laps)

open LiveRounds096 (three four)

open NativeGuard096 (data)

open TwoInputs096 (Phase Pair lamp)

open Banks096 (onBoth held)

open SameStop096 (Ends)

open Pulse053 (phase Sensor walk tape)

open Written096 (markedHere)

open Seeker.Domain089 (context89)

open Seeker.Cells151 (residual)

open Return053 (liveGate endAt loops)

open ReadTurn096 (askFor)

theorem bits {p : Pair} {s t : Room} (h : held s p) (k : held t p) : data s=data t := by
  have a : context89 s.2 0=context89 t.2 0 := h.1.trans k.1.symm
  have b : context89 s.2 1=context89 t.2 1 := h.2.trans k.2.symm
  funext i
  fin_cases i
  · exact congrArg Prod.fst a
  · exact congrFun (congrArg Prod.snd a) 0
  · exact congrFun (congrArg Prod.snd a) 1
  · exact congrFun (congrArg Prod.snd a) 2
  · exact congrFun (congrArg Prod.snd a) 3
  · exact congrFun (congrArg Prod.snd a) 4
  · exact congrFun (congrArg Prod.snd a) 5
  · exact congrFun (congrArg Prod.snd a) 6
  · exact congrFun (congrArg Prod.snd a) 7
  · exact congrArg Prod.fst b
  · exact congrFun (congrArg Prod.snd b) 0
  · exact congrFun (congrArg Prod.snd b) 1
  · exact congrFun (congrArg Prod.snd b) 2
  · exact congrFun (congrArg Prod.snd b) 3
  · exact congrFun (congrArg Prod.snd b) 4
  · exact congrFun (congrArg Prod.snd b) 5
  · exact congrFun (congrArg Prod.snd b) 6
  · exact congrFun (congrArg Prod.snd b) 7

theorem listed (p : Pair) : markedHere (Banks096.bank p 0) := by
  have stay (i : Fin 2) (s : Room) (n : ℕ) :
      (Seeker.Prepare150.reached i n s).2.1=s.2.1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (Seeker.Knock132.after i (Seeker.Prepare150.reached i n s)).2.1=_
      have e (x : Room) : (Seeker.Knock132.after i x).2.1=x.2.1 := by
        fin_cases i <;> funext j <;> fin_cases j <;> rfl
      rw [e,ih]
  change markedHere (TwoInputs096.ready (finalRoom []) p)
  unfold markedHere TwoInputs096.ready
  rw [stay,stay]
  intro i
  have a := Written096.initial
  have j : markedHere (finalRoom []) := by
    unfold markedHere;rw [ContactRun096.booked];exact a
  fin_cases i
  · exact j 0
  · exact j 1

theorem alike {s t : Room} {p : Pair} {w v : W} {l r : List Slot}
    (a : Between096.Start w s p) (b : Between096.Start v t p)
    (hs : markedHere s) (ht : markedHere t)
    (gs : s.1=(finalRoom l).1) (gt : t.1=(finalRoom r).1) :
    point 1 w=point 1 v := by
  let y : Room := (t.1,s.2)
  have eq : residual 1 y=residual 1 t := by
    apply (Seeker.Cells151.sameGrid 1 y t rfl (Written096.three.le.trans three.ge)).mpr
    exact ⟨fun i => (hs i).trans (ht i).symm,fun i => congrFun (bits a.2.2 b.2.2) i⟩
  apply (Divide047.paid _ _ _).mpr
  intro g u
  rw [LiveRounds096.scope a.1 a.2.1 1 three.ge (by rw [three];norm_num),
    Written096.suffix b.1 b.2.1,←eq]
  change _ ↔ ((∃ z, Executes step u y z) ∧ ((↑(keys ∪ charge u).card : NNReal) ≤ cap 1 gTwo))
  have cost : ((↑(keys ∪ charge u).card : NNReal) ≤ cap 1 gTwo) ↔ charge u ⊆ keys := by
    rw [←Seeker.Before117.paidKeys w u a.2.1,charge_append,a.2.1,three]
    constructor
    · intro m
      have n : (keys ∪ charge u).card≤3 := by exact_mod_cast m
      exact n
    · intro m
      exact_mod_cast (show (keys ∪ charge u).card≤3 from m)
  rw [cost]
  apply and_congr_left
  intro pay
  have gt' : y.1=(finalRoom r).1 := gt
  rw [LapTests096.coordinates] at gs gt'
  have i := LapTests096.even l
  have j := LapTests096.even r
  exact LapTests096.response s y _ _ _ _ (congrArg Prod.snd gs) (congrArg Prod.snd gt')
    ((congrArg Prod.fst gs).trans (congrArg Prod.fst gt').symm) rfl
    (i.1.trans j.1.symm) (i.2.trans j.2.symm) u pay

theorem back (p : Pair) (f : Sensor) (k : ℕ) :
    point 1 (walk p f k 4)=point 1 (Banks096.trial p 0) := by
  obtain ⟨s,e,h,r,g⟩ := loops p f k
  have u : Between096.Start (walk p f k 4) s p := ⟨e.1,(Pulse053.run _ _ _ _).1,h⟩
  exact alike u (Between096.start p) r (listed p) g (Banks096.turns p 0).2.2.1

theorem stop (p : Pair) (f : Sensor) (k n : ℕ) :
    InClass 1 gTwo source ⟨gTwo,(walk p f k n).append (test p)⟩ ↔ phase p n=p := by
  obtain ⟨c,s,e,h,_⟩ := Pulse053.run p f k n
  have a : Between096.Start (walk p f k n) s (phase p n) := ⟨e,c,h⟩
  exact (Between096.question a _ 1).trans ((and_iff_left three.ge).trans decide_eq_true_iff)

theorem earliest (p : Pair) (f : Sensor) (k n : ℕ) (pos : 0<n) (hi : n≤4) :
    (point 1 (walk p f k n)=point 1 (Banks096.trial p 0) ↔ n=4) ∧
    (InClass 1 gTwo source ⟨gTwo,(walk p f k n).append (test p)⟩ ↔ n=4) := by
  have c : InClass 1 gTwo source ⟨gTwo,(walk p f k n).append (test p)⟩ ↔ n=4 := by
    rw [stop]
    obtain ⟨a,b,d,e⟩ := Return053.first p
    interval_cases n <;> simp [a,b,d,e]
  refine ⟨⟨fun h => c.mp ?_,fun u => u.symm ▸ back p f k⟩,c⟩
  exact ((Divide047.paid _ _ _).mp h.symm (test p)).mp ((stop p f k 0).mpr rfl)

theorem later (p : Pair) (k j : ℕ) :
    point 2 (walk p liveGate k 4)=point 2 (walk p liveGate j 4) ↔ k=j := by
  refine ⟨fun h => (Return053.distinguish p k j).2.mp ?_,fun h => by rw [h]⟩
  exact Keep047.carry _ _ h HeldRoute096.clean

end Astra.Live053
