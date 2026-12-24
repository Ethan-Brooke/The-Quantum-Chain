/-
name: APFVoid_With_a_word_of_its_own_a_history_of_several_rounds_is_brought_to_one_visit_after_some_vacant_visits_exactly_when_the_rounds_are_at_most_one_more_than_twice_those
title: With a word of its own a history of several rounds is brought to one visit after some vacant visits exactly when the rounds are at most one more than twice those
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 048, the returns already on 096 (Closet void/return-096), 23 December 2026, 18:51. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 time, paidIff, sharp, rounds, zeroTime, loop, reading.
note: The two sides are given different words. P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AHistoryWithVacantVisitsAddedAndAWordThatBringsOneHistoryToAnotherSoDelayed
import Theorems.Thm_APFVoid_After_two_more_laps_of_the_signal_a_further_four_of_the_reference_and_two_of_the_signal_give_the_very_room_that_one_vacant_visit_more_would_have_given
import Definitions.Def_APFVoid_TheLapsOfOneVacantVisitAndTheLapsThatAnswerTheTwoMoreOfTheSignal

set_option autoImplicit false

noncomputable section

namespace Astra.Later048

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open Line096 (Line Try Pass stop obs arm pair enabled permits)

open LineWire096 (tab finish)

open JointFlight096 (Slot)

open JointReading096 (grid)

open Written096 (markedHere)

open Selected096 (Cut)

open Complete096 (input)

open SameStop096 (Ends)

open Lone096 (Tap Tape cell done val)

open Lone096.Tap

open Balance046 (same exactSame together stretch value rev opposite)

open ReturnPass096 (blank)

open Lone096 (play)

open Local046 (suffix)

open APFB01 (physicalClass PhysicalState)

open Divide047 (point atEnd equal)

open Balance046 (form shown bound)

open Reach047 (can cone back along inverse reflect width)

open APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open TwoWaysGrid (JField zeroJ)

open RouteRim096 (Rim level contrast diagonal)

open Flight047 (R S onward height)

open TwoRouteCounts096 (room probe field)

open RoundVoid096 (reversals check)

open SingleReturn096 (single)

open Order047 (free iffOnward)

open Flight047 (flight coordinates)

open Result047 (target base)

open Keep047 (moved)

open Reuse047 (varies)

open Moving048 (answerBack waitOne)

open Strict047 (one two twice)

open LevelTrial096 (portsOf edges)

theorem time (k : ℕ) (p : Tape) : (later k p).length=k+p.length ∧ val (later k p)=val p := by
  induction k with
  | zero => simp [later]
  | succ k ih =>
    have j : later (k+1) p=rest::later k p := by simp [later,List.replicate_succ]
    rw [j,(Moving048.vacancy _).1,(Moving048.vacancy _).2,ih.1,ih.2]
    omega

theorem paidIff (p q : Tape) : goes p q ↔ free p q := by
  constructor
  · rintro ⟨w,y,go,pay,eq,s,t,bad⟩
    exact (iffOnward _ _).mpr (Reuse047.lower _ _ w y go pay
      (fun k => bad (Reuse047.lost s t w pay k 2)) eq)
  · intro e
    obtain ⟨i,j,r⟩ := (Flight047.possible p q).mp ((iffOnward _ _).mp e)
    have fee := (Flight047.run 0 0 i j).2
    obtain ⟨y,h,k⟩ := (executes_append step _ _ _ _).mp r.1
    rw [(Seeker.Pair083.reached83 _ h).symm.trans (Seeker.Pair083.reached83 _ (Lone096.endAt p).1)] at k
    have ok : point 2 ((done p).append (flight i j))=atEnd q :=
      (Divide047.paid _ _ _).mpr (fun z => SameStop096.same r (Lone096.endAt _) rfl 2 z)
    refine ⟨_,_,k,by rw [fee];exact Finset.empty_subset _,ok,rest::q,p,?_⟩
    intro same
    have l : free (rest::q) q := by
      have h := Flight047.run (R (rest::q)) (S (rest::q)) i j
      exact ⟨_,_,by rw [LapTests096.coordinates];exact h.1,fee,same.trans ok⟩
    have less := ((iffOnward _ _).mp l).1
    rw [List.length_cons] at less
    omega

theorem sharp (k : ℕ) {t : Trace} (ne : 0<t.length) :
    restore k t ↔ t.count a≤1+2*k := by
  have bind : restore k t ↔ goes (target t) (later k (base t)) := by
    simp only [restore,goes,Result047.original,Result047.extend]
  rw [bind,paidIff,iffOnward]
  have h := time k (base t)
  have j := Result047.basic ne
  have f := Result047.size t
  unfold onward height
  omega

theorem rounds (k n : ℕ) (hn : 0<n) : restore k (visits n) ↔ n≤1+2*k := by
  have ne : 0<(visits n).length := by rw [LiveRounds096.number];omega
  rw [sharp k ne,LiveRounds096.each]

theorem zeroTime {t : Trace} (h : reversals t) (ne : 0<t.length) :
    restore 0 t ↔ check t := by
  have j : restore 0 t ↔ Reuse047.backPaid t := by simp [restore,Reuse047.backPaid,later]
  rw [j,Reuse047.test h ne,←RoundVoid096.exactly,and_iff_right h]

theorem loop :
    Ends (twice.append answerBack) ((rest::one).map cell) ∧
    Ends ((done one).append waitOne) ((rest::one).map cell) ∧
    restore 1 (visits 2) ∧ ¬check (visits 2) := by
  have k := Moving048.home one
  have z := Strict047.price.2.1
  obtain ⟨x,l,d⟩ := (executes_append step _ _ _ _).mp k.1
  rw [(Seeker.Pair083.reached83 _ l).symm.trans (Seeker.Pair083.reached83 _ z.1)] at d
  have c := Diagonal096.completes (visits 2) single single
  refine ⟨⟨(executes_append step _ _ _ _).mpr ⟨_,c.1,d⟩,?_⟩,Moving048.wait one,
    (rounds 1 2 (by decide)).mpr (by decide),Separation046.actual.2.2⟩
  rw [twice,charge_append,c.2,(Moving048.common one 2).1,Finset.union_empty]

theorem reading : R (rest::one)=38 ∧ S (rest::one)=40 ∧
    (∀ C, point C (twice.append answerBack)=point C ((done one).append waitOne)) ∧
    Seeker.Persistence307.paid 1 Reopen096.hr source (twice.append answerBack)
      (finalRoom ((rest::one).map cell)) := by
  have a := Result047.basic (t:=visits 2) (by rw [LiveRounds096.number];decide)
  have b := coordinates one
  have c := Moving048.next one
  have e := LiveRounds096.number 2
  unfold height at b
  unfold one at b c
  refine ⟨by unfold one;omega,by unfold one;omega,?_,ReturnPass096.registered loop.1⟩
  exact fun C => (Divide047.paid _ _ _).mpr (fun z => SameStop096.same loop.1 loop.2.1 rfl C z)

end Astra.Later048
