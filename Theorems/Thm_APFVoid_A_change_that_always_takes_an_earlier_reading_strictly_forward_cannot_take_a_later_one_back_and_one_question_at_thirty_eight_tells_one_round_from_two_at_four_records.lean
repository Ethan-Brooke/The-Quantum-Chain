/-
name: APFVoid_A_change_that_always_takes_an_earlier_reading_strictly_forward_cannot_take_a_later_one_back_and_one_question_at_thirty_eight_tells_one_round_from_two_at_four_records
title: A change that always takes an earlier reading strictly forward cannot take a later one back, and one question at thirty eight tells one round from two at four records
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 047, the fourth cancellation and a physical way back on 096 (Closet void/division-096), 23 December 2026, 18:36. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 less, noBack, criterion, price, oldControl, witness.
note: P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_OneFinishedHistoryStrictlyBeforeAnotherAndACountThatRisesAlongThem
import Theorems.Thm_APFVoid_A_history_with_the_three_reversal_noughts_can_be_brought_back_to_one_visit_made_up_with_vacant_ones_by_a_word_that_keeps_no_new_record_exactly_when_the_fourth_holds
import Definitions.Def_APFVoid_TheHistoryOfOneForwardVisitMadeUpWithVacantOnesThatOfSeveralAndAReturnFromTheOneToTheOther

set_option autoImplicit false

noncomputable section

namespace Astra.Strict047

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

open Result047 (base target)

open LevelTrial096 (portsOf edges)

theorem less {p q : Tape} (h : earlier p q) : rank p < rank q := by
  have c := (Flight047.compare _ _).mp ((iffOnward _ _).mp h.1)
  have n := h.2
  rw [ne_eq,equal] at n
  have l := Flight047.coordinates p
  have r := Flight047.coordinates q
  unfold height at l r
  unfold rank
  omega

theorem noBack {G : Tape → Tape} (moves : ∀ p q, earlier p q → earlier (G p) (G q))
    (x : Tape) : ¬earlier (G x) x := by
  suffices ∀ n : ℕ, ∀ p, rank p=n → ¬earlier (G p) p from this _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro p r e
    exact ih (rank (G p)) ((less e).trans_eq r) (G p) rfl (moves _ _ e)

theorem criterion {t : Trace} (h : reversals t) (ne : 0<t.length)
    {G : Tape → Tape} (moves : ∀ p q, earlier p q → earlier (G p) (G q))
    (undo : atEnd (G (target t))=atEnd (base t)) : allOnce t := by
  have f := Result047.nontrivial h ne
  by_contra bad
  apply noBack moves (target t)
  have l := (equal _ _).mp undo
  refine ⟨?_,by rw [undo];exact mt f.2.mp bad⟩
  have e := (iffOnward _ _).mp f.1
  rw [iffOnward]
  simp only [onward,height,l.1,l.2]
  exact e

theorem price :
    Spent096.same 1 (done one) twice ∧
    Ends ((done one).append (Flight047.flight 0 2)) (slots (visits 2) single single) ∧
    earlier one two ∧ ¬free two one ∧ ¬can one two := by
  have h := Separation046.actual.2.1
  have ne : 0<(visits 2).length := by rw [LiveRounds096.number];decide
  have g := Result047.nontrivial h ne
  have no : ¬allOnce (visits 2) := fun r => Separation046.actual.2.2
    ((RoundVoid096.exactly _).mpr r).2
  have j := Result047.trip h ne
  rw [LiveRounds096.each] at j
  refine ⟨?_,j,⟨g.1,mt g.2.mp no⟩,?_,?_⟩
  · exact (Spent096.terminal (Lone096.endAt _) (Diagonal096.completes _ _ _) 1 three.ge).mpr
      (.inl (by rw [three];norm_num))
  · rw [one,two,←Result047.bind,Result047.fourth h ne];exact no
  · rw [one,two,cone,(Result047.basic ne).1,(Result047.basic ne).2,
      (Result047.size _).1,(Result047.size _).2,LiveRounds096.each];omega

theorem oldControl :
    ¬(∀ p q, earlier p q → earlier (AllPairs046.change p) (AllPairs046.change q)) := by
  intro e
  have x : atEnd (AllPairs046.change one)=atEnd two :=
    ((Divide047.paid _ _ _).mpr AllPairs046.misses.1).trans (Result047.reading _).symm
  have y : atEnd (AllPairs046.change (AllPairs046.change one))=atEnd one :=
    (Divide047.paid _ _ _).mpr (AllPairs046.undo one)
  have z : atEnd (AllPairs046.change two)=atEnd one :=
    ((Divide047.paid _ _ _).mpr ((AllPairs046.preserves _ _).mpr
      ((Divide047.paid _ _ _).mp x.symm))).trans y
  have yes := criterion Separation046.actual.2.1 (by rw [LiveRounds096.number];decide) e z
  exact Separation046.actual.2.2 ((RoundVoid096.exactly _).mpr yes).2

theorem witness :
    IsGreatest (portsOf (done one) true) 34 ∧ IsGreatest (portsOf twice true) 34 ∧
    IsGreatest (portsOf (done one) false) 36 ∧ IsGreatest (portsOf twice false) 38 ∧
    ∃ s : Bool, let u : W := .single (probe false (diagonal (-38)) s)
      InClass 2 gTwo source ⟨gTwo,twice.append u⟩ ∧
      ¬InClass 2 gTwo source ⟨gTwo,(done one).append u⟩ ∧
      (charge (twice.append u)).card=4 := by
  have ne : 0<(visits 2).length := by rw [LiveRounds096.number];decide
  have e := Result047.basic ne
  have a := Flight047.coordinates one
  have b := Flight047.coordinates two
  have k := Result047.size (visits 2)
  rw [LiveRounds096.each] at k
  have n := LiveRounds096.number 2
  unfold height one at a
  unfold height two at b
  have l := edges (Lone096.endAt one)
  have r := edges (Lone096.endAt two)
  have l1 : 2+4*(one.map cell).length=34 := by rw [List.length_map,one,e.1,n]
  have r1 : 2+4*(two.map cell).length=34 := by rw [List.length_map,two,k.1,n]
  have l2 : S one=36 := by unfold one;omega
  have r2 : S two=38 := by unfold two;omega
  unfold S at l2 r2
  rw [l1,l2] at l
  rw [r1,r2] at r
  have eq (i : Bool) : portsOf twice i=portsOf (done two) i := by
    ext z
    apply exists_congr
    intro s
    exact ((Divide047.paid _ _ _).mp (Result047.reading _)) (.single (probe i _ s)) |>.symm
  have v : IsGreatest (portsOf twice false) 38 := by rw [eq];exact r.2.1
  obtain ⟨s,on⟩ := v.1
  refine ⟨l.1,by rw [eq];exact r.1,l.2.1,v,s,on,?_,?_⟩
  · intro off
    have bad := l.2.1.2 (show 38 ∈ portsOf (done one) false from ⟨s,off⟩)
    omega
  · have fee := TwoRouteCounts096.probeFee [] false (diagonal (-38)) s
    rw [charge_append,(TwoRouteCounts096.supplied []).2] at fee
    rw [twice,charge_append,(Diagonal096.completes _ _ _).2]
    exact fee

end Astra.Strict047
