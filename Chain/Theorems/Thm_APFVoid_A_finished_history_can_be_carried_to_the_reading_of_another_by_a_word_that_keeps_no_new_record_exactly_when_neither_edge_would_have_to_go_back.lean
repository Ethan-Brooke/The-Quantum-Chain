/-
name: APFVoid_A_finished_history_can_be_carried_to_the_reading_of_another_by_a_word_that_keeps_no_new_record_exactly_when_neither_edge_would_have_to_go_back
title: A finished history can be carried to the reading of another by a word that keeps no new record exactly when neither edge would have to go back
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 047, the fourth cancellation and a physical way back on 096 (Closet void/division-096), 23 December 2026, 18:36. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 edgeOf, liveProbe, forward, iffOnward.
note: P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_OneFinishedHistoryCarriedToAnotherByAWordThatKeepsNoNewRecord
import Theorems.Thm_APFVoid_No_run_that_writes_nothing_on_the_grid_can_bring_back_an_edge_of_the_field_whatever_the_order_of_its_ticks_and_whichever_paid_records_it_uses_again

set_option autoImplicit false

noncomputable section

namespace Astra.Order047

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

theorem edgeOf (p : Tape) : Rim (finalRoom (p.map cell)).1.2
    (diagonal (R p)) (diagonal (-(S p:ℤ))) := by
  rw [LapTests096.coordinates]
  exact TwoRouteCounts096.edge (R p) (S p)

theorem liveProbe {w : W} {x : Room} (h : Executes step w source x) (fee : charge w=keys)
    (a : Bool) (i : V3) (s : Bool) :
    InClass 2 gTwo source ⟨gTwo,w.append (.single (probe a i s))⟩ ↔ runs (probe a i s) x := by
  have price := TwoRouteCounts096.probeFee [] a i s
  rw [charge_append,(TwoRouteCounts096.supplied []).2] at price
  change (_ ∧ ((charge _).card : NNReal) ≤ _) ↔ _
  rw [charge_append,fee,price,four,and_iff_left (by norm_num)]
  constructor
  · rintro ⟨z,j⟩
    obtain ⟨t,l,r⟩ := (executes_append step _ _ _ _).mp j
    rw [(Seeker.Pair083.reached83 _ l).symm.trans (Seeker.Pair083.reached83 _ h)] at r
    obtain ⟨_,⟨on,_⟩,_⟩ := r
    exact on
  · intro r
    exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,h,_,⟨r,rfl⟩,rfl⟩⟩

theorem forward (p q : Tape) : free p q → onward p q := by
  rintro ⟨w,y,go,fee,eq⟩
  have d := Lone096.endAt p
  have ex : Executes step ((done p).append w) source y :=
    (executes_append step _ _ _ _).mpr ⟨_,d.1,go⟩
  have ch : charge ((done p).append w)=keys := by rw [charge_append,d.2,fee,Finset.union_empty]
  have transfer (way : Bool) (i : V3) (s : Bool) :
      runs (probe way i s) y ↔ runs (probe way i s) (finalRoom (q.map cell)) := by
    have k := ((Divide047.paid _ _ _).mp eq) (.single (probe way i s))
    rw [liveProbe ex ch,liveProbe (Lone096.endAt q).1 (Lone096.endAt q).2] at k
    exact k
  obtain ⟨a,b,r,i,j⟩ := Free047.forward w go fee (edgeOf p)
  obtain ⟨⟨s,x⟩,⟨t,z⟩⟩ := Free047.sees (x:=y) r
  have first : level a ≤ level (diagonal (R q)) := by
    by_contra! large
    obtain ⟨v,h⟩ := (transfer true a s).mp x
    change TwoWays.firstOpen s ((finalRoom (q.map cell)).1.2 a v) at h
    rw [(edgeOf q).first a v large] at h
    cases s <;> exact h rfl
  have second : level (diagonal (-(S q:ℤ))) ≤ level b := by
    by_contra! small
    obtain ⟨v,h⟩ := (transfer false b t).mp z
    change TwoWays.secondOpen t ((finalRoom (q.map cell)).1.2 v b) at h
    rw [(edgeOf q).second v b small] at h
    cases t <;> simp [TwoWays.secondOpen,MarkWorld.SideOpen,zeroJ] at h
  rw [Flight047.compare]
  simp only [level,diagonal] at i j first second
  omega

theorem iffOnward (p q : Tape) : free p q ↔ onward p q := by
  refine ⟨forward p q,?_⟩
  intro h
  obtain ⟨a,b,ends⟩ := (Flight047.possible p q).mp h
  obtain ⟨y,k,j⟩ := (executes_append step _ _ _ _).mp ends.1
  rw [(Seeker.Pair083.reached83 _ k).symm.trans (Seeker.Pair083.reached83 _ (Lone096.endAt p).1)] at j
  exact ⟨_,_,j,(Flight047.run 0 0 a b).2,(Divide047.paid _ _ _).mpr
    (fun z => SameStop096.same ends (Lone096.endAt q) rfl 2 z)⟩

end Astra.Order047
