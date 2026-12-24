/-
name: APFVoid_One_word_on_the_three_paid_keys_that_tells_any_two_finished_histories_apart_runs_on_them_all_and_moves_every_edge_by_the_same_amount_so_it_keeps_every_distinction
title: One word on the three paid keys that tells any two finished histories apart runs on them all and moves every edge by the same amount, so it keeps every distinction
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 048, the returns already on 096 (Closet void/return-096), 23 December 2026, 18:51. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 motion, sees, fee, uniform, edges, reflects.
note: P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_HowFarAWordMovesEachEdgeAndAFinishedHistoryFollowedByAWord
import Theorems.Thm_APFVoid_With_a_word_of_its_own_a_history_of_several_rounds_is_brought_to_one_visit_after_some_vacant_visits_exactly_when_the_rounds_are_at_most_one_more_than_twice_those
import Definitions.Def_APFVoid_AHistoryWithVacantVisitsAddedAndAWordThatBringsOneHistoryToAnotherSoDelayed

set_option autoImplicit false

noncomputable section

namespace Astra.Common048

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

open Order047 (edgeOf liveProbe)

open Erase047 (writes)

private theorem up (k : Fin 3) (p : V3) : level (MarkGrid.ahead k p)=level p+1 := by
  fin_cases k <;> simp [MarkGrid.ahead,level] <;> omega

private theorem down (k : Fin 3) (p : V3) : level (MarkGrid.behind k p)=level p-1 := by
  fin_cases k <;> simp [MarkGrid.behind,level] <;> omega

theorem motion {g j : Ctx} (w : Word Fr g j) {x : St g} {y : St j}
    (ex : Executes step w x y) (fee : ¬writes w) {p q : V3} (h : Rim x.1.2 p q) :
    ∃ a b : V3, Rim y.1.2 a b ∧ level a=level p+drift true w ∧ level b=level q-drift false w := by
  induction w generalizing p q with
  | nil =>
    change x=y at ex
    subst y
    exact ⟨p,q,h,by simp [drift],by simp [drift]⟩
  | @cons g i j f w ih =>
    obtain ⟨z,⟨_,rfl⟩,rest⟩ := ex
    have tail : ¬writes w := fun d => fee (Or.inr d)
    have pass (a b : V3) (r : Rim (act f x).1.2 a b)
        (l : level a=level p+tick true f) (s : level b=level q-tick false f) :
        ∃ a b : V3, Rim y.1.2 a b ∧ level a=level p+drift true (.cons f w) ∧
          level b=level q-drift false (.cons f w) := by
      obtain ⟨a',b',t,d,e⟩ := ih rest tail r
      simp only [drift]
      exact ⟨a',b',t,by omega,by omega⟩
    have no : ¬Erase047.make f := fun d => fee (Or.inl d)
    cases f with
    | marks => exact pass _ _ h (by simp [tick]) (by simp [tick])
    | knockBoth => exact pass _ _ (Free047.turn h) (by simp [tick]) (by simp [tick])
    | @grid c c' m f =>
      cases f with
      | rd | rdPair => exact pass _ _ h (by simp [tick]) (by simp [tick])
      | tick1 =>
        exact pass _ _ (RouteRim096.firstTick h _) (up _ _) (by simp [tick])
      | tick2 =>
        exact pass _ _ (RouteRim096.secondTick h _) (by simp [tick]) (down _ _)
      | mk | mkPair => exact (no trivial).elim

theorem sees {u v : W} {x y : Room}
    (xu : Executes step u source x) (yv : Executes step v source y)
    (a : charge u=keys) (b : charge v=keys) (eq : point 2 u=point 2 v)
    {r s t z : V3} (h : Rim x.1.2 r s) (k : Rim y.1.2 t z) :
    level r ≤ level t ∧ level z ≤ level s := by
  have transfer (way : Bool) (i : V3) (sign : Bool) :
      runs (probe way i sign) x ↔ runs (probe way i sign) y := by
    have j := ((Divide047.paid _ _ _).mp eq) (.single (probe way i sign))
    rw [liveProbe xu a,liveProbe yv b] at j
    exact j
  obtain ⟨⟨p,on⟩,⟨q,yes⟩⟩ := Free047.sees (x:=x) h
  constructor
  · by_contra! large
    obtain ⟨i,e⟩ := (transfer true r p).mp on
    change TwoWays.firstOpen p (y.1.2 r i) at e
    rw [k.first r i large] at e
    cases p <;> exact e rfl
  · by_contra! small
    obtain ⟨i,e⟩ := (transfer false s q).mp yes
    change TwoWays.secondOpen q (y.1.2 i s) at e
    rw [k.second i s small] at e
    cases q <;> simp [TwoWays.secondOpen,MarkWorld.SideOpen,zeroJ] at e

theorem fee (p : Tape) {w : W} (pay : charge w ⊆ keys) : charge (applied p w)=keys := by
  rw [applied,charge_append,(Lone096.endAt p).2,Finset.union_eq_left.mpr pay]

theorem uniform (p : Tape) {w : W} (pay : charge w ⊆ keys) (h : varies w) :
    ∃ y, Executes step (applied p w) source y := by
  by_contra bad
  have stop (q : Tape) : ¬∃ y, Executes step (applied q w) source y := by
    intro works
    have j := Balance046.threeSame q p w
    change InClass 1 gTwo source ⟨gTwo,applied q w⟩ ↔ InClass 1 gTwo source ⟨gTwo,applied p w⟩ at j
    rw [Banks096.price (fee q pay),Banks096.price (fee p pay)] at j
    exact bad (j.mp ⟨works,three.ge⟩).1
  have miss (q : Tape) {g : Ctx} (v : Word Fr gTwo g) :
      ¬InClass 2 gTwo source ⟨g,(applied q w).append v⟩ := by
    rintro ⟨⟨z,e⟩,_⟩
    obtain ⟨y,k,_⟩ := (executes_append step _ _ _ _).mp e
    exact stop q ⟨y,k⟩
  obtain ⟨q,r,n⟩ := h
  apply n
  exact (Divide047.paid _ _ _).mpr (fun z => iff_of_false (miss q z) (miss r z))

theorem edges (p : Tape) {w : W} (pay : charge w ⊆ keys) (h : varies w)
    {y : Room} (go : Executes step (applied p w) source y) :
    ∃ a b : V3, Rim y.1.2 a b ∧ level a=level (diagonal (R p))+drift true w ∧
      level b=level (diagonal (-(S p:ℤ)))-drift false w := by
  have n : ¬writes w := by
    obtain ⟨s,t,d⟩ := h
    exact fun j => d (Reuse047.lost s t w pay j 2)
  obtain ⟨z,u,v⟩ := (executes_append step _ _ _ _).mp go
  rw [(Seeker.Pair083.reached83 _ u).symm.trans (Seeker.Pair083.reached83 _ (Lone096.endAt p).1)] at v
  exact motion w v n (edgeOf p)

theorem reflects (p q : Tape) {w : W} (pay : charge w ⊆ keys) (h : varies w) :
    point 2 (applied p w)=point 2 (applied q w) ↔ atEnd p=atEnd q := by
  constructor
  · intro e
    obtain ⟨x,f⟩ := uniform p pay h
    obtain ⟨y,g⟩ := uniform q pay h
    obtain ⟨a,b,k,l,r⟩ := edges p pay h f
    obtain ⟨c,d,j,m,s⟩ := edges q pay h g
    have t := sees f g (fee p pay) (fee q pay) e k j
    have u := sees g f (fee q pay) (fee p pay) e.symm j k
    have v := coordinates p
    have z := coordinates q
    simp only [level,diagonal] at l r m s t u
    unfold height at v z
    rw [equal];omega
  · intro e
    exact Keep047.carry _ _ e w

end Astra.Common048
