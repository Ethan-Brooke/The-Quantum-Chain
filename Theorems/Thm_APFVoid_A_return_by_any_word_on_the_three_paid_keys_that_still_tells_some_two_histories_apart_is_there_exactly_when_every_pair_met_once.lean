/-
name: APFVoid_A_return_by_any_word_on_the_three_paid_keys_that_still_tells_some_two_histories_apart_is_there_exactly_when_every_pair_met_once
title: A return by any word on the three paid keys that still tells some two histories apart is there exactly when every pair met once
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 047, the fourth cancellation and a physical way back on 096 (Closet void/division-096), 23 December 2026, 18:36. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 lost, forward, lower, test.
note: That such a return is owed is not had from any source. P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AWordAfterWhichSomeTwoHistoriesAreStillToldApartAndAReturnOnTheThreePaidKeys
import Theorems.Thm_APFVoid_Once_a_word_writes_on_the_grid_with_the_three_paid_keys_alone_every_finished_history_of_visits_gives_the_same_paid_answers_after_it_at_any_budget
import Definitions.Def_APFVoid_AStepThatMakesAGridMarkAndAWordThatHasOne

set_option autoImplicit false

noncomputable section

namespace Astra.Reuse047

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

open Erase047 (writes collapse)

open Order047 (edgeOf liveProbe)

open Result047 (base target)

theorem lost (p q : Tape) (w : W) (pay : charge w ⊆ keys) (k : writes w) (C : NNReal) :
    point C ((done p).append w)=point C ((done q).append w) := by
  apply (Divide047.paid _ _ _).mpr
  intro g u
  have x := Lone096.endAt p
  have y := Lone096.endAt q
  rw [Word.append_assoc,Word.append_assoc,Written096.suffix x.1 x.2,Written096.suffix y.1 y.2]
  change ((∃ z, Executes step _ _ z) ∧ _) ↔ ((∃ z, Executes step _ _ z) ∧ _)
  apply and_congr_left
  intro _
  rw [LapTests096.coordinates,LapTests096.coordinates]
  have a := LapTests096.even (p.map cell)
  have b := LapTests096.even (q.map cell)
  exact collapse (room (R p) (S p)) (room (R q) (S q)) (R p) (S p) (R q) (S q) rfl rfl rfl rfl
    (a.1.trans b.1.symm) (a.2.trans b.2.symm) w u pay k

private theorem up (k : Fin 3) (p : V3) : level (MarkGrid.ahead k p)=level p+1 := by
  fin_cases k <;> simp [MarkGrid.ahead,level] <;> omega

private theorem down (k : Fin 3) (p : V3) : level (MarkGrid.behind k p)=level p-1 := by
  fin_cases k <;> simp [MarkGrid.behind,level] <;> omega

/-- Mark records can now be reused. Only the grid writes are excluded. -/
theorem forward {g j : Ctx} (w : Word Fr g j) {x : St g} {y : St j}
    (ex : Executes step w x y) (fee : ¬writes w) {p q : V3} (h : Rim x.1.2 p q) :
    ∃ a b : V3, Rim y.1.2 a b ∧ level p≤level a ∧ level b≤level q := by
  induction w generalizing p q with
  | nil =>
    change x=y at ex
    subst y
    exact ⟨p,q,h,le_rfl,le_rfl⟩
  | @cons g i j f w ih =>
    obtain ⟨z,⟨_,rfl⟩,rest⟩ := ex
    have tail : ¬writes w := fun d => fee (Or.inr d)
    have pass (a b : V3) (r : Rim (act f x).1.2 a b)
        (l : level p ≤ level a) (s : level b ≤ level q) :
        ∃ a b : V3, Rim y.1.2 a b ∧ level p≤level a ∧ level b≤level q := by
      obtain ⟨a',b',t,d,e⟩ := ih rest tail r
      exact ⟨a',b',t,l.trans d,e.trans s⟩
    have no : ¬Erase047.make f := fun d => fee (Or.inl d)
    cases f with
    | marks => exact pass _ _ h le_rfl le_rfl
    | knockBoth => exact pass _ _ (Free047.turn h) le_rfl le_rfl
    | @grid c c' m f =>
      cases f with
      | rd | rdPair => exact pass _ _ h le_rfl le_rfl
      | tick1 =>
        refine pass _ _ (RouteRim096.firstTick h _) ?_ le_rfl
        rw [up];omega
      | tick2 =>
        refine pass _ _ (RouteRim096.secondTick h _) le_rfl ?_
        rw [down];omega
      | mk | mkPair => exact (no trivial).elim

theorem lower (p q : Tape) (w : W) (y : Room)
    (go : Executes step w (finalRoom (p.map cell)) y) (pay : charge w ⊆ keys)
    (fee : ¬writes w) (eq : point 2 ((done p).append w)=atEnd q) : onward p q := by
  have d := Lone096.endAt p
  have ex : Executes step ((done p).append w) source y :=
    (executes_append step _ _ _ _).mpr ⟨_,d.1,go⟩
  have ch : charge ((done p).append w)=keys := by rw [charge_append,d.2,Finset.union_eq_left.mpr pay]
  have transfer (way : Bool) (i : V3) (s : Bool) :
      runs (probe way i s) y ↔ runs (probe way i s) (finalRoom (q.map cell)) := by
    have k := ((Divide047.paid _ _ _).mp eq) (.single (probe way i s))
    rw [liveProbe ex ch,liveProbe (Lone096.endAt q).1 (Lone096.endAt q).2] at k
    exact k
  obtain ⟨a,b,r,i,j⟩ := forward w go fee (edgeOf p)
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

theorem test {t : Trace} (h : reversals t) (ne : 0<t.length) :
    backPaid t ↔ allOnce t := by
  constructor
  · rintro ⟨w,y,go,pay,eq,p,q,bad⟩
    rw [Result047.original] at go
    rw [Result047.extend] at eq
    apply (Result047.fourth h ne).mp
    rw [Result047.bind,iffOnward]
    exact lower _ _ w y go pay (fun k => bad (lost p q w pay k 2)) eq
  · intro yes
    refine ⟨.nil gTwo,_,rfl,Finset.empty_subset _,?_,[],[Tap.up],?_⟩
    · rw [Result047.extend,Word.append_nil]
      exact ((Result047.nontrivial h ne).2.mpr yes).symm
    · rw [Word.append_nil,Word.append_nil]
      intro e
      have j := ((equal _ _).mp e).1
      cases j

end Astra.Reuse047
