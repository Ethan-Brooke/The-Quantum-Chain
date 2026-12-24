/-
name: APFVoid_No_run_that_writes_nothing_on_the_grid_can_bring_back_an_edge_of_the_field_whatever_the_order_of_its_ticks_and_whichever_paid_records_it_uses_again
title: No run that writes nothing on the grid can bring back an edge of the field, whatever the order of its ticks and whichever paid records it uses again
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 047, the fourth cancellation and a physical way back on 096 (Closet void/division-096), 23 December 2026, 18:36. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 turn, forward, sees.
note: P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_Free_flights_carry_one_finished_history_to_the_reading_of_another_exactly_when_neither_edge_of_the_reference_or_of_the_signal_would_have_to_go_back
import Definitions.Def_APFVoid_HowFarTheReferenceAndTheSignalOfAHistoryReachAndAPairOfFreeFlights

set_option autoImplicit false

noncomputable section

namespace Astra.Free047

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

theorem turn {F : JField} {p q : V3} (h : Rim F p q) : Rim (turnField F) p q := by
  constructor
  · intro i j e
    rw [show turnField F i j=turnJ (F i j) by rfl,h.first i j e];rfl
  · intro i j e
    rw [show turnField F i j=turnJ (F i j) by rfl,h.second i j e];rfl
  · intro z
    apply h.live
    have x := congrArg Prod.fst z
    have y := congrArg Prod.snd z
    simp [turnField,contrast,turnJ,turnInPlace,uTurn,qmul] at x y
    apply Prod.ext <;> simp [contrast] <;> omega

private theorem up (k : Fin 3) (p : V3) : level (MarkGrid.ahead k p)=level p+1 := by
  fin_cases k <;> simp [MarkGrid.ahead,level] <;> omega

private theorem down (k : Fin 3) (p : V3) : level (MarkGrid.behind k p)=level p-1 := by
  fin_cases k <;> simp [MarkGrid.behind,level] <;> omega

/-- No assumption on the order or number of ticks. A reused paid
    address still belongs to the support of the word writing it. -/
theorem forward {g j : Ctx} (w : Word Fr g j) {x : St g} {y : St j}
    (ex : Executes step w x y) (fee : charge w=∅) {p q : V3} (h : Rim x.1.2 p q) :
    ∃ a b : V3, Rim y.1.2 a b ∧ level p≤level a ∧ level b≤level q := by
  induction w generalizing p q with
  | nil =>
    change x=y at ex
    subst y
    exact ⟨p,q,h,le_rfl,le_rfl⟩
  | @cons g i j f w ih =>
    obtain ⟨z,⟨_,rfl⟩,rest⟩ := ex
    change keptFrag gTwo g i f ∪ charge w=∅ at fee
    have k := Finset.union_eq_empty.mp fee
    have pass (a b : V3) (r : Rim (act f x).1.2 a b)
        (l : level p ≤ level a) (s : level b ≤ level q) :
        ∃ a b : V3, Rim y.1.2 a b ∧ level p≤level a ∧ level b≤level q := by
      obtain ⟨a',b',t,d,e⟩ := ih rest k.2 r
      exact ⟨a',b',t,l.trans d,e.trans s⟩
    have no := k.1
    cases f with
    | marks => exact pass _ _ h le_rfl le_rfl
    | knockBoth => exact pass _ _ (turn h) le_rfl le_rfl
    | @grid c c' m f =>
      cases f with
      | rd | rdPair => exact pass _ _ h le_rfl le_rfl
      | tick1 =>
        refine pass _ _ (RouteRim096.firstTick h _) ?_ le_rfl
        rw [up];omega
      | tick2 =>
        refine pass _ _ (RouteRim096.secondTick h _) le_rfl ?_
        rw [down];omega
      | mk a p s =>
        have e : Sum.inl (TiedGrid.wayRec a c p s) ∈ (∅ : Finset (Rec gTwo)) :=
          no ▸ Finset.mem_map.mpr ⟨_,Finset.mem_singleton_self _,rfl⟩
        exact absurd e (Finset.notMem_empty _)
      | mkPair p s =>
        have e : Sum.inl (TiedGrid.pairRec c p s) ∈ (∅ : Finset (Rec gTwo)) :=
          no ▸ Finset.mem_map.mpr ⟨_,Finset.mem_singleton_self _,rfl⟩
        exact absurd e (Finset.notMem_empty _)

theorem sees {x : Room} {p q : V3} (h : Rim x.1.2 p q) :
    (∃ s, runs (probe true p s) x) ∧ (∃ s, runs (probe false q s) x) := by
  let j := x.1.2 p q
  have non : j≠zeroJ := by intro e;exact h.live (congrArg contrast e)
  have first : TwoWays.firstOpen true j ∨ TwoWays.firstOpen false j := by
    by_contra! w
    exact non (Prod.ext (not_ne_iff.mp w.1) (not_ne_iff.mp w.2))
  have second : TwoWays.secondOpen true j ∨ TwoWays.secondOpen false j := by
    by_contra! w
    apply non
    simp [TwoWays.secondOpen,MarkWorld.SideOpen] at w
    apply Prod.ext <;> apply Num4.ext <;> tauto
  constructor
  · rcases first with w|w
    · exact ⟨true,q,w⟩
    · exact ⟨false,q,w⟩
  · rcases second with w|w
    · exact ⟨true,p,w⟩
    · exact ⟨false,p,w⟩

end Astra.Free047
