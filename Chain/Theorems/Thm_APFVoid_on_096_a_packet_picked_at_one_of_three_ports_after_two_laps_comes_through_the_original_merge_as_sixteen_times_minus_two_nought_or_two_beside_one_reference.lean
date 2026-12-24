/-
name: APFVoid_on_096_a_packet_picked_at_one_of_three_ports_after_two_laps_comes_through_the_original_merge_as_sixteen_times_minus_two_nought_or_two_beside_one_reference
title: On 096 a packet picked at one of three ports after two laps comes through the original merge as sixteen times minus two, nought or two, beside one reference
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, two held rings into the 096 merge (Closet void/held-rings-into-merge-096), 23 December 2026, message 034; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is
 dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. atPort, launched, column, delivered, reached: the whole field at the inlet and after the merge, for each port.
 2. visible, asks, prices: two later questions tell the three apart, five units for the merge and six with the question.
 3. allPorts, noHalf: the fourth port brings nought as well, and no port brings half.
note: So no port stands for one member alone. The general input of oriented multiplicity is not derived. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ThreePortsOfOneFlightOf096AndWhatTheMergeDelivers
import Theorems.Thm_APFVoid_from_one_starting_field_all_the_words_that_end_in_the_four_packet_form_end_in_the_same_four_packets
import Theorems.Thm_APFVoid_on_096_two_choices_held_at_one_cut_on_two_rings_each_send_their_own_lap_and_a_mixed_pair_is_told_from_no_pair_at_the_whole_three_keys
import Definitions.Def_APFVoid_FourPacketsBesideTheReferenceAndAFieldTurnedAsAWhole
import Definitions.Def_APFVoid_TwoChoicesHeldOnTwoRingsOf096AndTheOfferThatFitsBoth

set_option autoImplicit false

noncomputable section

namespace Astra.HeldPortFlight

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField onlyAtJ zeroJ madeSecondF)

open TwoWays (Joint2 gainSecond)

open TicksBeforePair (site)

open Seeker.Dispatch (Room keys)

open Seeker.Lineage091 (move91 lapRuns91)

open OccupiedFlight (charge charge_append)

open EmissionMultiplicity (W kept source)

open FourPortMerge (port merge takeCol)

open LoadedInlet (fly)

theorem flight (n : ℕ) (s : Room) :
    Executes step (EmissionMultiplicity.run n) s (move91^[n] s) ∧ charge (EmissionMultiplicity.run n) = ∅ := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(executes_append step _ _ _ _).mpr ⟨_,ih.1,(lapRuns91 _ _).1.mpr rfl⟩,?_⟩
    rw [EmissionMultiplicity.run,charge_append,ih.2,(lapRuns91 s s).2,Finset.empty_union]

private theorem suppPulse (q : V3) (j : Joint2) : Supported (onlyAtJ site q j) := by
  intro p h r; simp [onlyAtJ,h]

private theorem suppFly (F : JField) (h : Supported F) : Supported (fly F) := by
  have tick {G : JField} (k : Fin 3) (hg : Supported G) : Supported (TwoWaysGrid.tickSecond k G) := by
    intro p hp q
    simp [TwoWaysGrid.tickSecond,MarkGrid.tickField,MarkWorld.relay,hg p hp,zeroJ]
  exact tick 0 (tick 2 (tick 1 h))

private theorem fieldFlight (n : ℕ) (s : Room) : (move91^[n] s).1.2 = fly^[n] s.1.2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply']; exact congrArg fly ih

private theorem cut {F : JField} (q : V3) (j : Joint2) (h : Supported F)
    (cell : gainSecond true (F site q) = j) : madeSecondF q true F = onlyAtJ site q j := by
  funext p r
  by_cases hp : p=site
  · subst p; by_cases hr : r=q
    · subst r; simpa [madeSecondF,onlyAtJ] using cell
    · simp [madeSecondF,onlyAtJ,hr]
  · by_cases hr : r=q
    · subst r; simp [madeSecondF,onlyAtJ,hp,h p hp q]; rfl
    · simp [madeSecondF,onlyAtJ,hr]

private theorem keptField : kept.1.2 = onlyAtJ site site
    (CornerScalar.joint Seeker.Derivation.zeroGain TwoWays.singlet) := by
  change CornerScalar.field _ (onlyAtJ site site TwoWays.singlet) = _
  rw [CornerScalar.localized]

theorem atPort (k : Fin 3) :
    gainSecond true ((move91^[2] kept).1.2 site (position k)) = pulse k := by
  rw [fieldFlight,keptField]
  fin_cases k <;> decide +kernel

theorem launched (k : Fin 3) : (launch k).1.2 = onlyAtJ site (position k) (pulse k) := by
  change madeSecondF (position k) true (move91^[2] kept).1.2 = _
  apply cut _ _ _ (atPort k)
  rw [fieldFlight,keptField]
  exact suppFly _ (suppFly _ (suppPulse _ _))

theorem column (k : Fin 3) : gainSecond true ((arrival k).1.2 site site) = output k := by
  change gainSecond true ((move91^[4] (launch k)).1.2 site site) = _
  rw [fieldFlight,launched]
  fin_cases k <;> decide +kernel

theorem delivered (k : Fin 3) : (finish k).1.2 = onlyAtJ site site (output k) := by
  change madeSecondF site true (move91^[4] (launch k)).1.2 = _
  apply cut _ _ _ (column k)
  rw [arrival,fieldFlight,launched]
  exact suppFly _ (suppFly _ (suppFly _ (suppFly _ (suppPulse _ _))))

private theorem live (j t : Joint2) (same : gainSecond true j = t) (nz : t.2.r ≠ 0) :
    TwoWays.secondOpen true j := by
  exact Or.inr (Or.inl (show j.2.r ≠ 0 from (congrArg (fun z : Joint2 => z.2.r) same).symm ▸ nz))

theorem reached (k : Fin 3) : Executes step (travel k) kept (finish k) := by
  have openP : runs (pick k) (move91^[2] kept) := ⟨site,live _ _ (atPort k) (by norm_num [pulse])⟩
  have openH : runs takeCol (arrival k) := ⟨site,live _ _ (column k) (by norm_num [output])⟩
  exact (executes_append step _ _ _ _).mpr ⟨_,
    (executes_append step _ _ _ _).mpr ⟨_,(flight 2 kept).1,_,⟨openP,rfl⟩,rfl⟩,
    (executes_append step _ _ _ _).mpr ⟨_,(flight 4 (launch k)).1,_,⟨openH,rfl⟩,rfl⟩⟩

private theorem visible (k : Fin 3) (front : Bool) :
    runs (inspect front) (TwoRouteCounts096.advance true (finish k)) ↔ bright k front := by
  change (∃ q, TwoWays.firstOpen front ((RouteRim096.firstLap (finish k).1.2) _ q)) ↔ _
  rw [delivered]
  have away (q : V3) (hq : q ≠ site) : ∀ p, RouteRim096.firstLap (onlyAtJ site site (output k)) p q = zeroJ := by
    have tick {F : JField} (j : Fin 3) (h : ∀ p, F p q = zeroJ) : ∀ p, TwoWaysGrid.tickFirst j F p q = zeroJ := by
      intro p
      simp [TwoWaysGrid.tickFirst,TwoWaysGrid.swapJ,MarkGrid.tickField,MarkWorld.relay,h,zeroJ]
    exact tick 0 (tick 2 (tick 1 (fun p => by simp [onlyAtJ,hq])))
  constructor
  · rintro ⟨q,h⟩
    by_cases eq : q=site
    · subst q; fin_cases k <;> cases front <;> revert h <;> unfold bright TwoWays.firstOpen <;> decide +kernel
    · rw [away _ eq] at h; cases front <;> exact (h rfl).elim
  · intro on
    refine ⟨site,?_⟩
    fin_cases k <;> cases front <;> revert on <;> unfold bright TwoWays.firstOpen <;> decide +kernel

theorem asks (k : Fin 3) (front : Bool) :
    (∃ y, Executes step (ask front) (finish k) y) ↔ bright k front := by
  obtain ⟨go,_⟩ := TwoRouteCounts096.legal true (finish k)
  constructor
  · rintro ⟨y,accepted⟩
    obtain ⟨v,pre,_,⟨openAt,_⟩,_⟩ := (executes_append step _ _ _ _).mp accepted
    rw [(Seeker.Pair083.reached83 _ pre).symm.trans (Seeker.Pair083.reached83 _ go)] at openAt
    exact (visible _ _).mp openAt
  · intro yes
    exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,go,_,⟨(visible _ _).mpr yes,rfl⟩,rfl⟩⟩

theorem prices (k : Fin 3) (b : Bool) :
    keys ∪ charge (travel k) = fees k ∧ (fees k).card = 5 ∧ (fees k ∪ charge (ask b)).card = 6 := by
  have F (n : ℕ) := (flight n kept).2
  have B := (TwoRouteCounts096.legal true kept).2
  constructor
  · simp only [travel,pre,merge,charge_append,F,Finset.empty_union]
    have P : charge (Word.single (pick k)) = {inlE gTwo (TiedGrid.wayRec false (0,0) (position k) true)} := by
      change {_} ∪ ∅ = _; exact Finset.union_empty _
    have H : charge (Word.single takeCol) = {inlE gTwo (TiedGrid.wayRec false (0,0) site true)} := by
      change {_} ∪ ∅ = _; exact Finset.union_empty _
    rw [P,H]
    ext x
    simp only [fees,Finset.mem_union,Finset.mem_singleton,Finset.mem_insert]
    tauto
  · rw [ask,charge_append,B,Finset.empty_union]
    unfold fees
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    fin_cases k <;> cases b <;> decide +kernel

theorem allPorts (i : Fin 4) :
    (anyOutput i).1.2 = onlyAtJ site site (output (calibration i)) := by
  fin_cases i
  · exact delivered 0
  · exact delivered 1
  · have inp : (anyPort 2).1.2 = onlyAtJ site (port 2) (pulse 1) := by
      change madeSecondF (port 2) true (move91^[2] kept).1.2 = _
      apply cut
      · rw [fieldFlight,keptField]; exact suppFly _ (suppFly _ (suppPulse _ _))
      · rw [fieldFlight,keptField]; decide +kernel
    change madeSecondF site true (move91^[4] (anyPort 2)).1.2 = _
    apply cut
    · rw [fieldFlight,inp]; exact suppFly _ (suppFly _ (suppFly _ (suppFly _ (suppPulse _ _))))
    · rw [fieldFlight,inp]; decide +kernel
  · exact delivered 2

theorem noHalf (i : Fin 4) :
    let x := ((anyOutput i).1.2 site site).1.x
    x ≠ 16 ∧ x ≠ -16 := by
  dsimp only
  rw [allPorts]; fin_cases i <;> decide +kernel

end Astra.HeldPortFlight
