/-
name: APFVoid_On_096_one_packet_by_one_of_five_ports_comes_home_as_sixteen_times_a_total_from_minus_two_to_two_beside_one_reference_and_through_the_original_merge_as_sixty_four_times_it
title: On 096 one packet by one of five ports comes home as sixteen times a total from minus two to two, beside one reference, and through the original merge as sixty four times it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 035, one ring calibrates the two-ring sum (Closet void/one-ring-unit-096), 23 December 2026, 13:17; research, carried under record 196. Definitions are placed apart from theorems, and raised limits are taken out. No statement
 is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. firstCell, firstField, backCell, backField: out and back, the whole field each time.
 2. lastCell, lastField, run, prices: through the merge, five units in all.
note: P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. The general input of oriented multiplicity is not derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_FivePortsWithTheirLapsOutAndBack
import Theorems.Thm_APFVoid_what_the_two_held_signs_bring_to_the_inlet_of_096_is_no_sum_of_a_part_for_each_and_no_one_word_can_carry_their_sum_from_these_cuts
import Definitions.Def_APFVoid_TheInletOf096ForEachPairOfHeldSigns

set_option autoImplicit false

noncomputable section

namespace Astra.UnitReturn096

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField onlyAtJ zeroJ madeSecondF)

open TwoWays (Joint2 gainSecond)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open TicksBeforePair (site)

open EmissionMultiplicity (W kept)

open LoadedInlet (fly)

open Seeker.Lineage091 (move91)

open FourPortMerge (takeCol merge)

private theorem singleRow (q : V3) (j : Joint2) : row (onlyAtJ site q j) := by
  intro p h r; simp [onlyAtJ,h]

private theorem rowFly (F : JField) (h : row F) : row (fly F) := by
  have tick {G : JField} (k : Fin 3) (ok : row G) : row (TwoWaysGrid.tickSecond k G) := by
    intro p hp q; simp [TwoWaysGrid.tickSecond,MarkGrid.tickField,MarkWorld.relay,ok p hp,zeroJ]
  exact tick 0 (tick 2 (tick 1 h))

private theorem rowN (n : ℕ) (F : JField) (h : row F) : row (fly^[n] F) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact rowFly _ ih

private theorem raw (n : ℕ) (s : Room) : (move91^[n] s).1.2 = fly^[n] s.1.2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply']; exact congrArg fly ih

private theorem keptRaw : kept.1.2 = onlyAtJ site site
    (CornerScalar.joint Seeker.Derivation.zeroGain TwoWays.singlet) := by
  change CornerScalar.field _ (onlyAtJ site site TwoWays.singlet) = _
  rw [CornerScalar.localized]

private theorem cut {F : JField} (q : V3) (j : Joint2) (h : row F)
    (atSite : gainSecond true (F site q) = j) : madeSecondF q true F = onlyAtJ site q j := by
  funext p r
  by_cases hp : p=site
  · subst p; by_cases hr : r=q
    · subst r; simpa [madeSecondF,onlyAtJ] using atSite
    · simp [madeSecondF,onlyAtJ,hr]
  · by_cases hr : r=q
    · subst r; simp [madeSecondF,onlyAtJ,hp,h p hp q]; rfl
    · simp [madeSecondF,onlyAtJ,hr]

theorem firstCell (k : Fin 5) : gainSecond true ((move91^[outLaps k] kept).1.2 site (port k)) = packet k := by
  rw [raw,keptRaw]; fin_cases k <;> decide +kernel

theorem firstField (k : Fin 5) : (taken k).1.2 = onlyAtJ site (port k) (packet k) := by
  apply cut _ _ _ (firstCell k)
  rw [raw,keptRaw]; exact rowN _ _ (singleRow _ _)

theorem backCell (k : Fin 5) : gainSecond true ((move91^[backLaps k] (taken k)).1.2 site site) = inlet (value k) := by
  rw [raw,firstField]; fin_cases k <;> decide +kernel

theorem backField (k : Fin 5) : (returned k).1.2 = onlyAtJ site site (inlet (value k)) := by
  apply cut _ _ _ (backCell k)
  rw [raw,firstField]; exact rowN _ _ (singleRow _ _)

theorem lastCell (k : Fin 5) : gainSecond true ((move91^[4] (returned k)).1.2 site site) = final (value k) := by
  rw [raw,backField]; fin_cases k <;> decide +kernel

theorem lastField (k : Fin 5) : (twice k).1.2 = onlyAtJ site site (final (value k)) := by
  apply cut _ _ _ (lastCell k)
  rw [raw,backField]; exact rowN _ _ (singleRow _ _)

private theorem live (s : Room) (q : V3) (j : Joint2)
    (h : gainSecond true (s.1.2 site q)=j) (nz : j.2.r ≠ 0 ∨ j.2.x ≠ 0) :
    runs (.grid _ (.mk (0,0) false q true) : Fr gTwo gTwo) s := by
  refine ⟨site,Or.inr ?_⟩
  rcases nz with r|x
  · exact Or.inl (show (s.1.2 site q).2.r ≠ 0 from (congrArg (fun t : Joint2 => t.2.r) h).symm ▸ r)
  · exact Or.inr (show (s.1.2 site q).2.x ≠ 0 from (congrArg (fun t : Joint2 => t.2.x) h).symm ▸ x)

private theorem legRun (n : ℕ) (s : Room) (f : Fr gTwo gTwo) (ok : runs f (move91^[n] s)) :
    Executes step (leg n f) s (act f (move91^[n] s)) :=
  (executes_append step _ _ _ _).mpr ⟨_,(HeldPortFlight.flight n s).1,_,⟨ok,rfl⟩,rfl⟩

theorem run (k : Fin 5) : Executes step (circuit k) kept (returned k) ∧
    Executes step merge (returned k) (twice k) := by
  refine ⟨(executes_append step _ _ _ _).mpr ⟨_,legRun _ _ _ (live _ _ _ (firstCell k) ?_),
      legRun _ _ _ (live _ _ _ (backCell k) (by left; norm_num [inlet]))⟩,
      legRun _ _ _ (live _ _ _ (lastCell k) (by left; norm_num [final]))⟩
  fin_cases k <;> decide

theorem prices (k : Fin 5) : keys ∪ charge ((circuit k).append merge) = fees k ∧ (fees k).card=5 := by
  constructor
  · have F (n : ℕ) := (HeldPortFlight.flight n kept).2
    simp only [circuit,leg,FourPortMerge.merge,charge_append,F,Finset.empty_union]
    change keys ∪ ((({_} ∪ ∅) ∪ ({_} ∪ ∅)) ∪ ({_} ∪ ∅)) = _
    ext x
    simp only [fees,Finset.mem_union,Finset.mem_singleton,Finset.mem_insert,Finset.notMem_empty,or_false]
    tauto
  · unfold fees
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    fin_cases k <;> decide +kernel

end Astra.UnitReturn096
