/-
name: APFVoid_From_an_even_total_of_these_no_word_at_all_leads_to_the_inlet_field_of_an_odd_one
title: From an even total of these no word at all leads to the inlet field of an odd one
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 035, one ring calibrates the two-ring sum (Closet void/one-ring-unit-096), 23 December 2026, 13:17; research, carried under record 196. Definitions are placed apart from theorems, and raised limits are taken out. No statement
 is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 through, multiple, noAppendUnit: every later field is a multiple of thirty two there.
note: So the second bank cannot be put in later by a word at this scale. P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. The general input of oriented multiplicity is not derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ARoomWithItsFieldDoubledAndTheSmallestStartOfAnEvenTotal
import Theorems.Thm_APFVoid_On_096_one_packet_by_one_of_five_ports_comes_home_as_sixteen_times_a_total_from_minus_two_to_two_beside_one_reference_and_through_the_original_merge_as_sixty_four_times_it
import Theorems.Thm_APFVoid_the_reference_and_the_signal_can_be_followed_apart_through_the_actual_word_and_add_to_the_field_reached
import Definitions.Def_APFVoid_FivePortsWithTheirLapsOutAndBack
import Definitions.Def_APFVoid_TheSignalPacketOfWriter093InARoomByItself

set_option autoImplicit false

noncomputable section

namespace Astra.UnitScale096

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (onlyAtJ zeroJ JField)

open WriterBoundary (addField)

open TicksBeforePair (site)

open FieldContinuation (terminal)

open UnitReturn096 (returned inlet value)

open Seeker.Dispatch (Room)

theorem through {g h : Ctx} (w : Word Fr g h) (m : ℕ) (x : St g) :
    (terminal w (timesTwo^[m] x)).1.2 = (timesTwo^[m] (terminal w x)).1.2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    rw [FieldSummands093.throughWord w _ (timesTwo^[m] x) (timesTwo^[m] x) rfl,ih]
    rfl

private theorem atX {g : Ctx} (m : ℕ) (x : St g) (p q : V3) :
    ((timesTwo^[m] x).1.2 p q).1.x=2^m*(x.1.2 p q).1.x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',pow_succ]
    change ((timesTwo^[m] x).1.2 p q).1.x + ((timesTwo^[m] x).1.2 p q).1.x = _
    rw [ih]; ring

private theorem evenStart (k : Fin 5) (even : k=0 ∨ k=2 ∨ k=4) :
    returned k = timesTwo^[5] (primitive k) := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · rw [UnitReturn096.backField]
      funext p q
      by_cases e : p=site ∧ q=site
      · rcases e with ⟨rfl,rfl⟩
        rcases even with rfl|rfl|rfl <;> rfl
      · simp [Function.iterate_succ_apply',timesTwo,primitive,onlyAtJ,addField,e,zeroJ,TwoWays.jadd,nadd]
  · rfl

theorem multiple {g : Ctx} (k : Fin 5) (even : k=0 ∨ k=2 ∨ k=4)
    (w : Word Fr gTwo g) (y : St g) (go : Executes step w (returned k) y) (p q : V3) :
    (32 : ℤ) ∣ (y.1.2 p q).1.x := by
  rw [← Seeker.Pair083.reached83 w go, evenStart _ even, through]
  exact ⟨_,atX 5 _ _ _⟩

theorem noAppendUnit {g : Ctx} (k j : Fin 5) (even : k=0 ∨ k=2 ∨ k=4) (odd : j=1 ∨ j=3)
    (w : Word Fr gTwo g) (y : St g) (go : Executes step w (returned k) y) :
    y.1.2 ≠ (returned j).1.2 := by
  intro eq
  have d := multiple k even w y go site site
  rw [eq,UnitReturn096.backField] at d
  rcases odd with rfl|rfl <;> exact (by decide : ¬ ((32:ℤ) ∣ _)) d

end Astra.UnitScale096
