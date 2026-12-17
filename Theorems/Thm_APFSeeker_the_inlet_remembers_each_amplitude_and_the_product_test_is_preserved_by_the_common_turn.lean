/-
APF Foundation Ledger — private research, Seeker 245
name: APFSeeker_the_inlet_remembers_each_amplitude_and_the_product_test_is_preserved_by_the_common_turn
title: Matching at any sampled window requires the original field to have the right scale and product form
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242, Raw243 and Loader244.
statement: Matching at any sampled window requires the original field to have the right scale and product form. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_physical_quarter_turn_passes_through_the_entire_incoming_packet
import Definitions.Def_APFSeeker_FourIndependentIncomingAmplitudesAndTheFieldConditions

set_option autoImplicit false

namespace Seeker.Past245

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242 Seeker.Raw243
open APFPaper6.MarkWorld (SideOpen relay)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFPaper6.TwoWaysGrid (swapJ openSecondAt madeF madePairF)
open APFOne.CornerScalar (field joint num)
open Seeker.Coupling (height)
open Seeker.Loader244 (inlet demand light full)
open Seeker.Knock132 (afterMem nativeWord after)

theorem injective : Function.Injective inlet := by
  intro u v e
  have h := congrArg LoadedInlet.fly e
  unfold inlet at h
  rw [deliver,deliver] at h
  have k := congrFun (congrFun h site) site
  simp [onlyAtJ,field,joint,num,TwoWays.cmul,Num4.ext_iff] at k
  rw [Prod.ext_iff,Num4.ext_iff,Num4.ext_iff]
  omega

theorem naturalSize (x y : D) :
    sized (pairRead x y) ∧ opposed (pairRead x y) ∧ productLaw (pairRead x y) := by
  revert x y
  unfold sized axisNorm opposed productLaw
  decide +kernel

theorem invariants (p : Joint2) :
    (sized (turnJ p) ∧ opposed (turnJ p) ∧ productLaw (turnJ p)) ↔
      (sized p ∧ opposed p ∧ productLaw p) := by
  simp only [sized,axisNorm,opposed,productLaw,turnJ,turnInPlace,uTurn,qmul]
  constructor <;> rintro ⟨⟨a,b,c,d⟩,⟨e,f⟩,⟨g,h⟩⟩ <;>
    simp at a b c d e f g h ⊢ <;> refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    first | assumption | omega

end Seeker.Past245
