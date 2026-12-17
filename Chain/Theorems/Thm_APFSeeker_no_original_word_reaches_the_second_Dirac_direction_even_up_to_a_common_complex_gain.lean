/-
APF Foundation Ledger — private research, Seeker 215
name: APFSeeker_no_original_word_reaches_the_second_Dirac_direction_even_up_to_a_common_complex_gain
title: No executed word from service can reach the required second direction at any typed cut for any nonzero gain
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, APFOne, Dirac walk row 1655, mirror row 1982, Seeker 213 and 214.
statement: No executed word from service can reach the required second direction at any typed cut for any nonzero gain. The original supplied trial and the shifted readings are fixed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_required_relative_direction_is_excluded_before_any_common_gain_is_chosen
import Theorems.Thm_APFSeeker_the_two_components_of_any_reached_row_split_into_a_root_three_part_and_an_integer_part
import Theorems.Thm_APFSeeker_any_nonzero_common_gain_requires_the_same_forbidden_relative_direction

set_option autoImplicit false
namespace Seeker.Return215
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madeFirstF madeSecondF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Coupling (height)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

theorem noRay {g : Ctx} (x : St g) (h : native x.1.2) (k : ℂ) (hk : k ≠ 0) :
    ¬ test (actual true 2) (sampleRow x) k := by
  intro f
  obtain ⟨p,q,e,n⟩ := target _ k hk f
  obtain ⟨c,_,a,b⟩ := parts x h
  rw [p,mul_neg,map_neg,sub_neg_eq_add,← sub_eq_add_neg] at a
  rw [q,neg_mul,map_neg,sub_neg_eq_add,← sub_eq_add_neg] at b
  exact n (excludeLine (c := c) b a e)

theorem fromAnyWord {g : Ctx} (w : Word Fr gTwo g) {x : St g}
    (e : Executes step w served x) (k : ℂ) (hk : k ≠ 0) :
    ¬ test (actual true 2) (sampleRow x) k :=
  noRay _ (afterService w e) k hk

theorem fromPrefix (b : Bool) {g : Ctx} (w : Word Fr gTwo g) {x : St g}
    (e : Executes step (Coupling.trial.append w) (launch b) x)
    (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (k : ℂ) (hk : k ≠ 0) :
    ¬ test (actual true 2) (sampleRow x) k := by
  obtain ⟨y,hit,tail⟩ := (executes_append step _ _ _ _).mp e
  have eq : y = served := (Seeker.Pair083.reached83 _ hit).symm.trans
    (Seeker.Pair083.reached83 _ (Mirror209.named C hc hr b).2.1.1)
  subst y
  exact fromAnyWord w tail k hk
end

end Seeker.Return215
