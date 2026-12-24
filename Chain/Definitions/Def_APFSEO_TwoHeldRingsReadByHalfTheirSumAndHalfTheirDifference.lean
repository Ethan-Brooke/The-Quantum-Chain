/-
name: APFSEO_TwoHeldRingsReadByHalfTheirSumAndHalfTheirDifference
title: Two held rings read by half their sum and half their difference
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can two APF rings carry a coherent half-flip?" (Closet apf-seo/mobius-two-rings-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Raw, OutputForm, direct, same, opposite, decode, encode, readPair, slot, rawMap, SwapsTwice, second, invert, fromScores. A raw state of two rings, its phases, the two references, the turn of the second ring and the crossing.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Tactic.FinCases
import Definitions.Def_APFSEO_TheTwoChannelsOfTheStripAndALinearStepThatTakenTwiceIsTheExchange
import Definitions.Def_APFSEO_FourTestsThatScoreFourPreparationsApart
import Theorems.Thm_APFAuditor_with_the_holds_of_a_test_fixed_before_the_preparation_one_greatest_draw_is_admitted_and_its_bill_is_the_score_less_half_of_the_whole
import Theorems.Thm_APFSEO_If_one_linear_step_taken_twice_exchanges_two_channels_with_a_sign_or_none_each_channel_goes_half_and_half_at_the_middle_and_a_crossing_put_in_there_changes_the_end
import Theorems.Thm_APFSEO_Four_preparations_told_apart_by_four_tests_in_equal_and_separate_scores_need_at_least_four_records_whatever_real_table_stands_between

set_option autoImplicit false

namespace TwoRingStudy

open APFSib.MobiusOccupant.ContextHoldReach

open APFOccupant.StripForm MobiusStudy Complex

abbrev Raw := Outs 2

/-- Necessary output-level conditions. The remaining P2 clauses are not inferred. -/
def OutputForm (F : Raw → Raw) : Prop :=
  (∃ π s, F = rearr π s) ∧ Respects F

/-- The original two phases, in their given order. -/
def direct (o : Raw) : Ket := (phases o 0, phases o 1)

def same : Raw := fun _ => false

def opposite : Raw := fun p => decide (p.1 = 1)

/-- The two readers are linear inverses. The denominator is a calibration of
    the two reference readings, not a physical half-knock operation. -/
noncomputable def decode : Op where
  toFun z := ((z.1 + z.2) / 2, (z.1 - z.2) / 2)
  map_add' x y := by apply Prod.ext <;> dsimp <;> ring
  map_smul' c x := by apply Prod.ext <;> simp <;> ring

def encode : Op where
  toFun z := (z.1 + z.2, z.1 - z.2)
  map_add' x y := by apply Prod.ext <;> dsimp <;> ring
  map_smul' c x := by apply Prod.ext <;> simp <;> ring

noncomputable def readPair (o : Raw) : Ket := decode (direct o)

/-- Read one slot of an ordered pair. -/
def slot (j : Fin 2) (x : Ket) : ℂ := if j = 0 then x.1 else x.2

def rawMap (σ : Equiv.Perm (Fin 2)) (u : Fin 2 → ℂ) : Op where
  toFun z := (u 0 * slot (σ 0) z, u 1 * slot (σ 1) z)
  map_add' v w := by
    apply Prod.ext <;> simp [slot] <;> split <;> ring
  map_smul' a v := by
    apply Prod.ext <;> simp [slot] <;> split <;> ring

/-- Just two calibrated endpoint trials, for one fixed physical output map. -/
def SwapsTwice (F : Raw → Raw) : Prop :=
  readPair (F (F same)) = ket1 ∧ readPair (F (F opposite)) = ket0

/-- This is the actual two-ring output operation: leave ring 0 alone and
    knock ring 1 once. Its two signs are exchanged with one crossing. -/
def second : Raw → Raw := mono 1 (fun j => decide (j = 1)) (fun j => decide (j = 1))

/-- Exchange both rings and negate both of their phases. -/
def invert : Raw → Raw := mono (Equiv.swap 0 1) (fun _ => false) (fun _ => true)

/-- Reference scores supply a real and an imaginary part for each channel.
    The normalization is the observed score of the in-phase probe with itself. -/
noncomputable def fromScores (S : Raw → Raw → ℝ) (o : Raw) : Ket :=
  (⟨S same o, S (cknock same) o⟩ / (S same same : ℂ),
   ⟨S opposite o, S (cknock opposite) o⟩ / (S same same : ℂ))

end TwoRingStudy
