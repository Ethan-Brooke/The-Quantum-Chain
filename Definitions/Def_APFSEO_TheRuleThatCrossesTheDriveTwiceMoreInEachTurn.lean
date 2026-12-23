/-
name: APFSEO_TheRuleThatCrossesTheDriveTwiceMoreInEachTurn
title: The rule that crosses the drive twice more in each turn
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Common rotation of the raw form" (Closet apf-seo/time-common-rotation-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: along, inner, detour, station, gateIndex. And its seven stations.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ARuleOfThePresentStateAndAReturnWithOneCrossingOfTheDrive
import Theorems.Thm_APFSEO_If_a_ring_goes_by_a_rule_of_its_present_state_and_from_every_settled_start_comes_to_rest_with_its_drive_crossed_a_single_time_the_rule_is_the_ordinary_turn_of_five_steps

set_option autoImplicit false

namespace RawOrbit

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion CompletionStudy

/-- Recognise the four phases of a particular gate configuration.
    Neither a counter nor the launch is available to this rule. -/
def along (g : St → St) (x : St) : Bool :=
  decide (x = g z0 ∨ x = g z1 ∨ x = g z2 ∨ x = g z3)

/-- Leave the two input gates alone at the selected intermediate cut. -/
def inner (x : St) : St :=
  (x.1,fun j => if j = 0 ∨ j = 4 then x.2 j else eightStep x.1 x.2 j)

def detour (x : St) : St :=
  if held x then flip x
  else if along (pulse 1) x then flip x
  else if along (fun a => flip (pulse 2 a)) x then flip x
  else if along (fun a => flip (pulse 1 a)) x then inner x
  else refresh x

def station (a : St) : ℕ → St
  | 0 => a
  | 1 => pulse 0 a
  | 2 => pulse 1 a
  | 3 => flip (pulse 1 a)
  | 4 => flip (pulse 2 a)
  | 5 => pulse 2 a
  | 6 => pulse 3 a
  | _ => knock a

/-- After inserting two drive flips, the entire gate sequence (after
    deleting duplicates) agrees with the uninterrupted one. -/
def gateIndex : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 3
  | 5 => 3
  | 6 => 4
  | _ => 5

end RawOrbit
