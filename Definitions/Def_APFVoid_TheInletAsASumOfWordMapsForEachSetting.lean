/-
name: APFVoid_TheInletAsASumOfWordMapsForEachSetting
title: The inlet as a sum of word maps, for each setting
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. fieldMap: the map for each setting.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheTwelveHopPathOfEachHeadingBetweenTheTwoPortsAndTheirSumAsAFieldMap
import Definitions.Def_APFVoid_WordsWithOneMountedInletAddedAndTheirKeptKeys
import Theorems.Thm_APFVoid_two_grid_words_of_twelve_hops_one_for_each_heading_added_carry_the_whole_joint_from_one_port_to_the_other
import Theorems.Thm_APFVoid_with_the_mounted_inlet_the_original_writer_and_keeper_run_on_both_signs_and_the_bill_is_five_just_when_the_inlet_adds_two_keys

set_option autoImplicit false

namespace Astra.WordInlet093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open APFOne.TicksBeforePair (site)

open TwoWays (Joint2 jadd jquarter quarter jcmul cmul)

open TwoWaysGrid (JField zeroJ)

open GridK4 (fadd fneg atPair GenF)

open TheK4Target (GoesWith jneg)

open Seeker.Ports093 (port93)

open InletRelay093 (Setting route)

open WordTransport093 (transfer transportAt InRing)

/-- Preserve the background and erase just the original right-port value.
    Both corrections on the following lines are generated word maps. -/
def fieldMap (s : Setting) (F : JField) : JField :=
  let right := atPair site (port93 true) id F
  let turned := atPair site (port93 true) jquarter F
  let keep := fadd F (fneg right)
  let leftIn := transfer false (atPair site (port93 false) id F)
  let leftOut := fadd keep (transfer true turned)
  let rightOut := fadd leftIn (fneg turned)
  match s with
  | .bypass => F
  | .like => fadd leftOut rightOut
  | .opposed => fadd leftOut (fneg rightOut)

end Astra.WordInlet093
