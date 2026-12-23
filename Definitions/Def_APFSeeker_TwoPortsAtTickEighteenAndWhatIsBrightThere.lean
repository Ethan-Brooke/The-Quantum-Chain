/-
name: APFSeeker_TwoPortsAtTickEighteenAndWhatIsBrightThere
title: Two ports at tick eighteen and what is bright there
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 364 (Closet seeker/364), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: port, bright. One for each table.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_the_detector_history_is_one_executed_extension_of_the_original_writer
import Theorems.Thm_APFSeeker_the_cone_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Ports364

open APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFPaper6.TwoWays

open Seeker.Native142 (value atNamed outside)

open Seeker.Link226 (table)

def port (b : Bool) : V3 := if b then ⟨0,6,4⟩ else ⟨0,6,6⟩

def bright (b : Bool) : Joint2 :=
  let v : Num4 := if b then ⟨-8,8,-8,-8⟩ else ⟨8,8,-8,8⟩
  (v,v)

end Ports364
