/-
name: APFVoid_WordsOfMarkActsAloneAndARoomWithItsGridReplaced
title: Words of mark acts alone, and a room with its grid replaced
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. markFrag, marks: a fragment, or a word, of mark acts alone. grid: a room with another grid state.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheSecondRingsDisplayAndTheTwoCrossingsOfIt
import Theorems.Thm_APFVoid_one_calibration_from_any_memory_shows_the_second_ring_and_two_crossings_put_the_signed_coefficient_on_the_lower_heading

set_option autoImplicit false

namespace Astra.DisplayReplay093

open APFPaper1.Continuation APFOne

def markFrag : {g h : Ctx} → Fr g h → Bool
  | _,_,.marks .. => true
  | _,_,_ => false

def marks : {g h : Ctx} → Word Fr g h → Bool
  | _,_,.nil _ => true
  | _,_,.cons f w => markFrag f && marks w

def grid {g : Ctx} (J : APFPaper6.TiedGrid.St) (s : St g) : St g := (J,s.2)

end Astra.DisplayReplay093
