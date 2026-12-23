/-
name: APFVoid_NativeWordsWithNoGridMakeAndTwoRoomsWithEqualBooksAndMemories
title: Native words with no grid make, and two rooms with equal books and memories
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. clearFrag, clear: no grid make. same: equal grid books and equal memories.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheRoomsBeforeAndAfterTheWriterAMemoryReplacedAndWordsThatReadNoMark
import Theorems.Thm_APFVoid_after_the_keeper_the_two_signed_fields_are_each_others_reverse_and_no_native_word_that_reads_no_mark_tells_them_apart

set_option autoImplicit false

namespace Astra.NativeReference093

open APFPaper1.Continuation APFPaper6 APFOne

open TicksBeforePair (site)

open FiveMasks093 (masked)

open FixedReference093 (home)

open FieldContinuation (terminal)

def clearFrag : {g h : Ctx} → Fr g h → Prop
  | _,_,.grid _ (.mk ..) | _,_,.grid _ (.mkPair ..) => False
  | _,_,_ => True

def clear : {g h : Ctx} → Word Fr g h → Prop
  | _,_,.nil _ => True
  | _,_,.cons f w => clearFrag f ∧ clear w

def same {g : Ctx} (x y : St g) := x.1.1 = y.1.1 ∧ x.2 = y.2

end Astra.NativeReference093
