/-
name: APFVoid_TheRoomsBeforeAndAfterTheWriterAMemoryReplacedAndWordsThatReadNoMark
title: The rooms before and after the writer, a memory replaced, and words that read no mark
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. settingWord, controlRoom, entered, exitRoom: the words and rooms of one trial. possible: some run of the word exists.
 2. withMemory: only the memory replaced. noMarkGuard, noMarkReads: words with no mark-reading guard.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_both_clocks_reverse_the_written_field_and_leave_every_paid_future_open_together
import Definitions.Def_APFVoid_FourLanesWithTheirOwnBooksWhatTheyKeepAndTheLedgerWithTheOriginalKeys
import Theorems.Thm_APFVoid_two_lane_records_kept_by_native_makes_and_the_three_original_keys_are_five_and_the_service_follows

set_option autoImplicit false

namespace Astra.KeptSign093

open APFPaper1.Continuation APFPaper6 APFOne

open TicksBeforePair (site)

open TwoWaysGrid (onlyAtJ)

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room)

open PortFlight093 (writerAt seed)

open PortDelivery093 (start finish)

open PortSettings093 (tune tuned)

open InletControl093 (stage panel handoff command setting)

open InletRelay093 (amplitude goalField)

open Seeker.Cross261 (spin)

def settingWord (n k : Fin 4) := (tune n).append (stage k)

def controlRoom (m : Memory) (n k : Fin 4) := panel k (tuned n (start m))

def entered (m : Memory) (n k : Fin 4) := handoff (controlRoom m n k)

def exitRoom (m : Memory) (n k : Fin 4) := finish (entered m n k)

def possible {g h : Ctx} (u : Word Fr g h) (x : St g) := ∃ z, Executes step u x z

/-- Literal replacement of just the mark memory, leaving the reader's whole grid and book intact. -/
def withMemory (x : Room) (m : Memory) : Room := (x.1,m)

def noMarkGuard : {g h : Ctx} → Fr g h → Prop
  | _,_,.marks _ (.read _ _) => False
  | _,_,_ => True

def noMarkReads : {g h : Ctx} → Word Fr g h → Prop
  | _,_,.nil _ => True
  | _,_,.cons f w => noMarkGuard f ∧ noMarkReads w

end Astra.KeptSign093
