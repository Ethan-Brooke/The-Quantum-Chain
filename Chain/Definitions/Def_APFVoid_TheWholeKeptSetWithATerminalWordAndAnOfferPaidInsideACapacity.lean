/-
name: APFVoid_TheWholeKeptSetWithATerminalWordAndAnOfferPaidInsideACapacity
title: The whole kept set with a terminal word, and an offer paid inside a capacity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. spent, paidOffer: the kept set, and an offer that runs and fits. prepared: a trial set, run and served.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_native_reread_after_the_keeper_recovers_only_the_same_positive_entry
import Definitions.Def_APFVoid_TheRoomsBeforeAndAfterTheWriterAMemoryReplacedAndWordsThatReadNoMark
import Theorems.Thm_APFVoid_after_the_keeper_the_two_signed_fields_are_each_others_reverse_and_no_native_word_that_reads_no_mark_tells_them_apart

set_option autoImplicit false

namespace Astra.KeeperBill093

open APFPaper1.Continuation APFPaper6 APFOne

open TicksBeforePair (site)

open OccupiedFlight (charge charge_append)

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord)

open Seeker.Derivation (sameWord)

open Seeker.TwoHomes145 (readHome)

open PortDelivery093 (start finish)

open InletControl093 (stage panel command setting handoff)

open InletRecords093 (ledger oldKey meters LedgerKey)

open KeptSign093

noncomputable def spent {g : Ctx} (w : LocalWord) (u : Word Fr gTwo g) :=
  ledger w ∪ (charge u).map oldKey

def paidOffer {g : Ctx} (K : ℕ) (w : LocalWord) (u : Word Fr gTwo g) (s : Room) : Prop :=
  possible u s ∧ (spent w u).card ≤ K

/-- The shared calibration actually works at both active settings. -/
def prepared (m : Memory) (n k : Fin 4) : Prop :=
  charge (settingWord n k) ⊆ keys ∧
  Executes InletTrial093.stepX (InletTrial093.finishWord (settingWord n k)) (start m) (exitRoom m n k) ∧
  (entered m n k).1.1 = (start m).1.1 ∧
  PortFlight093.writerAt 2 (entered m n k).1.2 = FixedControls093.kept (InletRelay093.amplitude (setting k)) ∧
  (∀ i, InletRecords093.after (controlRoom m n k).1.2 i = InletRecords093.after PortFlight093.seed i) ∧
  command (controlRoom m n k) = setting k

end Astra.KeeperBill093
