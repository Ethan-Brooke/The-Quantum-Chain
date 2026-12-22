/-
name: APFVoid_after_the_keeper_the_two_signed_fields_are_each_others_reverse_and_no_native_word_that_reads_no_mark_tells_them_apart
title: After the keeper the two signed fields are each other's reverse, and no native word that reads no mark tells them apart
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The keeper keeps the writer's whole field, and the +4 and -4 fields are reverses, with equal books.
 2. With one memory put in both rooms, every native word runs on both or on neither.
 3. On the two actual rooms the same holds for every word with no mark-reading guard.
note: The inlet is mounted from outside: its spatial connections are assumed, and an old native word cannot supply them (FiveTrials093). A conditional apparatus, not a new input. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheRoomsBeforeAndAfterTheWriterAMemoryReplacedAndWordsThatReadNoMark
import Theorems.Thm_APFVoid_two_lane_records_kept_by_native_makes_and_the_three_original_keys_are_five_and_the_service_follows
import Definitions.Def_APFVoid_FourLanesWithTheirOwnBooksWhatTheyKeepAndTheLedgerWithTheOriginalKeys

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

/-- The keeper preserves the writer's entire localized raw grid. -/
theorem finished (x : Room) :
    (finish x).1 = (Function.update x.1.1 (TurnWriter.pairKey site) true,
      onlyAtJ site site (writerAt 2 x.1.2)) := rfl

theorem oppositeGrid (p q : Room) (book : p.1.1 = q.1.1)
    (pos : writerAt 2 p.1.2 = FixedControls093.kept 4)
    (neg : writerAt 2 q.1.2 = FixedControls093.kept (-4)) :
    (finish q).1 = (CornerScalar.state (-1,0) (finish p)).1 := by
  change (finish q).1 = ((finish p).1.1,CornerScalar.field (-1,0) (finish p).1.2)
  rw [finished,finished,pos,neg,book]
  refine Prod.ext ?_ ?_
  · rfl
  funext x y
  by_cases e : x=site ∧ y=site <;>
    simp only [onlyAtJ,CornerScalar.field,e,if_false] <;> rfl

theorem sameAtMemory {g : Ctx} (u : Word Fr gTwo g) (a b : Room)
    (op : b.1 = (CornerScalar.state (-1,0) a).1) (m : Memory) :
    possible u (withMemory b m) ↔ possible u (withMemory a m) := by
  have eq : withMemory b m = spin 2 (withMemory a m) := by
    rw [Seeker.Cross261.half]
    exact Prod.ext op rfl
  rw [eq]
  exact Seeker.Cross261.reverseRun _ _

private theorem sameGuard {g h : Ctx} (f : Fr g h) (x y : St g) (eq : x.1=y.1) (ok : noMarkGuard f) :
    runs f x ↔ runs f y := by
  cases f with
  | grid _ op => change TiedGrid.runs op x.1 ↔ TiedGrid.runs op y.1; rw [eq]
  | knockBoth => rfl
  | marks a op => cases op with
    | wire => rfl
    | read => exact False.elim ok

private theorem sameGrid {g h : Ctx} (f : Fr g h) (x y : St g) (eq : x.1=y.1) :
    (act f x).1 = (act f y).1 := by
  cases f with
  | grid _ op => exact congrArg (TiedGrid.act op) eq
  | marks => exact eq
  | knockBoth => exact congrArg (fun z : TiedGrid.St => (z.1,turnField z.2)) eq

theorem memoryFree {g h : Ctx} (u : Word Fr g h) (x y : St g)
    (eq : x.1=y.1) (ok : noMarkReads u) : possible u x ↔ possible u y := by
  induction u with
  | nil => exact ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩⟩
  | cons f w ih =>
    have decomp (s : St _) : possible (.cons f w) s ↔ runs f s ∧ possible w (act f s) := by
      constructor
      · rintro ⟨z,t,⟨guard,rfl⟩,tail⟩; exact ⟨guard,z,tail⟩
      · rintro ⟨guard,z,tail⟩; exact ⟨z,_,⟨guard,rfl⟩,tail⟩
    rw [decomp,decomp,sameGuard f x y eq ok.1,
      ih (act f x) (act f y) (sameGrid f x y eq) ok.2]

/-- All native offers on the two actual grids can differ only through the mark memory. -/
theorem noReader {g : Ctx} (u : Word Fr gTwo g) (a b : Room)
    (op : b.1 = (CornerScalar.state (-1,0) a).1) (ok : noMarkReads u) :
    possible u b ↔ possible u a := by
  exact (sameAtMemory u a b op b.2).trans (memoryFree u _ a rfl ok)

end Astra.KeptSign093
