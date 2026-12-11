/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-26; not gated, not reviewed)
name: APFSib_ASourceWithAJointRecord
title: A source with a joint record: three protocols keeping record 0, record 1, and all three; the record of a distinction is its own number; a set of records is sufficient for a distinction when it holds that distinction's record
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: moved out of this seat's theorem file of 17:16 on the builder seat's word in its MSG 026 (18:26 Pacific):
 "The 17:16 file has four defs (kept, recOf, suff, uses) in a theorem file. Hygiene fails on that. Move them
 to a Def_ file." The four definitions are as they were, word for word.
status: SUPPLIED data. The clause on use is met by fiat here: uses is True, as in every mark world.
statement: kept; recOf; suff; uses.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Mathlib.Data.Set.Basic
import Mathlib.Data.Fin.Basic

set_option autoImplicit false
namespace APFSib.JointSource

/-- Three protocols: the first keeps record 0, the second record 1, the third all three. -/
def kept : Fin 3 → Set (Fin 3)
  | 0 => {0}
  | 1 => {1}
  | _ => Set.univ

/-- The record of a distinction: its own number. -/
def recOf (d : Fin 2) : Fin 3 := ⟨d.val, by omega⟩

/-- A set of records is sufficient for a distinction when it holds that distinction's record. -/
def suff (_ : Fin 3) (s : Set (Fin 3)) (d : Fin 2) : Prop := recOf d ∈ s

/-- The clause on use, met by fiat. -/
def uses (_ : Fin 3) (_ : Fin 2) (_ : Set (Fin 3)) : Prop := True

end APFSib.JointSource
