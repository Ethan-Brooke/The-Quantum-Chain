/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_PartsWithoutSides
title: The eight parts of a joined pair read with their sides left out, and a book in which each part has one record of its own
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_SidesOfAJoinedPair (pass 83). The pull-back seat's Def_APFPaper5_K1_PartyScore
 (keepsB: the keeping rule of a book of records), read first. The author's word of 2026-11-19 20:05 HST:
 "Proceed, let’s deal with the mismatch also".
status: SUPPLIED. Reading the eight parts with their sides left out is this seat's way of giving the
 spine path's K2 a profile that has no side. The book of own records is this seat's: the grid world has
 no record on file, and nothing here says a part of a way's number has one.
statement: partsRead f reads each of the eight parts through a function of one number. sizesReal is the
 eight parts with their sides left out (absolute values). weightsReal is the eight parts squared.
 ownRecordMark lists each part against one record, its own. noJointRecord says no record of the book is
 a joint one. unitCost gives every record one unit. unevenCost gives the first part's record two units
 and every other one unit.
-/
import Definitions.Def_APFPaper6_SidesOfAJoinedPair

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- The eight parts of a joined pair, each read through a function of one number. -/
def partsRead (f : ℝ → ℝ) (ψ : Num4 × Num4) : Fin 8 → ℝ := fun i => f (partsReal ψ i)

/-- The sizes of the eight parts: each part with its side left out. -/
def sizesReal (ψ : Num4 × Num4) : Fin 8 → ℝ := partsRead (fun t => |t|) ψ

/-- The weights of the eight parts: each part squared. -/
def weightsReal (ψ : Num4 × Num4) : Fin 8 → ℝ := partsRead (fun t => t ^ 2) ψ

/-- The book of own records: each part is listed against one record, its own. -/
def ownRecordMark : Fin 8 → Fin 8 → Bool := fun i a => decide (i = a)

/-- No record of the book is a joint record. -/
def noJointRecord : Fin 8 → Bool := fun _ => false

/-- Every record costs one unit. -/
def unitCost : Fin 8 → ℝ := fun _ => 1

/-- The first part's record costs two units and every other record one. -/
def unevenCost : Fin 8 → ℝ := fun a => if a = 0 then 2 else 1

end APFPaper6.TurnRule3
