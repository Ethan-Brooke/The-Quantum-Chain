/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-25; not gated, not reviewed)
name: APFPaper1_Enforce_MaintainsAgainst
title: A protocol maintains the side of a distinction against a class of perturbations; and a witness world of a fact and its record
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 (sha256 f9e2d9819305a6888c299ba9eb35d1d440f66387898899e5692dc50f60b0f9d2,
 read from Google Drive on 2026-11-25), line 1750: a physical distinction is a separator "for which there
 exists a finite admissible enforcement protocol maintaining the separated alternatives against admissible
 perturbations." The definition types the words "maintaining the separated alternatives against admissible
 perturbations" and nothing more. FOUNDATION_INPUTS is not consumed.
standing: one definition of what it is to maintain; and one abbreviation and five definitions that make
 up one small world used as a witness. Each is a definition, not a claim. THE DEFINITION IS THIS SEAT'S TYPING OF THE SUPPLEMENT'S
 WORDS; it is not the declared form of B02, and no declared form of an input uses it.
statement: definitions and no claim.
contents: MaintainsAgainst pert held d after: for every perturbation t of the class and every held state x,
 the state where x ends when t strikes it with the protocol at work is on the side of d that x was on.
 Witness.St: a fact and its record, two bits. Witness.pert: nothing happens, or the fact is turned over and
 the record is left. Witness.held: the fact agrees with its record. Witness.side: the fact. Witness.after:
 two protocols, one that does nothing and one that sets the fact to its record. Witness.keeps: only the
 second keeps a record.
-/
import Mathlib.Data.Set.Basic

set_option autoImplicit false
namespace APFPaper1.Enforce

/-- A protocol maintains the side of `d` against a class of perturbations: for every perturbation of the
class and every held state, the state reached with the protocol at work is on the side the held state was
on. `after t x` is where `x` ends when `t` strikes it with the protocol at work. -/
def MaintainsAgainst {X : Type*} (pert : Set (X → X)) (held : X → Prop) (d : X → Bool)
    (after : (X → X) → X → X) : Prop :=
  ∀ t ∈ pert, ∀ x, held x → d (after t x) = d x

namespace Witness

/-- The witness world: a fact and its record. -/
abbrev St : Type := Bool × Bool

/-- Its perturbations: nothing happens, or the fact is turned over and the record is left. -/
def pert : Set (St → St) := {t | t = (fun z => z) ∨ t = (fun z => (!z.1, z.2))}

/-- Held: the fact agrees with its record. -/
def held (z : St) : Prop := z.1 = z.2

/-- The side: the fact. -/
def side (z : St) : Bool := z.1

/-- Two protocols. `false` does nothing; `true` sets the fact to its record. -/
def after (q : Bool) (t : St → St) (z : St) : St := if q then ((t z).2, (t z).2) else t z

/-- Only the second keeps a record. -/
def keeps (q : Bool) : Prop := q = true

end Witness

end APFPaper1.Enforce
