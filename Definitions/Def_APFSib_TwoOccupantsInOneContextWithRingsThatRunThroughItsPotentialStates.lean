/-
name: APFSib_TwoOccupantsInOneContextWithRingsThatRunThroughItsPotentialStates
title: Two occupants in one context, with rings that run through its potential states
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10 from one context, Closet 06955c303, 23 December 2026, on the author's word to him of 07:47, "yes - but i want p10 derived"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 InOneContext: every combination of sides is held by some potential state, a ring of each of the two runs through every potential state, a record tells of a ring what is so of its potential state, and rings no
 record tells apart are one. NothingMore: the two headings are all the distinctions there. stepOf, ownHold: a step of all that is one's own.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AFamilyOfReadingsOfTwoRingsReadAsANumberAndOneOfFourRingsReadAsAJointOfTwo
import Theorems.Thm_APFSib_the_four_rings_of_one_context_held_as_pairs_of_its_two_members_read_pairOf_and_a_step_of_either_is_the_one_quarter_turn_of_whatever_joint_it_reads

set_option autoImplicit false

namespace APFSib.OneRingForEachCombination

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.OneContextIsP10

open APFPaper6.TurnRule3 (Num4)

open APFPaper6.TwoWays (Joint2 pairOf cmul jquarter quarter)

variable {m n : ℕ} {Pot Ring K V : Type*}

/-- The two in one context. `Pot` is its potential states, `Ring` its held rings, `through r` the potential state that ring
`r` runs through, and `ρ k r` what record `k` tells of ring `r`. -/
structure InOneContext (side₁ : Pot → Fin m) (side₂ : Pot → Fin n) (through : Ring → Pot) (first second : Ring → Prop)
    (ρ : K → Ring → V) : Prop where
  /-- B02: every combination of sides is held by some potential state -/
  B02 : ∀ i j, ∃ p, side₁ p = i ∧ side₂ p = j
  /-- the basement: a held state runs through the potential states of its context. The first's does -/
  runs₁ : ∀ p, ∃ r, first r ∧ through r = p
  /-- and the second's does, in the same context -/
  runs₂ : ∀ p, ∃ r, second r ∧ through r = p
  /-- B06: every record is the record of a distinction, and a distinction has its side at each potential state -/
  B06 : ∀ k, ∃ d : Pot → V, ∀ r, ρ k r = d (through r)
  /-- B01: objects no record tells apart are one -/
  B01 : ∀ r s, (∀ k, ρ k r = ρ k s) → r = s

variable {side₁ : Pot → Fin m} {side₂ : Pot → Fin n} {through : Ring → Pot} {first second : Ring → Prop} {ρ : K → Ring → V}

/-- the combination of sides that a ring is at -/
def combo (side₁ : Pot → Fin m) (side₂ : Pot → Fin n) (through : Ring → Pot) (r : Ring) : Fin m × Fin n :=
  (side₁ (through r), side₂ (through r))

/-- Nothing more: the two headings are all the distinctions there, so potential states alike in both are one. -/
def NothingMore (side₁ : Pot → Fin m) (side₂ : Pot → Fin n) : Prop := ∀ p q, side₁ p = side₁ q → side₂ p = side₂ q → p = q

/-- One's own step: everything that is its own takes its step, and everything else stays where it is (record 247).
`u r` is ring `r`'s own step, whatever that is. -/
noncomputable def stepOf {S : Type*} (own : Ring → Prop) (u : Ring → S → S) (x : Ring → S) : Ring → S :=
  fun r => by classical exact if own r then u r (x r) else x r

/-- a step of all that is one's own, as a hold of the context: a knock of each ring that is its own -/
noncomputable def ownHold (e : Ring ≃ Fin (m * n)) (own : Ring → Prop) : Hold (m * n) := by
  classical exact ⟨1, fun r => decide (own (e.symm r)), fun r => decide (own (e.symm r))⟩

end APFSib.OneRingForEachCombination
