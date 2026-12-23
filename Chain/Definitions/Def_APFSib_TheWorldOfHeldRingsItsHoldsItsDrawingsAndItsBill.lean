/-
name: APFSib_TheWorldOfHeldRingsItsHoldsItsDrawingsAndItsBill
title: The world of held rings: its holds, its drawings and its bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research (MSG Sib 656 and 657), 21 December 2026, 22:21 and 22:29 Pacific; research, carried under record 196.
 Definitions are placed apart from theorems. One bound name, a capital letter that the gate keeps apart, is written Un.
 No statement is changed otherwise.
status: definitions only.
statement: in words.
 1. Rd, St, Hold, Fr, step: the readings, the states, a hold, a fragment, and when one runs.
 2. Rec, recOf, keptFrag, resource, calibration, drawAll, drawn: what is kept, what it costs, and words of drawings. Ct: what can
    follow.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_record_193_on_n_held_rings_a_rearrangement_of_the_outputs_respects_the_common_knock_exactly_when_it_is_a_ring_permutation_with_each_ring_knocked_so_it_reaches_record_144s_moves
import Definitions.Def_APFSib_AContextOfHeldRingsWhatARecordAllowsAFamilyThatIsEverythingAndWhatK1AsksOfAScore
import Theorems.Thm_APFSib_in_a_context_of_held_rings_all_it_tells_apart_is_read_off_its_rings_against_one_of_them_and_an_occupant_of_B06_there_has_K1s_typed_form_on_its_own_records

set_option autoImplicit false

namespace APFSib.HeldRingWorld

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish

/-- The readings of context `g`: the outputs of rings 1 to `g`, read against ring 0. -/
abbrev Rd (g : ℕ) := Fin g × Bool

/-- A state: the outputs of the `g + 1` rings, and the readings whose records are kept (marks that stay drawn). -/
abbrev St (g : ℕ) := Outs (g + 1) × Finset (Rd g)

/-- A hold: ring `r` takes ring `σ r`'s outputs, knocked as `(b r, c r)` says. -/
structure Hold (n : ℕ) where
  σ : Equiv.Perm (Fin n)
  b : Fin n → Bool
  c : Fin n → Bool

def Hold.act {n : ℕ} (h : Hold n) : Outs n → Outs n := mono h.σ h.b h.c

/-- A fragment: a hold of the context's rings, or the drawing of one reading. -/
inductive Fr : ℕ → ℕ → Type
  | hold {g : ℕ} (h : Hold (g + 1)) : Fr g g
  | draw {g : ℕ} (o : Rd g) : Fr g g

/-- A record's name: the ring read, and which output. -/
abbrev Rec : ℕ → Type := fun _ => ℕ × Bool

def recOf {g : ℕ} (o : Rd g) : ℕ × Bool := (o.1.val, o.2)

/-- A hold runs where it changes no reading whose record is kept, and keeps no record. A reading is drawn where it
reads marked, and its mark stays. -/
def step : (g h : ℕ) → Fr g h → St g → St h → Prop
  | _, _, Fr.hold h, x, y => y = (h.act x.1, x.2) ∧ ∀ o ∈ x.2, readAgainst y.1 o = readAgainst x.1 o
  | _, _, Fr.draw o, x, y => y = (x.1, insert o x.2) ∧ readAgainst x.1 o = true

def keptFrag : (g h k : ℕ) → Fr h k → Finset (Rec g)
  | _, _, _, Fr.hold _ => ∅
  | _, _, _, Fr.draw o => {recOf o}

def resource (g : ℕ) (w : WordFrom Fr g) : Finset (ℕ × Bool) := keptByFragments (Rec := Rec) keptFrag g w.2

/-- Epsilon for each record kept, and nothing else. -/
noncomputable def calibration (eps : NNReal) (_ : ℕ) (s : Finset (ℕ × Bool)) : NNReal := eps * s.card

variable (eps : NNReal) (C : ℕ → NNReal)

abbrev Ct (g : ℕ) := Cont step resource (calibration eps) C g

/-- The word of the drawings of a list of readings. -/
def drawAll {g : ℕ} : List (Rd g) → Word Fr g g
  | [] => Word.nil g
  | o :: l => Word.cons (Fr.draw o) (drawAll l)

/-- What a word draws. -/
def drawn : {g h : ℕ} → Word Fr g h → Finset (Rd g)
  | _, _, Word.nil _ => ∅
  | _, _, Word.cons (Fr.hold _) w => drawn w
  | _, _, Word.cons (Fr.draw o) w => insert o (drawn w)

variable (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

end APFSib.HeldRingWorld
