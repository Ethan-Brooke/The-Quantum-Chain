/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_OneProfileForTwoHistoriesAndAToyWorldWithAMergeACarryAndAProbe
title: One profile for two histories; and a toy world with a merge, a carry and a probe
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 08:37: "I think we should lean into this heart. This is APF at its core.
 Let's figure this all out and write it up into a fucking solid thesis."; 08:57: "Let's draft in Tex". Seeker 271
 (Closet df9a227): on the trial a fresh slot carries part of the difference past the write at 4ε, and a positive
 make with a reread of the same address reads it at 5ε. Closet 9063091: completeness at capacity.
status: SUPPLIED definitions, this seat's, in the master's general setting of words (APFPaper1.Continuation).
 Nothing is derived from the inputs.
statement: in words.
 1. SameProfile: two histories from one state whose every continuation is in the class of record for the one
    exactly when it is for the other. By B01 read through call 7, such histories are one object at that capacity.
 2. A toy world with eight states and six steps. From the start, step A goes to state 1 and step B to state 2,
    each keeping records 0 and 1. The merge takes state 1 or 2 to state 3, keeping record 2. The mark takes
    state 1 to 4 and state 2 to 5, keeping record 3. The second merge takes state 4 to 6 and state 5 to 7,
    keeping record 2. The probe, at state 6 only, keeps record 4 and stays. ladderWord lists a word's steps;
    ladderResource is what it keeps.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_OneRecordACalibrationTwoHistoriesWithOneEndAndACapacityFilled

set_option autoImplicit false

namespace APFSib.PriceLadder

open APFPaper1.Continuation APFSib.CompletenessAtCapacity

/-- 1. Two histories with one profile at a capacity. -/
def SameProfile {Context : Type} {Frag : Context → Context → Type} {Raw : Context → Type}
    {Rec : Context → Type}
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → Finset (Rec g)) (cap : Context → NNReal)
    {g : Context} (x0 : Raw g) (a b : Word Frag g g) : Prop :=
  ∀ (k : Context) (u : Word Frag g k),
    Cont step resource (fun g s => cardCal g s) cap g x0 ⟨k, a.append u⟩ ↔
      Cont step resource (fun g s => cardCal g s) cap g x0 ⟨k, b.append u⟩

/-- 2. The toy world's steps. -/
def ladderStep (_ _ : Unit) (f : Fin 6) (x y : Fin 8) : Prop :=
  (f = 0 ∧ x = 0 ∧ y = 1) ∨ (f = 1 ∧ x = 0 ∧ y = 2) ∨ (f = 2 ∧ (x = 1 ∨ x = 2) ∧ y = 3) ∨
    (f = 3 ∧ ((x = 1 ∧ y = 4) ∨ (x = 2 ∧ y = 5))) ∨ (f = 4 ∧ ((x = 4 ∧ y = 6) ∨ (x = 5 ∧ y = 7))) ∨
    (f = 5 ∧ x = 6 ∧ y = 6)

def ladderKeep (f : Fin 6) : Finset (Fin 5) :=
  if f = 2 then {2} else if f = 3 then {3} else if f = 4 then {2} else if f = 5 then {4} else {0, 1}

def ladderRes : {g h : Unit} → Word (fun (_ _ : Unit) => Fin 6) g h → Finset (Fin 5)
  | _, _, Word.nil _ => ∅
  | _, _, Word.cons f w => ladderKeep f ∪ ladderRes w

def ladderResource (g : Unit) (w : WordFrom (fun (_ _ : Unit) => Fin 6) g) : Finset (Fin 5) := ladderRes w.2

def ladderWord (l : List (Fin 6)) : Word (fun (_ _ : Unit) => Fin 6) () () :=
  l.foldr (fun f w => Word.cons f w) (Word.nil ())

end APFSib.PriceLadder
