/-
name: APFSeeker_ReadingTheRawNumberBackFromAPhysicalClass
title: Reading the raw number back from a physical class
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 374 (Closet seeker/374), 23 December 2026, 15:05. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: listed, recover. The size of the reference is given.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheLoadingWordWithItsReferenceLanes
import Theorems.Thm_APFSeeker_For_one_preparation_the_loading_word_the_width_and_the_room_reached_are_the_same_whichever_of_the_fixed_questions_is_asked_after_it

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw374

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370 APFSib.K2OneRun Astra.MergeReread Seeker.Link371 Seeker.Find372

open APFOne (gTwo cap)

open Seeker.Raw373

variable {n : ℕ} (δ : NNReal) (C : ℕ → NNReal) (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)

open APFB01 (PhysicalState physicalClass)

open Astra.OriginalMergeScope (blocks)

/-- The only data used here are a paid physical class at a fixed width
    and the geometry of the question. -/
def listed (h : ∀ g, δ * (2 * g : ℕ) ≤ C g) (g : ℕ) :
    PhysicalState (CtM ofMarks δ C g) → Outs g :=
  Quot.lift (fun s : StM ofMarks g => readAgainst (ofMarks.outs g s.1))
    (fun x y eq => funext fun i => each_reading_is_fixed ofMarks δ C h g i x y eq)

def recover (h : ∀ g, δ * (2 * g : ℕ) ≤ C g) (j : Rd n) (k : {l : ℕ // 0 < l})
    (m : ℕ) (s : PhysicalState (CtM ofMarks δ C (rings n m))) : Fin n → ℂ :=
  point ofMarks δ C j ((blocks n m (listed δ C h _ s)).take (m-k.val),k)

end Seeker.Raw374
