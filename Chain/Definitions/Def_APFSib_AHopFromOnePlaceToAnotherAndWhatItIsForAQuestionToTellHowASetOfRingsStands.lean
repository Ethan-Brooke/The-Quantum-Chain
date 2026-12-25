/-
name: APFSib_AHopFromOnePlaceToAnotherAndWhatItIsForAQuestionToTellHowASetOfRingsStands
title: A hop from one place to another and what it is for a question to tell how a set of rings stands
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: PartsNone, Hop, knockedOn, Tells, Across, byItself. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AContextBuiltOfFormsSideBySideEachWithALineOfItsOwnAndItsPieces
import Theorems.Thm_APFSib_In_a_context_built_of_forms_each_with_a_line_of_its_own_every_form_is_a_bare_mark_or_a_ring_and_the_ends_hold_on_each_piece_that_is_of_rings

set_option autoImplicit false

namespace APFSib.Joined

open APFSib.EveryContext APFSib.FewerMoves APFSib.FromMarks APFSib.FromForms APFSib.RingsFromTheKnock

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable Matrix

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFBuilder.AddedUp

section Hops

variable {S J : Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J] {C : Forms S J}

/-- a run parts no families that read alike -/
def PartsNone (C : Forms S J) (u : List C.Step) : Prop := ∀ P P' : List C.X, AlikeM C.toMarks P P' → AlikeM C.toMarks (P.map (C.run u)) (P'.map (C.run u))

/-- **A hop from `p`'s place to `q`'s:** a run that carries what `p` read to `q`, that can be hopped back, and neither way parts families that read alike. It goes with the common
knock. Nothing is said of what comes back to `p`, or of the other marks. -/
structure Hop (C : Forms S J) (p q : S) where
  go : List C.Step
  back : List C.Step
  carries : ∃ s, ∀ x, C.reads (C.run go x) q = xor (C.reads x p) s
  undone : ∀ x, C.reads (C.run back (C.run go x)) = C.reads x
  parts : PartsNone C go
  parts_back : PartsNone C back
  goes : ∀ x y, C.reads y = C.reads (C.run (every_line C) x) → C.reads (C.run go y) = C.reads (C.run (every_line C) (C.run go x))

end Hops

variable {n : ℕ}

/-- every ring of a set knocked `k` times, and no other -/
def knockedOn (P : Fin n → Prop) [DecidablePred P] (k : ℕ) (o : Outs n) : Outs n := fun q => if P q.1 then doneTo (holdsOf (round n k)) o q else o q

/-- **Something can tell how a set of rings stands to the rest:** a question made of the context's own holds pays otherwise, on some family, when every ring of the set is knocked and no
other -/
def Tells (A : Set (List (RMove n))) (eps : ℝ) (T : Outs n → List (Hold n)) (P : Fin n → Prop) [DecidablePred P] : Prop :=
  ∃ (S : List (List (RMove n))) (L k : ℕ) (Q : List (Outs n)), There A S ∧ paidAt eps T L (Q.map (knockedOn P k)) S ≠ paidAt eps T L Q S

/-- **Some hold carries across** between the set and the rest -/
def Across (A : Set (List (RMove n))) (P : Fin n → Prop) : Prop := ∃ w ∈ A, ∃ a b, ract w a b ≠ 0 ∧ ¬(P a ↔ P b)

/-- one ring's number by itself: two readings merged, alike on that ring and the reverse of one another on the rest -/
def byItself (r : Fin n) (x y : Bool) : List (Outs n) :=
  [fun q => if q.2 then y else x, fun q => if q.1 = r then (if q.2 then y else x) else !(if q.2 then y else x)]

end APFSib.Joined
