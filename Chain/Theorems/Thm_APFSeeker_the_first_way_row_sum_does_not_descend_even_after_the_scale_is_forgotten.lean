/-
APF Foundation Ledger — private research, Seeker 246
name: APFSeeker_the_first_way_row_sum_does_not_descend_even_after_the_scale_is_forgotten
title: A single first way operation of the K4 data type separates earlier real representatives of one physical class
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33 Q4C, K4 row 2272, Seeker 231 and 245, records 196, 198 and 214.
statement: A single first way operation of the K4 data type separates earlier real representatives of one physical class. Original world supplied. Comparisons on the declared cuts only.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_BeforeAndAfterTheSameTwoChecksAtAFixedCut

set_option autoImplicit false

namespace Seeker.Read246

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFMark.Inside (signZ)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242 Seeker.Raw243 Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord)
open APFSib.JointSheets
open Seeker.Sheet222 (joint)
open Seeker.Test231 (twice testWord checked finish nextCut lastCut)
open Seeker.Homes223 (toJ toN)

open APFTwoG.TwoWays (firstOpen actFirst cmul jcmul)
open APFTwoG (NumG gadd)

/-- Scale is invisible to this question on both representatives, including
after transport to the actual focused gain. -/
theorem sumTest (a b : ℤ) (h : (a,b) ≠ (0,0)) (i : Bool) :
    firstOpen true (merge (jcmul a b (toJ (factors i i)))) ↔ i = true := by
  cases i <;> simp [firstOpen,merge,actFirst,jcmul,cmul,gadd,toJ,toN,factors,pairOf,
    TwoWays.cmul,NumG.ext_iff]
  grind

theorem answerIff (i : Bool) : answer (factors i i) ↔ i = true := by
  cases i <;> simp [answer,firstOpen,merge,actFirst,gadd,cmul,toJ,toN,factors,pairOf,
    TwoWays.cmul,NumG.ext_iff]

theorem separation (C : NNReal) (m : Memory) :
    Return.cls C (source m (factors false false)) = Return.cls C (source m (factors true true)) ∧
    ¬ answer (factors false false) ∧ answer (factors true true) :=
  ⟨oldEq C m false,fun h => Bool.false_ne_true ((answerIff false).mp h),(answerIff true).mpr rfl⟩

theorem noClassRead (C : NNReal) (m : Memory) :
    ¬ ∃ read : _ → Prop, ∀ i : Bool,
      read (Return.cls C (source m (factors i i))) ↔ answer (factors i i) := by
  rintro ⟨read,h⟩
  obtain ⟨e,u,v⟩ := separation C m
  have a := (h true).mpr v
  exact u ((h false).mp (e.symm ▸ a))

end Seeker.Read246
