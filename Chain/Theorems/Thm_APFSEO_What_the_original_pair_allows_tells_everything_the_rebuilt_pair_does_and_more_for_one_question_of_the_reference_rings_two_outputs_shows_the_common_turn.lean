/-
name: APFSEO_What_the_original_pair_allows_tells_everything_the_rebuilt_pair_does_and_more_for_one_question_of_the_reference_rings_two_outputs_shows_the_common_turn
title: What the original pair allows tells everything the rebuilt pair does and more, for one question of the reference rings two outputs shows the common turn
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What the rotating reference lets us ask" (Closet apf-seo/mobius-admission-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. reflects: equal in every original word, then equal in every rebuilt one.
 2. absolute_iff, toggled, strict: do the reference ring's outputs agree? Each quarter turn changes the answer.
 3. guarded_exchange, one_draw_budget, original_offers: the exchange and the two offers on the original.
note: Whether that question may be asked is not settled here. On the original two-ring form as wires and readings. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheQuestionOfTheReferenceRingsOwnTwoOutputs
import Theorems.Thm_APFSEO_One_original_word_for_each_word_of_the_rebuilt_pair_the_same_for_every_state_and_every_book_runs_exactly_when_it_runs
import Theorems.Thm_APFSEO_The_two_models_charge_differently_for_one_run_one_record_is_enough_if_only_the_relative_stage_is_asked_and_no_one_original_word_is_an_exchange_for_every_book
import Definitions.Def_APFSEO_TheOriginalBlockForEachHoldAndEachDraw
import Definitions.Def_APFSEO_TheExchangeAsAOneHoldWord

set_option autoImplicit false

namespace WireCheck

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open RingExperiment RawRotation

open APFMark.Inside LawsOfForm

/-- Equality of original admission on all words implies equality on the translated family. -/
theorem reflects (m : Made) (eps : NNReal) (x y : StM m 1) (z u : Mem)
    (e : encodes z (m.outs 1 x.1) x.2) (f : encodes u (m.outs 1 y.1) y.2)
    (same : ∀ v : W, follows z v ↔ follows u v) :
    CtM m eps (fun _ => eps * 2) 1 x = CtM m eps (fun _ => eps * 2) 1 y := by
  funext w
  obtain ⟨v,h⟩ := uniform_admission w
  exact propext (((h m eps _ _ e).symm.trans (same v)).trans (h m eps _ _ f))

theorem absolute_iff (z : Mem) (o : PairState) (h : tracks z o) :
    follows z absoluteTest ↔ reconstruct o = true := by
  rw [absoluteTest,check_iff,raw_out _ _ h]
  exact ⟨And.left,fun a => ⟨a,bare_total [] _⟩⟩

theorem toggled (o : PairState) : reconstruct (cknock o) = !reconstruct o := by
  change decide (xor (o (0,true)) true = xor (o (0,false)) false) =
    !decide (o (0,false) = o (0,true))
  cases o (0,false) <;> cases o (0,true) <;> rfl

/-- The distinction survives any choice of representatives satisfying encodes.
    The rebuilt quotient is blind to a common turn. The unrestricted original
    language distinguishes that turn on every input, using one fixed test. -/
theorem strict (m : Made) (eps : NNReal) (x : StM m 1) :
    let y : StM m 1 := (m.act 1 (commonHold 2) x.1,x.2)
    CtM m eps (fun _ => eps * 2) 1 y = CtM m eps (fun _ => eps * 2) 1 x ∧
    ∀ (z u : Mem), encodes z (m.outs 1 x.1) x.2 →
      encodes u (m.outs 1 y.1) y.2 → (follows u absoluteTest ↔ ¬ follows z absoluteTest) := by
  intro y
  constructor
  · have h := the_common_knock_leaves_the_object m eps (fun _ => eps * 2) 1 x
    exact congrArg (Quot.lift (fun a => CtM m eps (fun _ => eps * 2) 1 a) (fun _ _ e => e)) h
  · intro z u a b
    rw [absolute_iff _ _ b.1,absolute_iff _ _ a.1]
    change reconstruct (m.outs 1 (m.act 1 (commonHold 2) x.1)) = true ↔ _
    rw [m.acts,the_common_hold_is_the_common_knock,toggled]
    simp

/-- A single guarded exchange works for any state. It matches the same
    exchange rule before and after a successful draw. -/
theorem guarded_exchange (m : Made) (x : StM m 1) (z : Mem)
    (e : encodes z (m.outs 1 x.1) x.2) :
    follows z (program [.hold exchangeHold]) ↔
      x.2 = ∅ ∨ relative (m.outs 1 x.1) (0,false) = relative (m.outs 1 x.1) (0,true) := by
  rw [← exchange_iff,← exchange_admitted m x 1,program_runs _ _ _ _ e]
  exact ⟨fun h => ⟨h,budget _ _⟩,fun h => h.1⟩

theorem one_draw_budget (m : Made) (l : List (Hold 2)) (b : Bool) :
    CtM m 1 (fun _ => 1 * 2) 1 (seatM m 1) ⟨1,offer l b⟩ ↔
    admits m 1 (seatM m 1) l b :=
  ⟨fun h => ⟨h.1,(fixed_price 1 l b).le⟩,fun h => ⟨h.1,budget _ _⟩⟩

/-- Each of the two fixed offers can be asked at the end of either route.
    All four resulting words act on the original context. -/
theorem original_offers (b : Bool) :
    ∃ v u : W, ∀ (m : Made) (z : Mem),
      encodes z (m.outs 1 (seatM m 1).1) ∅ →
      (follows z v ↔ b = true) ∧ (follows z u ↔ b = false) := by
  obtain ⟨v,h⟩ := uniform_admission ⟨1,offer (rotating (plain2 ++ [turn])) b⟩
  obtain ⟨u,k⟩ := uniform_admission ⟨1,offer (rotating (crossed2 ++ [turn])) b⟩
  refine ⟨v,u,?_⟩
  intro m z e
  obtain ⟨_,_,_,_,_,a,c⟩ := two_ring_experiment m 1
  rw [h m 1 (seatM m 1) z e,k m 1 (seatM m 1) z e,one_draw_budget,one_draw_budget]
  exact ⟨a b,c b⟩

end WireCheck
