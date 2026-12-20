/-
APF Foundation Ledger — private research, Seeker 250
name: APFSeeker_one_continuation_class_contains_disjoint_preparation_histories
title: The two preparations of pass 249 have no common predecessor despite their identical admissions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, record 200, Origin248 and Contact249.
statement: The two preparations of pass 249 have no common predecessor despite their identical admissions. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_blank_book_and_a_common_turn_characterize_exact_reachability

set_option autoImplicit false

namespace Seeker.Ancestry250

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD rev J)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord after)
open APFSib.JointSheets
open Seeker.Sheet222 (joint eqSign)
open Seeker.Test231 (twice testWord checked finish)
open Seeker.Homes223 (toJ toN)
open Seeker.Read246
open APFTwoG.TwoWays (firstOpen jcmul)
open LawsOfForm APFOccupant.AnyRings APFOccupant.RingWords
open APFMark.Inside (Wire twoModulators runWire drawCell readsCell firstOf secondOf signZ)

open Seeker.Timing247
open Seeker.Source242 (partner everyWord fragment)
open APFOne.FieldContinuation (Tree)

open Seeker.Origin248 (bottom entrance)
open Seeker.Raw243 (headings)
open Seeker.Knock132 (heldAfter nativeRuns nativeCost)
open Seeker.Source241 (actualTurn opposed alive)
open Seeker.Five097 (canonical97)

open Seeker.Contact249
open Seeker.Origin248 (earlierSign turns counts)
open APFPaper6.TwoWaysGrid (JField)
theorem itself (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    reachable C hr (cutAt m i) m i :=
  ⟨.nil gTwo,priced C hc hr rfl⟩

theorem originalPair (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i : Bool) :
    let x := cutAt m i
    let y := cutAt m (!i)
    (∀ K, InClass K gTwo x = InClass K gTwo y) ∧
    ((startRow x).1.2 site bottom).1 = ((startRow y).1.2 site bottom).1 ∧
    table x = table y ∧ (high x ↔ ¬ high y) ∧
    reachable C hr x m i ∧ reachable C hr y m (!i) ∧
    (∀ (d : Ctx) (z : St d) (u v : Word Fr d gTwo),
      Executes step u z x → ¬ Executes step v z y) := by
  obtain ⟨g,h,_,_,a,b,r,_,k,_,same,opp⟩ := indistinguishable C hc hr m i
  obtain rfl := uniqueStart g m i a
  obtain rfl := uniqueStart h m (!i) b
  exact ⟨same,r,k,opp,itself C hc hr m i,itself C hc hr m (!i),
    fun _ _ _ _ e f => (show ∀ j : Bool, j ≠ (!j) by decide) i (oneOrigin rfl e f)⟩

theorem neither {C : NNReal} {hr : Respects C} (t m : Memory) (j i : Bool) :
    ¬ reachable C hr (entrance t j) m i := by
  rintro ⟨w,e,_,lo,_⟩
  exact noPrimitiveSource m t j i _ w e lo

theorem fixedMemory {C : NNReal} {hr : Respects C}
    {x : Room} {m : Memory} {i j : Bool}
    (p : reachable C hr x m i) (q : reachable C hr x m j) :
    cutAt m i = cutAt m j ∧ (high (cutAt m i) ↔ high (cutAt m j)) := by
  have e := (residue p).1.symm.trans (residue q).1
  exact ⟨congrArg (cutAt m) e,(residue p).2.trans (residue q).2.symm⟩

end Seeker.Ancestry250
