/-
APF Foundation Ledger — private research, Seeker 250
name: APFSeeker_the_two_branches_of_a_single_copy_survive_arbitrary_later_shared_turns
title: One common past followed by two companion knocks or none and the same shared turns retains both answers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, record 200, Origin248 and Contact249.
statement: One common past followed by two companion knocks or none and the same shared turns retains both answers. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_finite_sequence_of_shared_turns_preserves_the_same_sign_and_first_contact
import Theorems.Thm_APFSeeker_one_earlier_room_gives_two_opposite_second_answers_at_the_original_price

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
theorem continued (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x : Room} {w : W} {m : Memory} {i : Bool} (a : Executes step w x (cutAt m i))
    (b : Bool) (n : ℕ) :
    let s := cutAt m i
    let z := pairRoom s b
    let v := (w.append (choosePair b)).append (turns n)
    ∃ t, Executes step (turns n) z t ∧ t = cutAt t.2 i ∧ stable t ∧
      headRead t = (J^[n]) (headRead s) ∧ tag t = b ∧
      leg C hr x v t.2 i ∧ (high t ↔ b = i) := by
  intro s z v
  obtain ⟨h,_,e,_,k,_,_⟩ := fork C hc hr a b
  have w' : Executes step (w.append (choosePair b)) x z :=
    (executes_append step _ _ _ _).mpr ⟨_,a,(bothHistories s b).1.1⟩
  have r : (view z).2.1 = aim (view z).1 b := by
    obtain ⟨_,h₀,d,_⟩ := originOfPair s
    have q : (view (copiedStart s)).2.1 = (view (copiedStart s)).1 := congrArg readD d
    obtain ⟨_,_,u,f,_⟩ := companion (copiedStart s) h₀
    unfold z
    cases b
    · exact f.trans ((congrArg rev q).trans (congrArg rev u.symm))
    · exact q
  obtain ⟨t,y,d,f,g,k',p',o⟩ := afterShared C hc hr w' k h r n
  exact ⟨t,y,d,f,g.trans (congrArg (J^[n]) e),k',p',o⟩

theorem sharedSuffix (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x : Room} {w : W} {m : Memory} {i : Bool} (a : Executes step w x (cutAt m i))
    (n : ℕ) :
    let z := copiedStart (cutAt m i)
    let v := (w.append (choosePair true)).append (turns n)
    let u := (w.append (choosePair false)).append (turns n)
    ∃ t r, Executes step (turns n) z t ∧ Executes step (turns n) (delayed z) r ∧
      stable t ∧ stable r ∧ headRead t = headRead r ∧
      t.1 = r.1 ∧ ((startRow t).1.2 site bottom).1 = ((startRow r).1.2 site bottom).1 ∧
      tag t = true ∧ tag r = false ∧ (high t ↔ ¬ high r) ∧
      leg C hr x v t.2 i ∧ leg C hr x u r.2 i ∧
      history C hr x (u.append service)
        (ready (launch (packetAt (gainFor t.2 i) i))) keys 3 := by
  intro z v u
  obtain ⟨t,at',dt,ht,pt,jt,lt,ot⟩ := continued C hc hr a true n
  obtain ⟨r,ar,dr,hr',pr,jr,lr,or'⟩ := continued C hc hr a false n
  have d := pt.trans pr.symm
  have g : gainFor t.2 i = gainFor r.2 i := by rw [inputGain,inputGain,d]
  have g₀ : (cutAt t.2 i).1 = (cutAt r.2 i).1 :=
    congrArg (fun k => ((fun _ => false),inlet (packetAt k i))) g
  have grid : t.1 = r.1 :=
    (congrArg Prod.fst dt).trans (g₀.trans (congrArg Prod.fst dr).symm)
  have row := (east t).1.2.2.trans (grid.trans (east r).1.2.2.symm)
  have inv : true = i ↔ ¬ false = i := (show ∀ j : Bool, true = j ↔ ¬ false = j by decide) _
  refine ⟨t,r,at',ar,ht,hr',d,grid,?_,jt,jr,ot.trans (inv.trans (not_congr or'.symm)),lt,lr,?_⟩
  · rw [row]
  · rw [g]
    exact lr.2.2.2.2.2

end Seeker.Ancestry250
