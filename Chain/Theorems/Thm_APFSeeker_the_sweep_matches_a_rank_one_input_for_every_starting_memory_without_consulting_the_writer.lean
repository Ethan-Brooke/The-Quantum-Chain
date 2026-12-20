/-
APF Foundation Ledger — private research, Seeker 245
name: APFSeeker_the_sweep_matches_a_rank_one_input_for_every_starting_memory_without_consulting_the_writer
title: The same fixed schedule contains a matching pair before the writer for every initial memory in the stated field sector
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242, Raw243 and Loader244.
statement: The same fixed schedule contains a matching pair before the writer for every initial memory in the stated field sector. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_native_schedule_samples_the_sixteen_cuts_and_returns_the_field_and_both_readings
import Theorems.Thm_APFSeeker_the_four_corners_need_no_mark_assignment_to_decide_whether_a_window_fits
import Theorems.Thm_APFSeeker_the_determinant_fixes_the_last_entry_and_every_ring_pair_can_reach_it

set_option autoImplicit false

namespace Seeker.Past245

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242 Seeker.Raw243
open APFPaper6.MarkWorld (SideOpen relay)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFPaper6.TwoWaysGrid (swapJ openSecondAt madeF madePairF)
open APFOne.CornerScalar (field joint num)
open Seeker.Coupling (height)
open Seeker.Loader244 (inlet demand light full)
open Seeker.Knock132 (afterMem nativeWord after)

theorem slideReach (x y z : D) (F : JField) :
    cycleOf slide (x,y,F) (z,y,F) := by
  have h : ∀ a b : D, b = a ∨ b = J a ∨ b = J (J a) ∨ b = J (J (J a)) := by decide +kernel
  simpa [cycleOf,slide] using h x z

theorem inRow (x y : D) (p : Joint2) (h : oneRow p x y) :
    ∃ v, cycleOf spin (x,y,inlet p) v ∧ correct v := by
  let s : View := (x,y,inlet p)
  rcases h with h|h|h|h
  · exact ⟨s,Or.inl rfl,congrArg inlet h⟩
  · refine ⟨spin s,Or.inr (Or.inl rfl),?_⟩
    simp only [correct,spin,s,atTurn,h]
  · refine ⟨spin (spin s),Or.inr (Or.inr (Or.inl rfl)),?_⟩
    simp only [correct,spin,s,atTurn,h]
  · refine ⟨spin (spin (spin s)),Or.inr (Or.inr (Or.inr rfl)),?_⟩
    simp only [correct,spin,s,atTurn,h]

theorem cover (p : Joint2) (hp : fits p) (x y : D) :
    ∃ v, menu (x,y,inlet p) v ∧ correct v := by
  obtain ⟨ax,o,k⟩ := hp
  obtain ⟨_,b,_,d,rfl⟩ := ax
  obtain ⟨z,r⟩ := completeRows b d y
  rw [← completeFrom _ b d rfl rfl o k] at r
  obtain ⟨v,c,e⟩ := inRow z y _ r
  exact ⟨v,⟨_,slideReach x y z _,c⟩,e⟩

theorem encounter (m : Memory) (p : Joint2) (hp : fits p) :
    ∃ t, Executes step walk (source m p) t ∧ t.1 = (source m p).1 ∧ stable t ∧
    view t = view (Return.settled (source m p)) ∧ hit walk (source m p) t := by
  obtain ⟨_,t,a,c,d,e,l⟩ := walkRun (source m p)
  let s := Return.settled (source m p)
  obtain ⟨v,i,j⟩ := cover p hp (view s).1 (view s).2.1
  have g : s.1 = (source m p).1 := (Return.pairRun Return.order _).2.2.1
  have grid : s.1.2 = inlet p := congrArg Prod.snd g
  have eq : view s = ((view s).1,(view s).2.1,inlet p) :=
    Prod.ext rfl (Prod.ext rfl grid)
  exact ⟨t,a,c,d,e,found (l v (eq.symm ▸ i)) j⟩

end Seeker.Past245
