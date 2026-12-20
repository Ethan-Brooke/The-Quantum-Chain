/-
APF Foundation Ledger — private research, Seeker 245
name: APFSeeker_the_determinant_fixes_the_last_entry_and_every_ring_pair_can_reach_it
title: Two free entries determine the whole rank-one array and have a matching row for every held second ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242, Raw243 and Loader244.
statement: Two free entries determine the whole rank-one array and have a matching row for every held second ring. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheRankOneCompletionOfTwoFreeSideEntries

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

theorem completeFrom (p : Joint2) (b d : D)
    (e : (p.1.y,p.1.z) = amp b) (f : (p.2.y,p.2.z) = amp d)
    (o : opposed p) (k : productLaw p) : p = complete b d := by
  obtain ⟨j,l⟩ := b
  obtain ⟨a,t⟩ := d
  obtain ⟨⟨u,v,x,y⟩,⟨r,s,z,h⟩⟩ := p
  cases j <;> cases l <;> cases a <;> cases t
  all_goals
    simp [complete,amp,signZ,opposed,productLaw,Num4.ext_iff] at e f o k ⊢
    obtain ⟨rfl,rfl⟩ := e
    obtain ⟨rfl,rfl⟩ := f
    obtain ⟨rfl,rfl⟩ := o
    norm_num at k ⊢
    omega

theorem completeRows : ∀ b d y : D, ∃ x : D, oneRow (complete b d) x y := by
  unfold oneRow
  decide +kernel

end Seeker.Past245
