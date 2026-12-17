/-
APF Foundation Ledger — private research, Seeker 245
name: APFSeeker_the_two_knock_comparisons_are_actual_prefixes_of_one_word
title: A comparison remains attached to its executed window under both concatenations
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242, Raw243 and Loader244.
statement: A comparison remains attached to its executed window under both concatenations. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheCommonSweepOfTheTwoKnockWindowsOnTheOriginalTrial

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

theorem along {w v : W} {s t u : Room} {d : View} (h : seen w s t d)
    (e : Executes step v t u) : seen (w.append v) s u d := by
  obtain ⟨a,b,x,y,rfl,p,k,r,i,j,l,q,z⟩ := h
  exact ⟨a,b.append v,x,y,by rw [Word.append_assoc,Word.append_assoc],p,k,r,i,j,l,q,
    (executes_append step _ _ _ _).mpr ⟨t,z,e⟩⟩

theorem afterPrefix {w v : W} {s t u : Room} {d : View} (e : Executes step w s t)
    (h : seen v t u d) : seen (w.append v) s u d := by
  obtain ⟨a,b,x,y,rfl,p,k,r,i,j,l,q,z⟩ := h
  exact ⟨w.append a,b,x,y,(Word.append_assoc _ _ _).symm,
    (executes_append step _ _ _ _).mpr ⟨t,e,p⟩,k,r,i,j,l,q,z⟩

theorem link {w v : W} {f g : View → View} {p q : View → View → Prop}
    (h : visits w f p) (k : visits v g q) :
    visits (w.append v) (fun x => g (f x)) (fun x a => p x a ∨ q (f x) a) := by
  refine ⟨by rw [charge_append]; exact Finset.union_subset h.1 k.1,?_⟩
  intro s hs
  obtain ⟨t,e,ht,b,c,d⟩ := h.2 s hs
  obtain ⟨u,i,hu,r,j,l⟩ := k.2 t ht
  refine ⟨u,(executes_append step _ _ _ _).mpr ⟨t,e,i⟩,hu,by rw [r,b],j.trans c,?_⟩
  rintro a (m|m)
  · exact along (d a m) i
  · rw [← b] at m
    exact afterPrefix e (l a m)

theorem fourVisits {w : W} {f : View → View} {l : View → View → Prop}
    (h : visits w f l) (round : ∀ s, f (f (f (f s))) = s) :
    visits (four w) id (allFour f l) := by
  have j := link h (link h (link h h))
  refine ⟨j.1,?_⟩
  intro s hs
  obtain ⟨t,e,u,p,b,z⟩ := j.2 s hs
  refine ⟨t,e,u,p.trans (round _),b,?_⟩
  rintro a ⟨x,r,k⟩
  apply z
  rcases r with rfl|rfl|rfl|rfl <;> tauto

theorem found {w : W} {s t : Room} {v : View} (h : seen w s t v) (c : correct v) :
    hit w s t := by
  obtain ⟨a,b,u,z,e,p,k,rfl,f,g,l,q,t⟩ := h
  exact ⟨a,b,u,z,e,p,k,f,g,l,by rw [q]; exact c,t⟩

end Seeker.Past245
