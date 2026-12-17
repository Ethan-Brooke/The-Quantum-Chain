/-
APF Foundation Ledger — private research, Seeker 244
name: APFSeeker_different_raw_memories_cannot_control_the_one_tick_answer_on_a_shared_incoming_grid
title: Two different memories cannot switch even the one tick answer at a full live focus from a common grid
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242 and Raw243.
statement: Two different memories cannot switch even the one tick answer at a full live focus from a common grid. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_different_words_do_not_help_even_if_only_the_full_continuation_classes_are_required

set_option autoImplicit false

namespace Seeker.Loader244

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

open Seeker.Knock132 (afterMem)

theorem sameAnswer {g h : Ctx} {x : St g} {y : St h}
    (c : g.1 = h.1) (same : x.1.2 = y.1.2)
    {n m r d : ℕ} {F G : JField}
    (l : edge n (transpose x.1.2)) (k : edge m x.1.2)
    (a : phaseOf F (route n m g.1 x.1.2))
    (l' : edge r (transpose y.1.2)) (k' : edge d y.1.2)
    (b : phaseOf G (route r d h.1 y.1.2)) : splitLight F ↔ splitLight G := by
  rw [same] at l k a
  rw [c,uniqueEdge l l',uniqueEdge k k'] at a
  exact (invariantSplit a).trans (invariantSplit b).symm

/-- Neither a numerical packet nor an empty book is specified here. -/
theorem noSwitchAtFocus {g h : Ctx} {x : St g} {y : St h}
    (c : g.1 = h.1) (same : x.1.2 = y.1.2)
    (u : Word Fr g gTwo) (v : Word Fr h gTwo) {s t : Room}
    (a : Executes step u x s) (b : Executes step v y t)
    (ls : shape 0 0 s.1.2) (lt : shape 0 0 t.1.2) :
    splitLight s.1.2 ↔ splitLight t.1.2 := by
  obtain ⟨_,_,⟨l,_,k,_⟩,p⟩ := rigidity u a ls
  obtain ⟨_,_,⟨l',_,k',_⟩,q⟩ := rigidity v b lt
  exact sameAnswer (x := x) (y := y) c same l k p l' k' q

theorem onCommonGrid (C : NNReal) (hc : 1 ≤ C)
    {g h : Ctx} {x : St g} {y : St h}
    (c : g.1 = h.1) (same : x.1.2 = y.1.2)
    (u : Word Fr g gTwo) (v : Word Fr h gTwo) {s t : Room}
    (a : Executes step u x s) (b : Executes step v y t)
    (p q : Joint2) (lp : light p) (lq : light q)
    (es : Return.cls C s = Return.cls C (initial p))
    (et : Return.cls C t = Return.cls C (initial q)) :
    splitLight (onlyAtJ site site p) ↔ splitLight (onlyAtJ site site q) := by
  obtain ⟨empty,left,right⟩ := needEdges C hc p lp es
  obtain ⟨_,_,l,k,j,_⟩ := recover u a empty left right
  obtain ⟨empty',left',right'⟩ := needEdges C hc q lq et
  obtain ⟨_,_,l',k',j',_⟩ := recover v b empty' left' right'
  exact (splitAt C hc es).symm.trans ((sameAnswer (x := x) (y := y) c same l k j l' k' j').trans
    (splitAt C hc et))

theorem noGridProfiles (C : NNReal) (hc : 1 ≤ C) (m : Memory) (h : ∀ j, held (context89 m j))
    {g k : Ctx} {x : St g} {y : St k}
    (c : g.1 = k.1) (same : x.1.2 = y.1.2)
    (u : Word Fr g gTwo) (v : Word Fr k gTwo) {s t : Room}
    (a : Executes step u x s) (b : Executes step v y t)
    (es : Return.cls C s = Return.cls C (prior (initial (demand m)))) :
    Return.cls C t ≠ Return.cls C (prior (initial (demand (afterMem 0 m)))) := by
  intro et
  have ex := (executes_append step u (FieldLap130.lap false) x _).mpr
    ⟨s,a,FieldLap130.run false s⟩
  have ey := (executes_append step v (FieldLap130.lap false) y _).mpr
    ⟨t,b,FieldLap130.run false t⟩
  exact distinct m h (onCommonGrid C hc c same _ _ ex ey _ _ (allLive m h)
    (allLive _ (Knock132.heldAfter 0 m h)) (toFocus C _ es) (toFocus C _ et))

end Seeker.Loader244
