/-
name: APFVoid_Once_a_word_writes_on_the_grid_with_the_three_paid_keys_alone_every_finished_history_of_visits_gives_the_same_paid_answers_after_it_at_any_budget
title: Once a word writes on the grid with the three paid keys alone every finished history of visits gives the same paid answers after it at any budget
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 047, the fourth cancellation and a physical way back on 096 (Closet void/division-096), 23 December 2026, 18:36. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 mirrored, direct, collapse.
note: It is equality of answers and not of raw rooms. P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AStepThatMakesAGridMarkAndAWordThatHasOne
import Theorems.Thm_APFVoid_A_history_with_the_three_reversal_noughts_can_be_brought_back_to_one_visit_made_up_with_vacant_ones_by_a_word_that_keeps_no_new_record_exactly_when_the_fourth_holds
import Definitions.Def_APFVoid_TheHistoryOfOneForwardVisitMadeUpWithVacantOnesThatOfSeveralAndAReturnFromTheOneToTheOther

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3

open APFPaper6.MarkGrid (tickField onlyAt behind ahead)

open APFPaper6.MarkWorld (relay)

open APFPaper6.TwoWays (Joint2 cmul)

open APFPaper6.TwoWaysGrid (JField tickFirst tickSecond swapJ zeroJ gainPair onlyAtJ)

open APFOne APFOne.TurnWriter APFOne.OccupiedFlight

open APFOne.CornerScalar (state joint field num)

open APFOne.LoadedInlet (fly)

open APFOne.TicksBeforePair (site)

open Seeker.FlightSymbol (Slice gain advance impulse exchange)

open Seeker.Dispatch (keys Room)

open Seeker.Derivation (sameWord flatFinish)

open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101 roomAdd101)

open Seeker.Return (satisfies)

open Seeker.Order102 (previous102)

open Seeker.Price086 (bill86)

open Seeker.Reuse116

noncomputable section

namespace Astra.Erase047

open Seeker.Before117

open Astra.RouteRim096 (firstLap secondLap)

open Astra.ReferenceReach096

open Astra.LapTests096 (coordinates)

open Astra.EmissionMultiplicity (kept W source)

open Astra.TwoRouteCounts096 (room)

open Astra.JointReading096 (finalRoom)

open Astra.Lone096 (Tap Tape cell done)

open Astra.Divide047 (point)

private theorem consRun {g h j : Ctx} (f : Fr g h) (w : Word Fr h j) (x : St g) :
    (∃ z, Executes step (.cons f w) x z) ↔ runs f x ∧ ∃ z, Executes step w (act f x) z := by
  constructor
  · rintro ⟨z,u,⟨ok,rfl⟩,rest⟩
    exact ⟨ok,z,rest⟩
  · rintro ⟨ok,z,rest⟩
    exact ⟨z,_,⟨ok,rfl⟩,rest⟩

private theorem oneKey {a b : GCtx} (m : MCtx) (f : TiedGrid.Fr a b)
    (h : keptFrag gTwo (a,m) (b,m) (.grid m f) ⊆ keys)
    (r : TiedGrid.Rc) (hr : r ∈ TiedGrid.kf f) :
    r = TiedGrid.pairRec (0,0) site false := by
  have mm : (Sum.inl r : Rec gTwo) ∈ keys :=
    h (Finset.mem_map.mpr ⟨r,hr,rfl⟩)
  change Sum.inl r ∈ resource gTwo (pKeepTwo site).val at mm
  rw [ServingMotion.original_records] at mm
  rcases Finset.mem_union.mp mm with a | b
  · obtain ⟨s,hs,hh⟩ := Finset.mem_map.mp a
    exact (Sum.inl.inj hh.symm).trans (Finset.mem_singleton.mp hs)
  · obtain ⟨_,_,hh⟩ := Finset.mem_map.mp b
    cases hh

/-- The two compared copies are used in the proof only. The original home write
itself discards the rest of the field, so the continuation can be arbitrary. -/
private theorem onWrite {m : MCtx} {j : Ctx}
    (x y : St ((0,0),m)) (w : Word Fr ((0,0),m) j)
    (book : x.1.1 = y.1.1) (marks : x.2 = y.2) {t : ℕ}
    (cols : Matches 0 t (ReferenceReach096.flip x.1.2) (ReferenceReach096.flip y.1.2)) :
    let f : Fr ((0,0),m) ((0,0),m) := .grid m (.mkPair (0,0) site false)
    (∃ z, Executes step (.cons f w) x z) ↔ ∃ z, Executes step (.cons f w) y z := by
  intro f
  obtain ⟨v,s,hv,hs,eq⟩ := cols 0 (by simp [due])
  have e : (state v x).1.2 site site = (state s y).1.2 site site := by
    have q := eq site
    change joint v (swapJ (x.1.2 site site)) = joint s (swapJ (y.1.2 site site)) at q
    rw [← scaleSwap,← scaleSwap] at q
    exact congrArg swapJ q
  have same : runs f (state v x) ↔ runs f (state s y) := by
    change TwoWaysGrid.pairOpen false ((state v x).1.2 site site) ↔
      TwoWaysGrid.pairOpen false ((state s y).1.2 site site)
    rw [e]
  have after : act f (state v x) = act f (state s y) := by
    refine Prod.ext (Prod.ext ?_ ?_) marks
    · change Function.update x.1.1 (TiedGrid.pairRec (0,0) site false) true =
        Function.update y.1.1 (TiedGrid.pairRec (0,0) site false) true
      rw [book]
    · change onlyAtJ site site (gainPair false ((state v x).1.2 site site)) =
        onlyAtJ site site (gainPair false ((state s y).1.2 site site))
      rw [e]
  rw [← CornerScalar.word v hv (.cons f w) x,← CornerScalar.word s hs (.cons f w) y,
    consRun,consRun,same,after]

theorem mirrored {g h j : Ctx} (w : Word Fr g h) (u : Word Fr h j) :
    ∀ (x y : St g), charge w ⊆ keys → writes w → x.1.1 = y.1.1 → x.2 = y.2 →
    (∀ t, Matches g.1.1 t (ReferenceReach096.flip x.1.2) (ReferenceReach096.flip y.1.2)) →
    ((∃ z, Executes step (w.append u) x z) ↔ ∃ z, Executes step (w.append u) y z) := by
  induction w with
  | nil =>
    intro x y _ h
    exact False.elim h
  | @cons g h j f w ih =>
    intro x y pay useKey book marks cols
    have cost : keptFrag gTwo g h f ⊆ keys := Finset.Subset.trans Finset.subset_union_left pay
    have rest : charge w ⊆ keys := Finset.Subset.trans Finset.subset_union_right pay
    change (∃ z, Executes step (.cons f (w.append u)) x z) ↔
      (∃ z, Executes step (.cons f (w.append u)) y z)
    have pass (off : ¬make f)
        (test : runs f x ↔ runs f y)
        (b : (act f x).1.1 = (act f y).1.1) (m : (act f x).2 = (act f y).2)
        (c : ∀ t, Matches h.1.1 t (ReferenceReach096.flip (act f x).1.2) (ReferenceReach096.flip (act f y).1.2)) :
        (∃ z, Executes step (.cons f (w.append u)) x z) ↔ ∃ z, Executes step (.cons f (w.append u)) y z := by
      have stepKey : make f ∨ writes w := useKey
      have used : writes w := stepKey.resolve_left off
      rw [consRun,consRun,test,ih u _ _ rest used b m c]
    cases f with
    | marks a f =>
      apply pass (by simp [make]) _ book _ cols
      · change APFMark.Words.runs f x.2 ↔ APFMark.Words.runs f y.2
        rw [marks]
      · exact congrArg (APFMark.Words.act f) marks
    | knockBoth a =>
      apply pass (by simp [make]) Iff.rfl book _ (fun t => by simp only [act,flipTurn]; exact coupledMotion (cols t))
      exact congrArg (fun z => APFMark.Inside.knockFirst (APFMark.Inside.knockSecond z)) marks
    | @grid c c' m f =>
      have key := oneKey m f cost
      cases f with
      | rd | rdPair =>
        apply pass (by simp [make]) _ book marks cols
        change x.1.1 _ = true ↔ y.1.1 _ = true
        rw [book]
      | tick1 =>
        refine pass (by simp [make]) Iff.rfl book marks (fun t => ?_)
        simp only [act,TiedGrid.act,flipFirst]
        exact secondMotion (cols (1+t))
      | tick2 =>
        refine pass (by simp [make]) Iff.rfl book marks (fun t => ?_)
        simp only [act,TiedGrid.act,flipSecond]
        exact firstMotion _ (cols t)
      | mk a p s =>
        have e := key (TiedGrid.wayRec a c p s) (Finset.mem_singleton_self _)
        cases e
      | mkPair p s =>
        obtain ⟨i,j⟩ := c
        have e := key (TiedGrid.pairRec (i,j) p s) (Finset.mem_singleton_self _)
        simp only [TiedGrid.pairRec,Sum.inr.injEq,Prod.mk.injEq] at e
        obtain ⟨rfl,rfl,rfl,rfl⟩ := e
        exact onWrite x y (w.append u) book marks (cols 0)

/-- The two compared copies are used in the proof only. The original home write
itself discards the rest of the field, so the continuation can be arbitrary. -/
private theorem onGrid {m : MCtx} {j : Ctx}
    (x y : St ((0,0),m)) (w : Word Fr ((0,0),m) j)
    (book : x.1.1 = y.1.1) (marks : x.2 = y.2) {t : ℕ}
    (cols : Matches 0 t x.1.2 y.1.2) :
    let f : Fr ((0,0),m) ((0,0),m) := .grid m (.mkPair (0,0) site false)
    (∃ z, Executes step (.cons f w) x z) ↔ ∃ z, Executes step (.cons f w) y z := by
  intro f
  obtain ⟨v,s,hv,hs,eq⟩ := cols 0 (by simp [due])
  have e : (state v x).1.2 site site = (state s y).1.2 site site := by
    exact eq site
  have same : runs f (state v x) ↔ runs f (state s y) := by
    change TwoWaysGrid.pairOpen false ((state v x).1.2 site site) ↔
      TwoWaysGrid.pairOpen false ((state s y).1.2 site site)
    rw [e]
  have after : act f (state v x) = act f (state s y) := by
    refine Prod.ext (Prod.ext ?_ ?_) marks
    · change Function.update x.1.1 (TiedGrid.pairRec (0,0) site false) true =
        Function.update y.1.1 (TiedGrid.pairRec (0,0) site false) true
      rw [book]
    · change onlyAtJ site site (gainPair false ((state v x).1.2 site site)) =
        onlyAtJ site site (gainPair false ((state s y).1.2 site site))
      rw [e]
  rw [← CornerScalar.word v hv (.cons f w) x,← CornerScalar.word s hs (.cons f w) y,
    consRun,consRun,same,after]

theorem direct {g h j : Ctx} (w : Word Fr g h) (u : Word Fr h j) :
    ∀ (x y : St g), charge w ⊆ keys → writes w → x.1.1 = y.1.1 → x.2 = y.2 →
    (∀ t, Matches g.1.2 t x.1.2 y.1.2) →
    ((∃ z, Executes step (w.append u) x z) ↔ ∃ z, Executes step (w.append u) y z) := by
  induction w with
  | nil =>
    intro x y _ h
    exact False.elim h
  | @cons g h j f w ih =>
    intro x y pay useKey book marks cols
    have cost : keptFrag gTwo g h f ⊆ keys := Finset.Subset.trans Finset.subset_union_left pay
    have rest : charge w ⊆ keys := Finset.Subset.trans Finset.subset_union_right pay
    change (∃ z, Executes step (.cons f (w.append u)) x z) ↔
      (∃ z, Executes step (.cons f (w.append u)) y z)
    have pass (off : ¬make f)
        (test : runs f x ↔ runs f y)
        (b : (act f x).1.1 = (act f y).1.1) (m : (act f x).2 = (act f y).2)
        (c : ∀ t, Matches h.1.2 t (act f x).1.2 (act f y).1.2) :
        (∃ z, Executes step (.cons f (w.append u)) x z) ↔ ∃ z, Executes step (.cons f (w.append u)) y z := by
      have stepKey : make f ∨ writes w := useKey
      have used : writes w := stepKey.resolve_left off
      rw [consRun,consRun,test,ih u _ _ rest used b m c]
    cases f with
    | marks a f =>
      apply pass (by simp [make]) _ book _ cols
      · change APFMark.Words.runs f x.2 ↔ APFMark.Words.runs f y.2
        rw [marks]
      · exact congrArg (APFMark.Words.act f) marks
    | knockBoth a =>
      apply pass (by simp [make]) Iff.rfl book _ (fun t => coupledMotion (cols t))
      exact congrArg (fun z => APFMark.Inside.knockFirst (APFMark.Inside.knockSecond z)) marks
    | @grid c c' m f =>
      have key := oneKey m f cost
      cases f with
      | rd | rdPair =>
        apply pass (by simp [make]) _ book marks cols
        change x.1.1 _ = true ↔ y.1.1 _ = true
        rw [book]
      | tick1 =>
        refine pass (by simp [make]) Iff.rfl book marks (fun t => ?_)
        exact firstMotion _ (cols t)
      | tick2 =>
        refine pass (by simp [make]) Iff.rfl book marks (fun t => ?_)
        exact secondMotion (cols (1+t))
      | mk a p s =>
        have e := key (TiedGrid.wayRec a c p s) (Finset.mem_singleton_self _)
        cases e
      | mkPair p s =>
        obtain ⟨i,j⟩ := c
        have e := key (TiedGrid.pairRec (i,j) p s) (Finset.mem_singleton_self _)
        simp only [TiedGrid.pairRec,Sum.inr.injEq,Prod.mk.injEq] at e
        obtain ⟨rfl,rfl,rfl,rfl⟩ := e
        exact onGrid x y (w.append u) book marks (cols 0)

private theorem commuting : Function.Commute firstLap secondLap := by
  have atom (a b : Fin 3) : Function.Commute (tickFirst a) (tickSecond b) :=
    TwoWaysGrid.the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order a b
  have all (a : Fin 3) : Function.Commute (tickFirst a) secondLap :=
    (atom a 0).comp_right ((atom a 2).comp_right (atom a 1))
  exact (all 0).comp_left ((all 2).comp_left (all 1))

private theorem launch : kept.1.2 = seed start := by
  change CornerScalar.field _ (onlyAtJ site site TwoWays.singlet) = _
  rw [← CornerScalar.localized]
  rfl

private theorem reflected : ReferenceReach096.flip kept.1.2 = seed (swapJ start) := by
  rw [launch]
  funext p q
  by_cases x : p=site <;> by_cases y : q=site <;>
    simp [ReferenceReach096.flip,seed,onlyAtJ,x,y,swapJ,gainPair,zeroJ]

/-- Seeker's column argument for a localized start and equal parity on one axis. -/
private theorem matching (j : Joint2) (n m t : ℕ) (parity : n%2=m%2) :
    Matches 0 t (secondLap^[n] (seed j)) (secondLap^[m] (seed j)) := by
  intro k _
  have col (d : ℕ) (p : V3) : viewAt 0 k (secondLap^[d] (seed j)) p site =
      joint (gain (d+k)) (seed j p site) := by
    change (fly^[k]) ((fly^[d]) (seed j)) p site = _
    rw [← Function.iterate_add_apply,Nat.add_comm k d]
    exact fullColumn (d+k) j p
  have z : gain (n+k) = (0,0) ↔ gain (m+k) = (0,0) := by
    rw [Seeker.Gain118.zeroIff,Seeker.Gain118.zeroIff]; omega
  by_cases e : gain (n+k) = (0,0)
  · refine ⟨(1,0),(1,0),by decide,by decide,fun p => ?_⟩
    rw [col,col,e,z.mp e]
  · refine ⟨gain (m+k),gain (n+k),mt z.mpr e,e,fun p => ?_⟩
    rw [col,col]
    apply Prod.ext <;> apply Num4.ext <;> simp [joint,num,cmul] <;> ring

private theorem extra (j : Joint2) (a n m t : ℕ) (parity : n%2=m%2) :
    Matches 0 t (firstLap^[a] (secondLap^[n] (seed j))) (firstLap^[a] (secondLap^[m] (seed j))) := by
  induction a with
  | zero => exact matching _ _ _ _ parity
  | succ a ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact firstMotion 0 (firstMotion 2 (firstMotion 1 ih))

private theorem reverseAxes (a b : ℕ) :
    ReferenceReach096.flip (TwoRouteCounts096.field a b)=firstLap^[b] (secondLap^[a] (seed (swapJ start))) := by
  have u : Function.Semiconj ReferenceReach096.flip firstLap secondLap := fun _ => rfl
  have v : Function.Semiconj ReferenceReach096.flip secondLap firstLap := fun _ => rfl
  rw [TwoRouteCounts096.field,u.iterate_right a _,v.iterate_right b _,reflected,
    (commuting.iterate_iterate b a) _]

theorem collapse (x y : Room) (a b c d : ℕ)
    (L : x.1.2 = TwoRouteCounts096.field a b) (R : y.1.2 = TwoRouteCounts096.field c d)
    (book : x.1.1=y.1.1) (marks : x.2=y.2)
    (ac : a%2=c%2) (bd : b%2=d%2)
    {g j : Ctx} (u : Word Fr gTwo g) (v : Word Fr g j) (pay : charge u ⊆ keys) (k : writes u) :
    (∃ z, Executes step (u.append v) x z) ↔ ∃ z, Executes step (u.append v) y z := by
  let mid : Room := ((x.1.1,TwoRouteCounts096.field a d),x.2)
  apply Iff.trans (b:=(∃ z, Executes step (u.append v) mid z))
  · apply direct u v x mid pay k rfl rfl
    intro t
    change Matches 0 t x.1.2 (TwoRouteCounts096.field a d)
    rw [L,TwoRouteCounts096.field,TwoRouteCounts096.field,launch]
    exact extra _ _ _ _ _ bd
  · apply mirrored u v mid y pay k book marks
    intro t
    change Matches 0 t (ReferenceReach096.flip (TwoRouteCounts096.field a d)) (ReferenceReach096.flip y.1.2)
    rw [R,reverseAxes,reverseAxes]
    exact extra _ _ _ _ _ ac

end Astra.Erase047
