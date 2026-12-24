/-
name: APFVoid_Two_rooms_with_the_same_book_and_marks_whose_fields_match_read_across_the_other_axis_let_exactly_the_same_words_run_for_words_on_the_three_spent_records
title: Two rooms with the same book and marks whose fields match read across the other axis let exactly the same words run, for words on the three spent records
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 043 and 044, repetition from one load and which meetings the cancellations can count on 096 (Closet void/reach-096 and void/open-096), 23 December 2026, 16:27 and 16:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 onWrite, mirrored: after Seeker 117, for the axis of the reference.
note: P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AFieldReadAcrossTheOtherAxis
import Theorems.Thm_APFVoid_From_one_load_the_same_four_guarded_trials_can_be_made_again_any_finite_number_of_times_each_pair_met_once_a_round_and_the_whole_history_still_pays_for_three_records
import Definitions.Def_APFVoid_TheFourTrialsOfOneRoundAnyNumberOfRoundsAndWhereTheyLead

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

namespace Astra.ReferenceReach096

open Seeker.Before117

open Astra.RouteRim096 (firstLap secondLap)

theorem flipFirst (i : Fin 3) (F : JField) :
    flip (tickFirst i F) = tickSecond i (flip F) := rfl

theorem flipSecond (i : Fin 3) (F : JField) :
    flip (tickSecond i F) = tickFirst i (flip F) := rfl

theorem scaleSwap (v : ℤ × ℤ) (J : Joint2) :
    swapJ (joint v J) = joint v (swapJ J) := by
  apply Prod.ext <;> apply Num4.ext <;> simp [joint,swapJ,num,cmul]

theorem flipTurn (F : JField) : flip (turnField F) = turnField (flip F) := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [flip,swapJ,turnField,turnJ,turnInPlace,uTurn,qmul]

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
    (cols : Matches 0 t (flip x.1.2) (flip y.1.2)) :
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

theorem mirrored {g h : Ctx} (w : Word Fr g h) :
    ∀ (x y : St g), charge w ⊆ keys → x.1.1 = y.1.1 → x.2 = y.2 →
    (∀ t, Matches g.1.1 t (flip x.1.2) (flip y.1.2)) →
    ((∃ z, Executes step w x z) ↔ ∃ z, Executes step w y z) := by
  induction w with
  | nil => exact fun x y _ _ _ _ => ⟨fun _ => ⟨y,rfl⟩,fun _ => ⟨x,rfl⟩⟩
  | @cons g h j f w ih =>
    intro x y pay book marks cols
    have cost : keptFrag gTwo g h f ⊆ keys := Finset.Subset.trans Finset.subset_union_left pay
    have rest : charge w ⊆ keys := Finset.Subset.trans Finset.subset_union_right pay
    have pass (test : runs f x ↔ runs f y)
        (b : (act f x).1.1 = (act f y).1.1) (m : (act f x).2 = (act f y).2)
        (c : ∀ t, Matches h.1.1 t (flip (act f x).1.2) (flip (act f y).1.2)) :
        (∃ z, Executes step (.cons f w) x z) ↔ ∃ z, Executes step (.cons f w) y z := by
      rw [consRun,consRun,test,ih _ _ rest b m c]
    cases f with
    | marks a f =>
      apply pass _ book _ cols
      · change APFMark.Words.runs f x.2 ↔ APFMark.Words.runs f y.2
        rw [marks]
      · exact congrArg (APFMark.Words.act f) marks
    | knockBoth a =>
      apply pass Iff.rfl book _ (fun t => by simp only [act,flipTurn]; exact coupledMotion (cols t))
      exact congrArg (fun z => APFMark.Inside.knockFirst (APFMark.Inside.knockSecond z)) marks
    | @grid c c' m f =>
      have key := oneKey m f cost
      cases f with
      | rd | rdPair =>
        apply pass _ book marks cols
        change x.1.1 _ = true ↔ y.1.1 _ = true
        rw [book]
      | tick1 =>
        refine pass Iff.rfl book marks (fun t => ?_)
        simp only [act,TiedGrid.act,flipFirst]
        exact secondMotion (cols (1+t))
      | tick2 =>
        refine pass Iff.rfl book marks (fun t => ?_)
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
        exact onWrite x y w book marks (cols 0)

end Astra.ReferenceReach096
