/-
APF Foundation Ledger — private research, Seeker 245
name: APFSeeker_the_same_two_knock_product_can_feed_the_original_writer_immediately_at_the_matching_cut
title: The reached inlet itself can be served after its two knocks with the original three-key bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242, Raw243 and Loader244.
statement: The reached inlet itself can be served after its two knocks with the original three-key bill. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_writer_executes_with_full_task_and_exact_price_after_the_common_past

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

theorem noEarlierEntry {w : W} {s t : Room}
    (e : Executes step w s t) (endBlank : ∀ r, t.1.1 r = false) : ∀ r, s.1.1 r = false := by
  intro r
  by_contra h
  have i : s.1.1 r = true := by simpa using h
  have j := (First224.bookLaw w e r).mpr (.inl i)
  exact Bool.false_ne_true ((endBlank r).symm.trans j)

theorem closeNow (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (q : Joint2) (k : opposed q ∧ alive q) (v : W) {s z : Room}
    (go : Executes step v s z) (lim : charge v ⊆ keys)
    (book : ∀ r, z.1.1 r = false) (grid : z.1.2 = inlet q) :
    Executes step (reset.append (FieldLap130.lap false)) z (launch q) ∧
    reaches C hr (launch q) ∧ InClass C gTwo s ⟨gTwo,v.append closeWord⟩ ∧
    history C hr s (v.append closeWord) (ready (launch q)) keys 3 := by
  have h : reaches C hr (launch q) := (scaled C hc hr q).mpr k
  obtain ⟨b,c⟩ := feed C q (s := z) (Prod.ext (funext book) grid)
  let f := reset.append (FieldLap130.lap false)
  have e : Executes step (v.append f) s (launch q) :=
    (executes_append step _ _ _ _).mpr ⟨z,go,b⟩
  have cost : charge (v.append f) ⊆ keys := by
    rw [charge_append]
    exact Finset.union_subset lim c
  have eq : v.append closeWord = (v.append f).append Coupling.trial := by
    simp only [closeWord,f,Word.append_assoc]
  rw [eq]
  exact ⟨b,h,full C hc hr _ _ _ e cost h⟩

theorem selected (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (p : Joint2) (h : fits p) :
    let s := source m p
    ∃ (a b : W) (u z : Room),
      let q := pairOf (native u.2) (native z.2)
      let v := (a.append twiceHere).append closeWord
      walk = a.append (twiceHere.append b) ∧
      Executes step a s u ∧ stable u ∧ Executes step twiceHere u z ∧ z.1 = u.1 ∧ stable z ∧
      z.1.2 = inlet q ∧ Executes step (reset.append (FieldLap130.lap false)) z (launch q) ∧
      reaches C hr (launch q) ∧ InClass C gTwo s ⟨gTwo,v⟩ ∧
      history C hr s v (ready (launch q)) keys 3 := by
  intro s
  obtain ⟨t,_,g,_,_,a,b,u,z,j,e,i,k,l,d,r,n⟩ := encounter m p h
  have blank : ∀ x, t.1.1 x = false := by rw [g]; exact fun _ => rfl
  have go := (executes_append step a twiceHere s z).mpr ⟨u,e,k⟩
  have cost := (walkRun s).1
  rw [j,← Word.append_assoc,charge_append] at cost
  have bound := Finset.Subset.trans Finset.subset_union_left cost
  have val := (twoRun u i)
  obtain ⟨z',k',_,_,_,eq⟩ := val
  have eq' := (First224.separate _ k k').1 rfl
  have result : opposed (pairOf (native u.2) (native z.2)) ∧ alive (pairOf (native u.2) (native z.2)) := by
    rw [eq',eq]
    have q := (nativeTrace 0 u.2 i).2
    change opposed (demand u.2) ∧ alive (demand u.2) at q
    rw [Loader244.demandFormula _ i] at q
    exact q
  have rb := (congrArg Prod.snd l).trans r
  exact ⟨a,b,u,z,j,e,i,k,l,d,rb,closeNow C hc hr _ result _ go bound (noEarlierEntry n blank) rb⟩

end Seeker.Past245
