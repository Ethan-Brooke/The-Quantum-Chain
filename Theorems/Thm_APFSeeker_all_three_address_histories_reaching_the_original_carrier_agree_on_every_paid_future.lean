/-
APF Foundation Ledger — private research, Seeker 259
name: APFSeeker_all_three_address_histories_reaching_the_original_carrier_agree_on_every_paid_future
title: The designated carrier and three spent addresses determine every later paid admission
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, Source241, Arrival255, Start256 and Gate258.
statement: The designated carrier and three spent addresses determine every later paid admission. Original supplied world. Comparison through the original writer, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_complete_first_writes_have_the_same_entry_and_the_full_spent_union

set_option autoImplicit false

namespace Seeker.Write259

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Read246
open Seeker.Timing247 (onset captured observe tag enter)
open Seeker.Contact249
open Seeker.Origin248 (entrance earlierSign)
open Seeker.Ancestry250 (cutAt high)
open Seeker.Arrival255
open Seeker.Start256
open Seeker.Gate258 (lead arrive agrees)
open Seeker.Source241 (initial written)
open Seeker.Raw243 (reset resetRun)
open Seeker.Pair083 (named83)
open Seeker.Ancestry250 (gainFor)
open Seeker.Derivation (flatWrite)
open APFPaper6.TwoWays (Joint2)
open Seeker.RingTest (J)

theorem fullSet (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room} {w : W}
    (e : Executes step w x y) (h : Return.cls C y = (alignTwo C hr site).carrier)
    (k : calibration gTwo (charge w) = 3) :
    charge w = keys := by
  have eq : (keys.card : NNReal) = ((charge w).card : NNReal) := Fork240.basic.trans k.symm
  have card : keys.card = (charge w).card := by exact_mod_cast eq
  exact Finset.eq_of_subset_of_card_le (Source241.noExtra C hc hr w e h) card.le

theorem paidAppend (C : NNReal) {x y : Room} {w : W}
    (e : Executes step w x y) (k : charge w = keys) {g : Ctx} (u : Word Fr gTwo g) :
    InClass C gTwo x ⟨g,w.append u⟩ ↔
      InClass C gTwo y ⟨g,u⟩ ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  rw [(Relative225.price C x y w e keys k 3 Fork240.basic).2.2 u]
  constructor
  · rintro ⟨a,b⟩
    have sub : charge u ⊆ keys ∪ charge u := Finset.subset_union_right
    have small : calibration gTwo (charge u) ≤ calibration gTwo (keys ∪ charge u) := by
      change ((charge u).card : NNReal) ≤ ((keys ∪ charge u).card : NNReal)
      exact_mod_cast Finset.card_le_card sub
    exact ⟨⟨a,small.trans b⟩,b⟩
  · rintro ⟨⟨a,_⟩,b⟩
    exact ⟨a,b⟩

theorem anyCarrier (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x y z t : Room} {w v : W}
    (e : Executes step w x y) (f : Executes step v z t)
    (p : Return.cls C y = (alignTwo C hr site).carrier)
    (q : Return.cls C t = (alignTwo C hr site).carrier)
    (a : calibration gTwo (charge w) = 3) (b : calibration gTwo (charge v) = 3) :
    y.1.1 = t.1.1 ∧ charge w = keys ∧ charge v = keys ∧
    ∀ {g : Ctx} (u : Word Fr gTwo g),
      InClass C gTwo x ⟨g,w.append u⟩ ↔ InClass C gTwo z ⟨g,v.append u⟩ := by
  have m := fullSet C hc hr e p a
  have n := fullSet C hc hr f q b
  refine ⟨?_,m,n,?_⟩
  · funext k
    exact Bool.eq_iff_iff.mpr ((Source241.exactBook C hc hr p k).trans
      (Source241.exactBook C hc hr q k).symm)
  · intro g u
    rw [paidAppend C e m u,paidAppend C f n u,Source241.sameAt C (p.trans q.symm) u]

end Seeker.Write259
