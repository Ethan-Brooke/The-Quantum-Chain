/-
APF Foundation Ledger — private research, Seeker 256
name: APFSeeker_no_prefix_on_the_same_book_and_field_can_admit_only_one_of_the_two_service_times
title: All preceding words preserving this book and field let both full services run at the same capacity threshold
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Timing247, Contact249 and Arrival255.
statement: All preceding words preserving this book and field let both full services run at the same capacity threshold. Original supplied world. Comparison before service, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_after_any_prefix_leaving_this_grid_the_two_times_have_exactly_the_same_full_union_charge
import Theorems.Thm_APFSeeker_requiring_both_rows_at_every_held_pair_determines_the_two_read_connections_exactly
import Theorems.Thm_APFSeeker_every_native_word_has_a_mark_blind_extension_at_the_same_price_and_exact_old_outputs

set_option autoImplicit false

namespace Seeker.Start256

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

theorem sameLimit (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (p : W) (x y : Room) (exec : Executes step p x y) (h : y.1 = (src m).1) (i : Bool) :
    admitted C x (longer p i) ↔ calibration gTwo (charge p ∪ keys) ≤ cap C gTwo := by
  obtain ⟨_,_,_,_,k⟩ := allBills C hc hr m i p x y exec h
  exact k.2.2.2.2.1

theorem neitherAlone (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (p : W) (x y : Room) (exec : Executes step p x y) (h : y.1 = (src m).1) :
    admitted C x (longer p true) ↔ admitted C x (longer p false) :=
  (sameLimit C hc hr m p x y exec h true).trans (sameLimit C hc hr m p x y exec h false).symm

theorem threeKeys (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (p : W) (x y : Room) (exec : Executes step p x y) (h : y.1 = (src m).1)
    (k : charge p ⊆ keys) (i : Bool) :
    let s := atTime i (src m)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    ∃ a : Room, Executes step focusWord (endRow s) a ∧
      Executes step ((pause i).append (remaining.append focusWord)) y a ∧
      reaches C hr a ∧ admitted C x (longer p i) ∧ history C hr x (longer p i) (ready a) keys 3 := by
  obtain ⟨_,_,_,o,j,w,_⟩ := (bothCuts C hc hr m i).1
  obtain ⟨a,e,r,t,u⟩ := allBills C hc hr m i p x y exec h
  rw [Finset.union_eq_right.mpr k,Fork240.basic] at u
  exact ⟨o,j,w,a,e,r,t,u.2.2.2.2.1.mpr (Fork240.capacity C hc),u⟩

end Seeker.Start256
