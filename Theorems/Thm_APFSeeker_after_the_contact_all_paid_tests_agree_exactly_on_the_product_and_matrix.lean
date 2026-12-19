/-
APF Foundation Ledger — private research, Seeker 296
name: APFSeeker_after_the_contact_all_paid_tests_agree_exactly_on_the_product_and_matrix
title: After the contact all paid tests agree exactly on the product and matrix
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295 and master c9a3405e.
statement: After the contact all paid tests agree exactly on the product and matrix. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_selector_keeps_exactly_the_first_listed_record_and_serves_the_complete_family
import Theorems.Thm_APFSeeker_the_future_of_a_served_pair_at_a_fixed_base_determines_both_headings

set_option autoImplicit false

namespace Seeker.Fold296

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (readCell)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Domain089 (context89)
open APFMark.Inside (twoModulators Wire runWire)
open Seeker.Destination291
open APFTwoG (NumG)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open Seeker.Orbit101 (laps101 room101)
open Seeker.Reference292
open APFPaper6.TurnRule3 (V3)
open Seeker.Home293 (fits)
open APFTwoG.TwoWays (jquarter)
open Seeker.Track294 (view turn checked)
open APFSib.Predictor (run SameFuture)
open Seeker.Contact (Memory)
open APFMark.Inside (drawCell sideAt)
open Seeker.Track294 (afterTwo twiceRoom twiceWord)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair} {v : LocalWord} {t : Room} {d : Pair}

theorem maintains (h : served C hr b w s a) (p q : V3) :
    Track294.joint (select a) = Track294.joint a ∧
      matrixOf (asOne (result s)) = matrixOf (asOne s) :=
  (Track294.actualView (action h.2.2) h.2.2 p q).mp (orbit a)

theorem exactFutures (h : served C hr b w s a) (k : served C hr b v t d)
    (g : s.1 = t.1) :
    future C b (w.append send) (v.append send) ↔ view a = view d :=
  (futureIff (paid h) (paid k) g).trans (reprIff a d)

theorem exactJoint (h : served C hr b w s a) (k : served C hr b v t d)
    (g : s.1 = t.1) (p q : V3) :
    Withdraw191.joined C hr b (w.append send) (v.append send) (result s) (result t) ↔
      Track294.joint a = Track294.joint d ∧ matrixOf (asOne s) = matrixOf (asOne t) :=
  (joinedIff (paid h) (paid k) g).trans
    ((reprIff _ _).trans (Track294.actualView h.2.2 k.2.2 p q))

theorem again (h : served C hr b w s a) :
    Withdraw191.joined C hr b (w.append send) ((w.append send).append send)
      (result s) (result (result s)) :=
  (joinedIff (paid h) (paid (paid h)) rfl).mpr (settled a).1.symm

end Seeker.Fold296
