/-
name: APFVoid_If_a_change_of_words_of_one_length_can_still_be_read_after_two_parts_have_merged_then_it_is_affine_and_if_it_keeps_one_apart_from_nought_it_is_nothing_or_the_turn_over
title: If a change of words of one length can still be read after two parts have merged then it is affine, and if it keeps one apart from nought it is nothing or the turn over
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 046, one encounter, a vacant visit and the empty history on 096 (Closet void/primitive-096), 23 December 2026, 17:59. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 law, rising, affine, rigid.
note: The length is kept. P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_WhatAChangeDoesToNoughtAndToOneMoreVisit
import Theorems.Thm_APFVoid_Three_tests_of_doubling_on_one_pair_hold_only_while_the_reference_has_room_so_a_run_of_two_rounds_or_more_fails_one_of_them_at_its_own_length
import Definitions.Def_APFVoid_TwoEqualPartsRunOnOnePairAndSetAgainstTheirDoubleAChangeThatKeepsTheLengthAndOneReadAfterThePartsHaveMerged

set_option autoImplicit false

noncomputable section

namespace Astra.Total046

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open Line096 (Line Try Pass stop obs arm pair enabled permits)

open LineWire096 (tab finish)

open JointFlight096 (Slot)

open JointReading096 (grid)

open Written096 (markedHere)

open Selected096 (Cut)

open Complete096 (input)

open SameStop096 (Ends)

open Lone096 (Tap Tape cell done val)

open Lone096.Tap

open Balance046 (same exactSame together stretch value rev opposite)

open ReturnPass096 (blank)

open Compare046 (sizes afterMerge)

theorem law {F m} (g : afterMerge m F) {p q r : Tape}
    (x : p.length=m) (y : q.length=m) (z : r.length=m)
    (e : val p+val q=val r) :
    val (F p)+val (F q)=val (F r)+base F m := by
  have j := Balance046.length (Nat.zero_le m)
  have a : same (p++q) (r++stretch m 0) := by
    rw [exactSame,List.length_append,List.length_append,x,y,z,j,together,together,value,e]
    simp
  have b : same (F p++F q) (F r++F (stretch m 0)) := g _ _ _ _ x y z j a
  have k := ((exactSame _ _).mp b).2
  rw [together,together] at k
  exact k

theorem rising {F m} (g : afterMerge m F) (k : ℕ) (h : k≤m) :
    val (F (stretch m k))=base F m+k*delta F m := by
  induction k with
  | zero => simp [base]
  | succ k ih =>
    have e := law g (Balance046.length (show k≤m by omega))
      (Balance046.length (show 1≤m by omega)) (Balance046.length h)
      (by rw [value,value,value];omega)
    rw [ih (by omega)] at e
    unfold delta at e ⊢
    rw [Nat.cast_succ,add_mul,one_mul]
    omega

theorem affine {F m} (g : afterMerge m F) {p : Tape} (h : p.length=m) :
    val (F p)=base F m+val p*delta F m := by
  have b := Balance046.bound p
  rw [h] at b
  have k : (val p).natAbs≤m := by omega
  have zero := Balance046.length (Nat.zero_le m)
  by_cases pos : 0≤val p
  · have q : ((val p).natAbs:ℤ)=val p := by omega
    have a := law g h zero (Balance046.length k) (by rw [value,value,q];omega)
    rw [rising g _ k,q] at a
    change val (F p)+base F m=_ at a
    omega
  · have q : ((val p).natAbs:ℤ)= -val p := by omega
    have a := law g h (Balance046.length k) zero (by rw [value,value,q];omega)
    rw [rising g _ k,q,neg_mul] at a
    change _=base F m+base F m at a
    omega

theorem rigid {F m} (pos : 0<m) (w : sizes m F) (g : afterMerge m F)
    (d : ¬same (F (stretch m 1)) (F (stretch m 0))) :
    (∀ p : Tape, p.length=m → same (F p) p) ∨
    (∀ p : Tape, p.length=m → same (F p) (rev p)) := by
  let p := stretch m m
  have hp : p.length=m := Balance046.length le_rfl
  have hn : (rev p).length=m := (opposite _).1.trans hp
  have xp := Balance046.bound (F p)
  have xn := Balance046.bound (F (rev p))
  have hv : val p=m := value m m
  rw [w _ hp,affine g hp,hv] at xp
  rw [w _ hn,affine g hn,(opposite p).2,hv,neg_mul] at xn
  have ne : delta F m≠0 := by
    intro e
    unfold delta base at e
    exact d ((exactSame _ _).mpr ⟨(w _ (Balance046.length pos)).trans
      (w _ (Balance046.length (Nat.zero_le m))).symm,sub_eq_zero.mp e⟩)
  have lim : -1≤delta F m ∧ delta F m≤1 := by
    have h : (0:ℤ)<m := by omega
    constructor
    · by_contra e
      have y := mul_lt_mul_of_pos_left (lt_of_not_ge e) h
      rw [mul_neg_one] at y; omega
    · by_contra e
      have y := mul_lt_mul_of_pos_left (lt_of_not_ge e) h
      rw [mul_one] at y; omega
  rcases (show delta F m=1 ∨ delta F m= -1 by omega) with e|e
  · rw [e,mul_one] at xp xn
    left
    intro t ht
    rw [exactSame,w _ ht,ht,affine g ht,e,mul_one];omega
  · rw [e,mul_neg_one] at xp xn
    right
    intro t ht
    rw [exactSame,w _ ht,(opposite _).1,ht,affine g ht,(opposite _).2,e,mul_neg_one];omega

end Astra.Total046
