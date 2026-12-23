/-
name: APFAuditor_Both_family_laws_of_such_a_reading_come_down_to_addition_on_the_left_addition_on_the_right_with_one_mark_on_the_left_and_two_cancellations_for_each_pair_of_labels
title: Both family laws of such a reading come down to addition on the left, addition on the right with one mark on the left, and two cancellations for each pair of labels
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 302 (Closet auditor/302), 23 December 2026, 14:23, her answer to Sib 673 and builder 647 and 648. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. extendRight, singleZero, cutIff: the two cancellations are of rest beside its reverse, and of one turn beside its reverse.
 2. lostChannel: if a mark beside its reverse reads as an empty seat, the answer for two alike is nothing.
note: P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AdditionOnTheRightWithOneMarkOnTheLeftAndTwoCancellations
import Theorems.Thm_APFSib_If_what_two_hold_together_is_only_the_rings_that_both_own_a_turn_of_either_is_one_and_the_same_turn_for_any_reader_and_with_what_is_read_adding_P10s_two_sentences_follow
import Theorems.Thm_APFAuditor_With_both_family_laws_a_reading_by_owned_rings_exists_exactly_when_two_signed_comparisons_hold_and_owners_alone_let_the_mirror_in_if_private_rings_are_read_together
import Definitions.Def_APFSib_AReadingOfWhatTwoHoldTogether
import Definitions.Def_APFAuditor_TheFourSettingsOfTwoAndTheTwoSignedComparisons

set_option autoImplicit false

namespace APFAuditor.Cuts302

open APFSib.HoldTogether APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether

open APFAuditor.Tests301

variable {V W G : Type} [AddCommGroup G]

variable (J : Family V → Family W → G)

theorem extendRight (a : ∀ t, Sums fun s => J s t) (b : Singles J) :
    ∀ s, Sums (J s) := by
  intro s t u
  have exp : ∀ v, J s v = (s.map fun m => J {m} v).sum :=
    fun v => one_by_one (F := fun p => J p v) (a v) s
  rw [exp,exp,exp,← Multiset.sum_map_add]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun m _ => b m.1 m.2 t u)

theorem singleZero (T : OfWhatTheyHoldTogether J) (a : ∀ t, Sums fun s => J s t)
    (zero : TwoZeros J) (k : V) (l : W) (x y : Stand) :
    J ({(k,x)} + {(k,reverse x)}) {(l,y)} = 0 := by
  let Z := fun q r => J ({(k,q)} + {(k,reverse q)}) {(l,r)}
  have initial : ∀ q, Z q rest = 0 := by
    have flip : ∀ q, Z (reverse q) rest = Z q rest := by
      intro q
      unfold Z
      rw [show reverse (reverse q) = q from (by decide : ∀ t, reverse (reverse t) = t) q,add_comm]
    intro q
    rcases four q with rfl | rfl | rfl | rfl
    · exact (zero k l).1
    · exact (zero k l).2
    · exact (flip _).trans (zero k l).1
    · exact (flip _).trans (zero k l).2
  have shift : ∀ q r, Z q (knock r) = Z (knock q) r := by
    intro q r
    unfold Z
    have ad : ∀ t s u, J (s + u) t = J s t + J u t := fun t s u => a t s u
    rw [ad,ad,← nothing_tells_which J T k l q r,
      ← nothing_tells_which J T k l (reverse q) r,
      show knock (reverse q) = reverse (knock q) from (by decide : ∀ t, knock (reverse t) = reverse (knock t)) q]
  change Z x y = 0
  rcases four y with rfl | rfl | rfl | rfl
  · exact initial _
  · rw [shift]; exact initial _
  · change Z x (knock (knock rest)) = 0
    rw [shift,shift]; exact initial _
  · change Z x (knock (knock (knock rest))) = 0
    rw [shift,shift,shift]; exact initial _

theorem cutIff (T : OfWhatTheyHoldTogether J) :
    ReadsEach J ↔ (∀ t, Sums fun s => J s t) ∧ Singles J ∧ TwoZeros J := by
  constructor
  · intro h
    exact ⟨fun t => (h.one t).add,fun k q => (h.other {(k,q)}).add,
      fun k l => ⟨(h.one {(l,rest)}).nothing k rest,(h.one {(l,rest)}).nothing k (knock rest)⟩⟩
  · rintro ⟨a,b,c⟩
    have d := extendRight J a b
    apply of_one_is_of_both J T _ d
    intro t
    refine ⟨a t, fun k q => ?_⟩
    rw [one_by_one (d _) t]
    exact (congrArg Multiset.sum (Multiset.map_congr rfl
      (fun m _ => singleZero J T a c k m.1 q m.2))).trans (Multiset.sum_map_zero (m := t))

/-- If a collision with a vacancy really identifies this reading,
it kills that channel. The orthogonal setting needs a separate test. -/
theorem lostChannel (C : ReadsEach J) (k : V) (l : W) (x y : Stand)
    (hit : J {(k,x)} {(l,reverse y)} = J 0 0) : J {(k,x)} {(l,y)} = 0 := by
  have z : J 0 0 = 0 := by
    have r := (C.one 0).add 0 0
    rw [add_zero] at r
    exact left_eq_add.mp r
  have d := (C.other {(k,x)}).nothing l y
  rw [(C.other {(k,x)}).add,hit,z,add_zero] at d
  exact d

end APFAuditor.Cuts302
