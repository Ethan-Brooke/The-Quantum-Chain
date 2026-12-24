/-
name: APFBuilder_A_place_of_two_is_one_piece_exactly_when_no_mark_on_its_rings_that_stays_through_every_hold_of_either_tells_one_ring_there_from_another
title: A place of two is one piece exactly when no mark on its rings that stays through every hold of either tells one ring there from another
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, what stays drawn (Closet builder/655), 23 December 2026. Research, carried under record 196. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. back, tells_no_ring_from_another, one_piece_iff: the sentence of row 5321's file said of marks.
 2. two_at_one_place, one_act_of_both: then two are at one place in the sense of MSG Sib 676, and a step of either is one act of everything there.
 3. on_the_diagonal: the control, where which ring it is stays through either and is changed by what takes both along at once.
note: Whether such a mark is a kept record in the installed sense is asked and not shown. P10 is not claimed derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_AMarkOnTheRingsOfAPlaceThatStaysThroughEveryHoldOfEitherOfTwo
import Theorems.Thm_APFBuilder_If_no_part_of_a_place_is_shut_to_both_of_two_there_then_every_ring_is_both_of_theirs_and_each_way_of_the_one_has_a_ring_with_each_way_of_the_other_and_back
import Definitions.Def_APFBuilder_APlaceInOnePieceForTheMovesOfTwo

set_option autoImplicit false

namespace APFBuilder.StaysDrawn655

open APFSib.EachWayDerived APFSib.EveryRing APFSib.EverybodysRing APFSib.TheCalculussRing APFBuilder.TheCommonKnock651 APFBuilder.OnePiece655

variable {A B ι X : Type}

/-- the reverse of such a rearrangement is one too -/
theorem back {K L : Type} {a : ι → Option K} {b : ι → Option L} {p : Equiv.Perm ι} {s : Equiv.Perm K} (h : ∀ r, a (p r) = (a r).map s ∧ b (p r) = b r) (r : ι) :
    a (p.symm r) = (a r).map s.symm ∧ b (p.symm r) = b r := by
  have e := h (p.symm r)
  rw [Equiv.apply_symm_apply] at e
  refine ⟨?_, e.2.symm⟩
  rw [e.1, Option.map_map]
  simp

/-- **1. In one piece, no mark that stays through either tells one ring from another.** -/
theorem tells_no_ring_from_another {a : ι → Option A} {b : ι → Option B} (h : OnePieceByHolds a b) (m : ι → X) (k : StaysThroughEither a b m) (r r' : ι) :
    m r' = m r :=
  h (fun x => m x = m r) ⟨r, rfl⟩ (fun p s e x i => (k.1 p s e x).trans i) (fun p t e x i => (k.2 p t e x).trans i) r'

/-- **2. And that is all it says.** The place is one piece, by holds, exactly when no yes or no on its rings that stays through either tells one ring from
another. -/
theorem one_piece_iff (a : ι → Option A) (b : ι → Option B) :
    OnePieceByHolds a b ↔ ∀ m : ι → Prop, StaysThroughEither a b m → ∀ r r', m r' = m r := by
  refine ⟨fun h m k r r' => tells_no_ring_from_another h m k r r', fun h S n f g r' => ?_⟩
  obtain ⟨r, i⟩ := n
  refine cast (h S ⟨fun p s e x => propext ⟨fun j => ?_, f p s e x⟩, fun p t e x => propext ⟨fun j => ?_, g p t e x⟩⟩ r r').symm i
  · simpa using f p.symm s.symm (back e) (p x) j
  · simpa using g p.symm t.symm (back e) (p x) j

/-- **3. So where no such mark tells one ring from another, two are at one place** in the whole sense of MSG Sib 676, with each way of either there at some ring. -/
theorem two_at_one_place [Nonempty A] [Nonempty B] [DecidableEq ι] {a : ι → Option A} {b : ι → Option B}
    (mine : ∀ k, ∃ r, a r = some k) (yours : ∀ l, ∃ r, b r = some l) (h : ∀ m : ι → Prop, StaysThroughEither a b m → ∀ r r', m r' = m r) : TwoAtOnePlace a b :=
  (exactly mine yours).1 (by_holds ((one_piece_iff a b).2 h))

/-- **4. And a step of either is one act of everything there,** which is P10's second sentence. -/
theorem one_act_of_both [Nonempty A] [Nonempty B] [DecidableEq ι] {a : ι → Option A} {b : ι → Option B}
    (mine : ∀ k, ∃ r, a r = some k) (yours : ∀ l, ∃ r, b r = some l) (h : ∀ m : ι → Prop, StaysThroughEither a b m → ∀ r r', m r' = m r) (q : Rings ι) :
    turn (allOf a) q = turn (allOf b) q :=
  (one_act (two_at_one_place mine yours h) q).1

/-- **5. The control, and where the question lies.** On the diagonal which ring it is stays through either, and tells the two rings apart. But a rearrangement
that takes both along at once changes it. So it stays through what either does by itself, and not through all that the one occupant can do. -/
theorem on_the_diagonal :
    StaysThroughEither (fun r : Bool => some r) (fun r : Bool => some r) (fun r => r) ∧
    ∃ p : Equiv.Perm Bool, (∀ r, some (p r) = (some r).map p) ∧ ∀ r, p r ≠ r :=
  ⟨⟨fun _ _ e r => Option.some.inj (e r).2, fun _ _ e r => Option.some.inj (e r).2⟩, Equiv.swap true false, fun _ => rfl, by decide⟩

end APFBuilder.StaysDrawn655
