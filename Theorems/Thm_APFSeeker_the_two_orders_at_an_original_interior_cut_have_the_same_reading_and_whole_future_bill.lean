/-
APF Foundation Ledger — reconstruction for Sib 325 item 3.
name: APFSeeker_the_two_orders_at_an_original_interior_cut_have_the_same_reading_and_whole_future_bill
title: At an original interior cut both orders agree on the same reading and on every future bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 101 original flight and tick cuts, 102 sharp profile depth, 105 launch commutator.
status: The supplied original serving world and its actual outward flights.
statement: The profile-indexed word executes and returns at the two neighboring native clocks. The supplied complete prefix to a previously repaired cut is priced from its original launch.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_scaled_reached_cut_preserves_the_original_word_and_whole_prefix_bill
import Theorems.Thm_APFSeeker_the_continuation_profile_selects_the_return_word_on_every_reached_original_clock

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.CornerScalar (state)
open Seeker.Dispatch (Room keys)
open Seeker.Lineage092 Seeker.Orbit101 Seeker.Bill101 Seeker.TickOrbit101
open Seeker.Return (satisfies cls)
open Seeker.Derivation (sameWord)

open Seeker.Unlabelled102

namespace Seeker.Commute105
private theorem endNil {a b : Ctx} (w : Word Fr a b) : w.append (.nil b) = w := by
  induction w with
  | nil => rfl
  | cons f _ ih => exact congrArg (Word.cons f) ih

private theorem startSucc (n : ℕ) (o : Offset) :
    (start n o).append (plus o) = start (afterLap102 o n) (next o) := by
  cases o with
  | first =>
    exact congrArg (fun w : Word Fr gTwo gTwo => w.append (plus .first)) (endNil (outward101 n))
  | second =>
    exact Word.append_assoc (outward101 n) (pre .second) (plus .second)
  | third =>
    apply Eq.trans (Word.append_assoc (outward101 n) (pre .third) (plus .third))
    change (outward101 n).append Seeker.Lineage091.flightWord91 = (outward101 (n+1)).append (.nil gTwo)
    exact (Word.append_assoc Seeker.Coupling.trial (laps101 n) Seeker.Lineage091.flightWord91).trans
      (endNil (outward101 (n+1))).symm

private theorem forward (o : Offset) (s : St (clock o)) :
    Executes step (plus o) s (act (tick o) s) := by
  cases o <;> exact ⟨_,⟨trivial,rfl⟩,rfl⟩

private theorem scaledStep (o : Offset) (g : ℤ × ℤ) (s : St (clock o)) :
    act (tick o) (state g s) = state g (act (tick o) s) := by
  cases o <;> exact Prod.ext (Prod.ext rfl (CornerScalar.tick g _ _).2) rfl

theorem sameCut (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x y : Room)
    (orig : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (task : satisfies C hr y) (o : Offset) (n : ℕ) :
    let r := placed o (room101 n y)
    let m := act (tick o) r
    let j := next o
    let k := afterLap102 o n
    let left := pick102 C hr o (InClass C _ m)
    let right := pick102 C hr j (InClass C _ (act (tick j) m))
    ∃ g h : ℤ × ℤ, g ≠ (0,0) ∧ h ≠ (0,0) ∧
      Executes step (left.append (plus o)) m (state g m) ∧
      Executes step (.cons (tick j) right) m (state h m) ∧
      Trip C x j ((round n o left).append (plus o)) (start k j) (state g m) m ∧
      Trip C x j (round k j right) (start k j) (state h m) m ∧
      InClass C (clock j) (state g m) = InClass C (clock j) (state h m) ∧
      (∀ a ∈ [g,h], ∃ z : Room, Executes step (.cons (tick j) (tail j)) (state a m) z ∧
        charge (.cons (tick j) (tail j)) = ∅ ∧ satisfies C hr z) := by
  intro r m j k left right
  have mid : m = placed j (room101 k y) := advanced102 o n y
  obtain ⟨g,hg,rg,_,wg,_,_,paid,_,future⟩ := returnFromProfile102 C hc hr x y orig ad task o n
  change Executes step left m (state g r) at rg
  change Executes step (round n o left) x (state g r) at wg
  change charge (round n o left) = keys at paid
  have move : Executes step (plus o) (state g r) (state g m) := by
    rw [← show act (tick o) (state g r) = state g m from scaledStep o g r]
    exact forward o _
  have wmove := (executes_append step _ _ _ _).mpr ⟨_,wg,move⟩
  have price : charge ((round n o left).append (plus o)) = keys := by
    rw [charge_append,paid,show charge (plus o) = ∅ by cases o <;> rfl,Finset.union_empty]
  have sel := returnFromProfile102 C hc hr x y orig ad task j k
  dsimp only at sel
  rw [← mid] at sel
  obtain ⟨h,hh,rh,prof,wh,ah,_,ph,bh,fh⟩ := sel
  have tickOK : step (clock j) (clock (next j)) (tick j) m (act (tick j) m) := by
    cases j <;> exact ⟨trivial,rfl⟩
  refine ⟨g,h,hg,hh,(executes_append step _ _ _ _).mpr ⟨_,rg,move⟩,⟨_,tickOK,rh⟩,
    ⟨wmove,⟨⟨_,wmove⟩,?_⟩,CornerScalar.profile C g hg _,price,?_,?_⟩,
    ⟨wh,ah,prof,ph,bh,fh⟩,(CornerScalar.profile C g hg m).trans prof.symm,?_⟩
  · change calibration gTwo (charge _) ≤ cap C gTwo
    rw [price]; exact (ServingMotion.admitted_from_start C hc TicksBeforePair.site Finset.univ).2
  · intro ε; rw [price,ServingMotion.exact_bill TicksBeforePair.site,mul_comm]
  · intro ctx v
    rw [← show (start n o).append (plus o) = start k j from startSucc n o]
    simpa only [round,start,Word.append_assoc] using future ((plus o).append v)
  · intro a ha
    have nz : a ≠ (0,0) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl <;> assumption
    rw [mid]
    exact ⟨_,realigns101 C hr x y ⟨x,rfl,ad,orig,task⟩ j k a nz⟩

/-- The selector is insensitive to a common nonzero field factor, including after
the real forward tick. Thus a preceding repair does not change either selection. -/
theorem picksScale (C : NNReal) (hr : Respects C) (o : Offset)
    (a : ℤ × ℤ) (ha : a ≠ (0,0)) (m : St (clock (next o))) :
    pick102 C hr o (InClass C _ (state a m)) = pick102 C hr o (InClass C _ m) ∧
    pick102 C hr (next o) (InClass C _ (act (tick (next o)) (state a m))) =
      pick102 C hr (next o) (InClass C _ (act (tick (next o)) m)) := by
  have linear (j : Offset) (r : St (clock j)) :
      act (tick j) (state a r) = state a (act (tick j) r) := by
    cases j <;> exact Prod.ext (Prod.ext rfl (CornerScalar.tick a _ _).2) rfl
  rw [linear,CornerScalar.profile C a ha,CornerScalar.profile C a ha]
  exact ⟨rfl,rfl⟩

/-- Both orders at a previously repaired cut, priced from the actual start of
the supplied history reaching that cut. Each dynamic word uses the scaled
room's own reading. Both outputs can execute the free full-task realignment. -/
theorem reachedCut (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x y : Room)
    (orig : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (task : satisfies C hr y) (o : Offset) (n : ℕ) (a : ℤ × ℤ) (ha : a ≠ (0,0))
    (p : Word Fr gTwo (clock (next o))) :
    let m := act (tick o) (placed o (room101 n y))
    let j := next o
    let l := (pick102 C hr o (InClass C _ (state a m))).append (plus o)
    let r := Word.cons (tick j) (pick102 C hr j (InClass C _ (act (tick j) (state a m))))
    Executes step p x (state a m) → charge p = keys →
    ∃ g h : ℤ × ℤ, g ≠ (0,0) ∧ h ≠ (0,0) ∧
      Trip C x j (p.append l) p (state a (state g m)) (state a m) ∧
      Trip C x j (p.append r) p (state a (state h m)) (state a m) ∧
      (∀ u ∈ [g,h], ∃ z : Room,
        Executes step (.cons (tick j) (tail j)) (state a (state u m)) z ∧
        charge (.cons (tick j) (tail j)) = ∅ ∧ satisfies C hr z) := by
  intro m j l r arrived paid
  obtain ⟨g,h,hg,hh,L,R,leftTrip,rightTrip,_,align⟩ := sameCut C hc hr x y orig ad task o n
  obtain ⟨le,re⟩ := picksScale C hr o a ha m
  have leftEq : l = (pick102 C hr o (InClass C _ m)).append (plus o) :=
    congrArg (fun v => v.append (plus o)) le
  have rightEq : r = Word.cons (tick j) (pick102 C hr j (InClass C _ (act (tick j) m))) :=
    congrArg (Word.cons (tick j)) re
  have leftKeys : charge l ⊆ keys := by
    rw [leftEq,← leftTrip.addresses,charge_append,charge_append]
    apply Finset.union_subset_union_left
    unfold round
    rw [charge_append,charge_append]
    apply Finset.Subset.trans _ Finset.subset_union_right
    apply Finset.Subset.trans _ Finset.subset_union_right
    exact Finset.subset_union_right
  have rightKeys : charge r ⊆ keys := by
    rw [rightEq,← rightTrip.addresses,round,charge_append,charge_append]
    exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right
  refine ⟨g,h,hg,hh,appendAtScaled C hc x j m a g ha hg p l arrived paid (leftEq.symm ▸ L) leftKeys,
    appendAtScaled C hc x j m a h ha hh p r arrived paid (rightEq.symm ▸ R) rightKeys,?_⟩
  intro u hu
  obtain ⟨z,travel,free,met⟩ := align u hu
  refine ⟨state a z,Seeker.Pair083.scale83 _ a ha travel,free,?_⟩
  unfold satisfies cls at met ⊢
  rw [CornerScalar.physical C a ha]
  exact met

end Seeker.Commute105
