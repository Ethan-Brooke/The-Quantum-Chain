/-
APF Foundation Ledger — reconstruction for Sib 325 item 3.
name: APFSeeker_the_original_return_word_executes_at_each_clock_and_prices_every_continuation
title: The native return at each clock and its effect on the entire preceding bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original grid and whole-word commitment, Paper 1 Supplement v9.28, original flight trials 101 and 102 and Sib 325.
status: Original reached serving domain in the supplied world.
statement: A nonzero common home gain suffices for the original writer to restore the continuation reading at its old clock. Every suffix is charged together with the entire prefix.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheWaitAndReturnWordsAtTheOriginalFlightClock
import Theorems.Thm_APFSeeker_the_original_flight_reaches_its_sharp_support_and_its_profile_determines_depth_at_every_clock
import Theorems.Thm_APFSeeker_two_flights_and_the_home_writer_return_each_successful_original_finish_up_to_its_nonzero_gain

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField onlyAtJ gainPair zeroJ)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (site)
open APFOne.CornerScalar (state field joint num)
open APFMark.Inside (twoModulators)
open Seeker.Dispatch (Room keys)
open Seeker.Lineage091 (flightWord91 move91)
open Seeker.Lineage092 (served92)
open Seeker.Service097 (LocalWord)
open Seeker.Return (satisfies cls)
open Seeker.Price086 (bill86)
open Seeker.Derivation (sameWord)

namespace Seeker.Orbit101

theorem roomAdd101 (n m : ℕ) (y : Room) : room101 m (room101 n y) = room101 (n+m) y := by
  simp [room101,Nat.add_comm n m,Function.iterate_add_apply]

theorem roomScale101 (z : ℤ × ℤ) (n : ℕ) (y : Room) :
    room101 n (state z y) = state z (room101 n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [roomSucc101,roomSucc101,ih]
    change ((_,fly (field z _)),_) = ((_,field z (fly _)),_)
    simp only [fly,(CornerScalar.tick z _ _).2]
    rfl

private theorem scaledLive (z : ℤ × ℤ) (hn : z ≠ (0,0)) (j : TwoWays.Joint2)
    (hj : j ≠ zeroJ) : joint z j ≠ zeroJ := by
  have nz : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
    by_cases e : z.1 = 0
    · exact Or.inr fun f => hn (Prod.ext e f)
    · exact Or.inl e
  have side (s : Bool) (v : Num4) : MarkWorld.SideOpen s (num z v) ↔ MarkWorld.SideOpen s v := by
    rw [num,TwoWays.a_side_of_a_multiple_is_open_iff]; simp [nz]
  have eq0 (v : Num4) : num z v = ⟨0,0,0,0⟩ ↔ v = ⟨0,0,0,0⟩ := by
    apply not_iff_not.mp
    change (num z v ≠ ⟨0,0,0,0⟩) ↔ v ≠ ⟨0,0,0,0⟩
    rw [TwoWays.something_is_held_iff_a_side_is_open,TwoWays.something_is_held_iff_a_side_is_open,
        side _ _,side _ _]
  intro h
  apply hj
  exact Prod.ext ((eq0 _).mp (congrArg Prod.fst h)) ((eq0 _).mp (congrArg Prod.snd h))

/-- Capturing a nonzero common home gain executes the very same original bare writer. -/
theorem writerRun101 (C : NNReal) (hr : Respects C) (base y : Room) (hy : y ∈ served92 C hr base)
    (n : ℕ) (g : ℤ × ℤ) (hg : g ≠ (0,0)) (ht : homeGain n g) :
    Executes step (Word.single (writer site)) (room101 n y) (state g y) := by
  obtain ⟨_,_,_,run,_⟩ := hy
  obtain ⟨j,loc,paid,live⟩ := Seeker.Home100.servedShape run
  have proj : gainPair false ((room101 n y).1.2 site site) = joint g (gainPair false j) := by
    change gainPair false (((fly^[n]) y.1.2) site site) = _
    rw [loc]; exact ht j
  have book : Function.update y.1.1 (pairKey site) true = y.1.1 := by
    funext k; by_cases e : k = pairKey site
    · subst k; rw [Function.update_self,paid]
    · exact Function.update_of_ne e ..
  refine ⟨state g y,(WriterBoundary.writer_rule site _ _).2 ⟨?_,?_⟩,rfl⟩
  · rw [proj]; exact scaledLive g hg _ live
  · change state g y = ((Function.update y.1.1 (pairKey site) true,
       onlyAtJ site site (gainPair false ((room101 n y).1.2 site site))),y.2)
    rw [proj,book,CornerScalar.localized,← loc]; rfl

theorem backRun101 (C : NNReal) (hr : Respects C) (base y : Room) (hy : y ∈ served92 C hr base)
    (prior wait : ℕ) (g : ℤ × ℤ) (hg : g ≠ (0,0)) (ht : homeGain (prior+1+wait) g) :
    Executes step (backWord101 wait prior) (room101 (prior+1) y) (state g (room101 prior y)) := by
  apply (executes_append step _ _ _ _).mpr
  refine ⟨state g y,(executes_append step _ _ _ _).mpr ⟨_,lapRun101 wait _,?_⟩,?_⟩
  · rw [roomAdd101]; exact writerRun101 C hr base y hy _ _ hg ht
  · rw [← roomScale101]; exact lapRun101 _ _

end Seeker.Orbit101

open Seeker.Orbit101

namespace Seeker.Bill101

theorem restoredCharge101 (n wait : ℕ) : charge (restored101 n wait) = keys := by
  have old : keptFrag gTwo gTwo gTwo (writer site) ∪ charge (pKeepTwo site).val.2 = keys :=
    bill_at_every_phase 0 site
  have small : charge (Word.single (writer site)) ⊆ keys := by
    change keptFrag gTwo gTwo gTwo (writer site) ∪ ∅ ⊆ keys
    rw [Finset.union_empty,←old]
    exact Finset.subset_union_left
  rw [restored101,charge_append,outwardCharge101,backWord101,charge_append,charge_append,
    lapCharge101,lapCharge101,Finset.empty_union,Finset.union_empty,Finset.union_eq_left.mpr small]

theorem outwardTask101 (C : NNReal) (hr : Respects C) (x y : Room) (hy : y ∈ served92 C hr x) (n : ℕ) :
    satisfies C hr (room101 n y) := by
  obtain ⟨_,_,_,run,_⟩ := hy
  exact Seeker.Home100.taskOnFlight C hr run n

private theorem appendRuns {x z : Room} {p : LocalWord}
    (r : Executes step p x z) {h : Ctx} (u : Word Fr gTwo h) :
    (∃ t, Executes step (p.append u) x t) ↔ ∃ t, Executes step u z t := by
  constructor
  · rintro ⟨t,whole⟩
    obtain ⟨z',prior,later⟩ := (executes_append step _ _ _ _).mp whole
    have e := (Seeker.Pair083.reached83 _ prior).symm.trans (Seeker.Pair083.reached83 _ r)
    exact ⟨t,e ▸ later⟩
  · rintro ⟨t,tail⟩; exact ⟨t,(executes_append step _ _ _ _).mpr ⟨z,r,tail⟩⟩

theorem full101 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x y : Room)
    (orig : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (task : satisfies C hr y) (n wait : ℕ) (g : ℤ × ℤ) (hg : g ≠ (0,0))
    (ht : homeGain (n+1+wait) g) :
    let w := restored101 n wait
    let z := state g (room101 n y)
    Executes step w x z ∧ InClass C gTwo x ⟨gTwo,w⟩ ∧ satisfies C hr z ∧
    charge w = keys ∧ (∀ ε, bill86 ε w = 3*ε) ∧
    InClass C gTwo z = InClass C gTwo (room101 n y) ∧
    ∀ {h : Ctx} (u : Word Fr gTwo h),
      InClass C gTwo x ⟨h,w.append u⟩ ↔ InClass C gTwo x ⟨h,(outward101 n).append u⟩ := by
  intro w z
  have hy : y ∈ served92 C hr x := ⟨x,rfl,ad,orig,task⟩
  have go (k : ℕ) : Executes step (outward101 k) x (room101 k y) :=
    (executes_append step _ _ _ _).mpr ⟨_,orig,lapRun101 _ _⟩
  have trip : Executes step w x z :=
    (executes_append step _ _ _ _).mpr ⟨_,go _,backRun101 C hr x y hy _ _ _ hg ht⟩
  have paid : charge w = keys := restoredCharge101 n wait
  have met : satisfies C hr z := by
    intro d hd
    rw [show cls C z = cls C (room101 n y) from CornerScalar.physical C g hg _]
    exact outwardTask101 C hr x y hy n d hd
  refine ⟨trip,⟨⟨_,trip⟩,?_⟩,met,paid,Seeker.Service097.priced97 _ paid,CornerScalar.profile C g hg _,?_⟩
  · change calibration gTwo (charge w) ≤ cap C gTwo
    rw [paid]; exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · intro h u
    have price : resource gTwo ⟨h,w.append u⟩ = resource gTwo ⟨h,(outward101 n).append u⟩ := by
      change keptByFragments keptFrag gTwo (w.append u) = keptByFragments keptFrag gTwo ((outward101 n).append u)
      rw [APFB06.what_a_joined_word_keeps keptFrag gTwo w u,
          APFB06.what_a_joined_word_keeps keptFrag gTwo (outward101 n) u]
      exact congrArg (fun k : Finset (Rec gTwo) => k ∪ keptByFragments keptFrag gTwo u)
        (paid.trans (outwardCharge101 n).symm)
    change (_ ∧ calibration _ (resource _ _) ≤ _) ↔ (_ ∧ calibration _ (resource _ _) ≤ _)
    rw [price]
    exact and_congr_left fun _ => (appendRuns trip u).trans
      ((CornerScalar.word g hg u (room101 n y)).trans (appendRuns (go n) u).symm)

end Seeker.Bill101

open Seeker.Bill101

namespace Seeker.TickOrbit101

/-- The split is literal equality of the existing typed three-tick word. -/
theorem split101 (o : Offset) :
    (pre o).append (.cons (tick o) (tail o)) = flightWord91 := by cases o <;> rfl

private theorem preRun (o : Offset) (r : Room) : Executes step (pre o) r (placed o r) := by
  cases o with
  | first => rfl
  | second => exact ⟨_,⟨trivial,rfl⟩,rfl⟩
  | third => exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

private theorem tailRun (o : Offset) (r : Room) :
    Executes step (tail o) (act (tick o) (placed o r)) (move91 r) := by
  cases o with
  | first => exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  | second => exact ⟨_,⟨trivial,rfl⟩,rfl⟩
  | third => rfl

private theorem scale (o : Offset) (g : ℤ × ℤ) (r : Room) :
    placed o (state g r) = state g (placed o r) := by
  have one (d : GCtx) (s : St (d,twoModulators)) :
      act (.grid twoModulators (.tick2 d)) (state g s) = state g (act (.grid _ (.tick2 d)) s) :=
    Prod.ext (Prod.ext rfl (CornerScalar.tick g _ _).2) rfl
  cases o with
  | first => rfl
  | second => exact one (0,0) r
  | third => exact (congrArg (act (tick .second)) (one (0,0) r)).trans (one _ _)

/-- For each of the three possible cut positions the next native tick occurs.
    Starting at that tick's actual output, a typed physical word returns the
    old clock, old book, old whole memory and the old field scaled by g. -/
theorem returns101 (C : NNReal) (hr : Respects C) (base y : Room) (hy : y ∈ served92 C hr base)
    (o : Offset) (n wait : ℕ) (g : ℤ × ℤ) (hg : g ≠ (0,0)) (ht : homeGain (n+1+wait) g) :
    let r := placed o (room101 n y)
    step (clock o) (clock (next o)) (tick o) r (act (tick o) r) ∧
    Executes step (repair o n wait) (act (tick o) r) (state g r) ∧
    InClass C (clock o) (state g r) = InClass C (clock o) r := by
  intro r
  refine ⟨?_,?_,CornerScalar.profile C g hg r⟩
  · cases o <;> exact ⟨trivial,rfl⟩
  · apply (executes_append step _ _ _ _).mpr
    refine ⟨room101 (n+1) y,?_,(executes_append step _ _ _ _).mpr ⟨_,backRun101 C hr base y hy n wait g hg ht,?_⟩⟩
    · rw [roomSucc101]; exact tailRun o _
    · rw [← scale]; exact preRun o _

/-- Complete word equality ties the outgoing tick and the repair to the same
    history, starting with the original serving process. -/
theorem wholeWord101 (o : Offset) (n wait : ℕ) :
    loop o n wait = (outward101 n).append ((pre o).append (.cons (tick o) (repair o n wait))) := by
  unfold loop repair restored101 outward101
  rw [laps101]
  simp only [Word.append_assoc]
  rw [← split101 o]
  simp only [Word.append_assoc,Word.append]

/-- Every original suffix has the same complete-history admission answer;
    this includes the keys previously paid by the serving word. The original
    full task holds at the realigned service clock before the free tick prefix. -/
theorem history101 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x y : Room)
    (orig : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (task : satisfies C hr y) (o : Offset) (n wait : ℕ) (g : ℤ × ℤ) (hg : g ≠ (0,0))
    (ht : homeGain (n+1+wait) g) :
    let w := loop o n wait
    let z := state g (placed o (room101 n y))
    Executes step w x z ∧ InClass C gTwo x ⟨clock o,w⟩ ∧
    satisfies C hr (state g (room101 n y)) ∧ charge w = keys ∧
    (∀ ε : NNReal, ε * calibration gTwo (charge w) = 3*ε) ∧
    ∀ {h : Ctx} (v : Word Fr (clock o) h),
      InClass C gTwo x ⟨h,w.append v⟩ ↔
      InClass C gTwo x ⟨h,((outward101 n).append (pre o)).append v⟩ := by
  intro w z
  obtain ⟨go,_,met,price,_,_,future⟩ := full101 C hc hr x y orig ad task n wait g hg ht
  have free : charge (pre o) = ∅ := by cases o <;> rfl
  have paid : charge w = keys := by
    change charge ((restored101 n wait).append (pre o)) = keys
    rw [charge_append,price,free,Finset.union_empty]
  have travel : Executes step w x z := by
    apply (executes_append step _ _ _ _).mpr
    refine ⟨_,go,?_⟩
    change Executes step (pre o) (state g (room101 n y)) (state g (placed o (room101 n y)))
    rw [← scale]; exact preRun o _
  refine ⟨travel,⟨⟨_,travel⟩,?_⟩,met,paid,?_,?_⟩
  · change calibration gTwo (charge w) ≤ cap C gTwo
    rw [paid]; exact (ServingMotion.admitted_from_start C hc TicksBeforePair.site Finset.univ).2
  · intro ε; rw [paid,ServingMotion.exact_bill TicksBeforePair.site,mul_comm]
  · intro h v
    simpa only [w,loop,Word.append_assoc] using future ((pre o).append v)

/-- The actual scaled output at each tick position also completes its lap for
    free to the next aligned clock, where it fulfills the entire carried task. -/
theorem realigns101 (C : NNReal) (hr : Respects C) (x y : Room) (hy : y ∈ served92 C hr x)
    (o : Offset) (n : ℕ) (g : ℤ × ℤ) (hg : g ≠ (0,0)) :
    let v := Word.cons (tick o) (tail o)
    let r := state g (placed o (room101 n y))
    let z := state g (room101 (n+1) y)
    Executes step v r z ∧ charge v = ∅ ∧ satisfies C hr z := by
  intro v r z
  have eq : z = move91 (state g (room101 n y)) := by
    rw [show z = state g (room101 (n+1) y) from rfl,← roomScale101,roomSucc101,roomScale101]
  constructor
  · rw [eq]
    change Executes step (.cons (tick o) (tail o)) (state g (placed o (room101 n y))) _
    rw [← scale]
    refine ⟨_,⟨?_,rfl⟩,tailRun o _⟩
    cases o <;> trivial
  · refine ⟨?_,?_⟩
    · cases o <;> rfl
    · intro d hd
      rw [show cls C z = cls C (room101 (n+1) y) from CornerScalar.physical C g hg _]
      exact outwardTask101 C hr x y hy _ d hd

end Seeker.TickOrbit101
