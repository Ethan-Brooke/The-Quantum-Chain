/-
APF Foundation Ledger — reconstruction for Sib 325 item 3.
name: APFSeeker_the_continuation_profile_selects_the_return_word_on_every_reached_original_clock
title: The original continuation profile selects an admitted return at any reached flight clock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original grid and whole-word commitment, Paper 1 Supplement v9.28, original flight trials 101 and 102 and Sib 325.
status: Original reached serving domain in the supplied world.
statement: For a successful original serving history the complete continuation reading determines a word. That word executes on its reached state, preserves the original aligned task, pays exactly three keys and counts that prefix for every subsequent typed word.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_return_word_executes_at_each_clock_and_prices_every_continuation
import Theorems.Thm_APFSeeker_the_original_home_writer_has_a_common_nonzero_gaussian_gain_at_unbounded_flight_lengths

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

open Seeker.Orbit101 Seeker.Bill101 Seeker.TickOrbit101

namespace Seeker.AllDepth101

private theorem spec (n : ℕ) : n ≤ checkpoint101 n ∧ ∃ k, checkpoint101 n = 2*5^k := by
  induction n with
  | zero => exact ⟨by decide,0,rfl⟩
  | succ n ih =>
    obtain ⟨le,k,hk⟩ := ih
    by_cases h : n+1 ≤ checkpoint101 n
    · simpa [checkpoint101,h] using And.intro h (Exists.intro k hk)
    · have nz : 0 < checkpoint101 n := by rw [hk]; positivity
      rw [checkpoint101,if_neg h]
      refine ⟨by omega,k+1,?_⟩
      rw [hk,pow_succ]; ring

theorem checkpointGain101 (n : ℕ) : ∃ g : ℤ × ℤ, g ≠ (0,0) ∧
    homeGain (n+1+wait101 n) g := by
  obtain ⟨bound,k,e⟩ := spec (n+1)
  have d : n+1+wait101 n = 2*5^k := by unfold wait101; omega
  rw [d]
  exact Seeker.FlightSymbol.unboundedHome k

end Seeker.AllDepth101

open Seeker.AllDepth101

namespace Seeker.AllTicks101

/-- The gain and wait depend only on completed flights and work for every
original served input and all three positions of the native second-way clock. -/
theorem everyTick101 (n : ℕ) : ∃ g : ℤ × ℤ, g ≠ (0,0) ∧
    ∀ (o : Offset) (C : NNReal) (_ : 1 ≤ C) (hr : Respects C) (x y : Room),
      Executes step sameWord.val.2 x y → InClass C gTwo x sameWord.val → satisfies C hr y →
      let r := placed o (room101 n y)
      let w := loop o n (wait101 n)
      Executes step (repair o n (wait101 n)) (act (tick o) r) (state g r) ∧
      InClass C (clock o) (state g r) = InClass C (clock o) r ∧
      Executes step w x (state g r) ∧ InClass C gTwo x ⟨clock o,w⟩ ∧
      satisfies C hr (state g (room101 n y)) ∧ charge w = keys ∧
      (∀ ε : NNReal, ε * calibration gTwo (charge w) = 3*ε) ∧
      ∀ {h : Ctx} (v : Word Fr (clock o) h),
        InClass C gTwo x ⟨h,w.append v⟩ ↔
        InClass C gTwo x ⟨h,((outward101 n).append (pre o)).append v⟩ := by
  obtain ⟨g,hg,ht⟩ := checkpointGain101 n
  refine ⟨g,hg,?_⟩
  intro o C hc hr x y run ad met r w
  obtain ⟨_,back,profile⟩ := returns101 C hr x y ⟨x,rfl,ad,run,met⟩ o n _ g hg ht
  exact ⟨back,profile,history101 C hc hr x y run ad met o n _ g hg ht⟩

end Seeker.AllTicks101

namespace Seeker.Unlabelled102

theorem uniqueDepth102 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (o : Offset)
    (P : WordFrom Fr (clock o) → Prop) {n m : ℕ} (a : occurs102 C hr o P n) (b : occurs102 C hr o P m) :
    n = m := by
  obtain ⟨x,y,hy,h⟩ := a
  obtain ⟨x',y',hy',h'⟩ := b
  exact Seeker.Radius102.profileDepth102 C hc hr x y x' y' hy hy' n m o (h.trans h'.symm)

theorem depthOn102 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (base y : Room)
    (hy : y ∈ served92 C hr base) (o : Offset) (n : ℕ) :
    depthOf102 C hr o (InClass C (clock o) (placed o (room101 n y))) = n := by
  let P := InClass C (clock o) (placed o (room101 n y))
  have atN : occurs102 C hr o P n := ⟨base,y,hy,rfl⟩
  have ex : ∃ k, occurs102 C hr o P k := ⟨n,atN⟩
  change depthOf102 C hr o P = n
  rw [depthOf102,dif_pos ex]
  exact uniqueDepth102 C hc hr o P (Classical.choose_spec ex) atN

theorem advanced102 (o : Offset) (n : ℕ) (y : Room) :
    act (tick o) (placed o (room101 n y)) = placed (next o) (room101 (afterLap102 o n) y) := by
  cases o with
  | first | second => rfl
  | third => exact (roomSucc101 n y).symm

theorem pickOn102 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x y : Room)
    (hy : y ∈ served92 C hr x) (o : Offset) (n : ℕ) :
    pick102 C hr o (InClass C _ (act (tick o) (placed o (room101 n y)))) = repair o n (wait101 n) := by
  rw [advanced102,pick102,depthOn102 C hc hr x y hy]
  cases o <;> rfl

theorem returnFromProfile102 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x y : Room)
    (run : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (task : satisfies C hr y) (o : Offset) (n : ℕ) :
    let r := placed o (room101 n y)
    let advanced := act (tick o) r
    let chosen := pick102 C hr o (InClass C _ advanced)
    let w := (outward101 n).append ((pre o).append (.cons (tick o) chosen))
    ∃ g : ℤ × ℤ, g ≠ (0,0) ∧ Executes step chosen advanced (state g r) ∧
      InClass C (clock o) (state g r) = InClass C (clock o) r ∧
      Executes step w x (state g r) ∧ InClass C gTwo x ⟨clock o,w⟩ ∧
      satisfies C hr (state g (room101 n y)) ∧ charge w = keys ∧
      (∀ ε : NNReal, ε * calibration gTwo (charge w) = 3*ε) ∧
      ∀ {h : Ctx} (v : Word Fr (clock o) h),
        InClass C gTwo x ⟨h,w.append v⟩ ↔ InClass C gTwo x ⟨h,((outward101 n).append (pre o)).append v⟩ := by
  dsimp only
  rw [pickOn102 C hc hr x y ⟨x,rfl,ad,run,task⟩,← wholeWord101]
  obtain ⟨g,hg,h⟩ := Seeker.AllTicks101.everyTick101 n
  exact ⟨g,hg,h o C hc hr x y run ad task⟩

end Seeker.Unlabelled102
