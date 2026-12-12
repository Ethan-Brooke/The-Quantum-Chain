/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_native_prewrite_flights_from_the_original_pair_have_one_scalar_at_the_common_home
title: Independent native flights and common knocks give one scalar at the original home
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, original B06 preparations and the original home-column and all-length flight calculations.
status: Exact original paired preparations, with independent native grid clocks.
statement: Either native tick and the common knock preserve the form of the initial two flights. At aligned clocks their common home amplitude is a single real or imaginary multiple of the original raw joint.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheTwoNativeFlightsBeforeTheFirstHomeWrite
import Theorems.Thm_APFSeeker_the_native_home_gain_vanishes_exactly_at_odd_flight_lengths

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.TwoWaysGrid
open APFOne APFOne.CornerScalar
open APFOne.TicksBeforePair (site)
open Seeker.FlightSymbol (Slice advance impulse exchange gain)
namespace Seeker.Pre128

theorem initial (b : Bool) (m : Seeker.Contact.Memory) :
    Shape b 0 0 (FirstPairRecord.start site b m).1.2 := by
  refine ⟨0,0,(1,0),Or.inr rfl,?_⟩
  funext p q
  by_cases hp : p = site <;> by_cases hq : q = site <;> cases b <;>
    simp [FirstPairRecord.start,FirstPairRecord.rawJoint,staged,left,right,field,joint,num,
      pairF,onlyAt,onlyAtJ,zeroJ,TwoWays.pairOf,TwoWays.cmul,hp,hq]

theorem nextStage (i : Fin 3) (n : ℕ) (u : Num4) :
    ∃ k, tickField (i+1) (staged i n u) = staged (i+1) k u := by
  fin_cases i
  · exact ⟨n,rfl⟩
  · exact ⟨n,rfl⟩
  · refine ⟨n+1,?_⟩
    change advance ((advance^[n]) _) = (advance^[n+1]) _
    rw [Function.iterate_succ_apply']

theorem first {b i j F} (f : Shape b i j F) :
    Shape b (i+1) j (tickFirst (i+1) F) := by
  obtain ⟨n,m,c,h,rfl⟩ := f
  obtain ⟨k,eq⟩ := nextStage i n (left b)
  exact ⟨k,m,c,h,by rw [(CornerScalar.tick _ _ _).1,
    the_rule_for_the_first_way_carries_a_pair_as_a_pair,eq]⟩

theorem second {b i j F} (f : Shape b i j F) :
    Shape b i (j+1) (tickSecond (j+1) F) := by
  obtain ⟨n,m,c,h,rfl⟩ := f
  obtain ⟨k,eq⟩ := nextStage j m (right b)
  exact ⟨n,k,c,h,by rw [(CornerScalar.tick _ _ _).2,
    the_rule_for_the_second_way_carries_a_pair_as_a_pair,eq]⟩

theorem turn {b i j F} (f : Shape b i j F) : Shape b i j (turnField F) := by
  obtain ⟨n,m,c,h,rfl⟩ := f
  refine ⟨n,m,(-c.2,c.1),?_,?_⟩
  · rcases h with h | h
    · exact Or.inr h
    · exact Or.inl (by simp [h])
  · funext p q
    apply Prod.ext <;> apply Num4.ext <;>
      simp [field,joint,num,turnField,turnJ,turnInPlace,uTurn,qmul,TwoWays.cmul] <;> ring

theorem gainPure (n : ℕ) : Pure (gain n) := by
  by_cases odd : n % 2 = 1
  · rw [(Gain118.zeroIff n).mpr odd]; exact Or.inr rfl
  by_cases null : n = 0
  · subst n; exact Or.inr rfl
  by_cases mod4 : n % 4 = 0
  · have hn : n = 4*(n/4) := by omega
    have e := congrArg Complex.im (Gain118.four (n/4) (by omega))
    rw [← hn] at e
    right
    simpa [Gain118.amplitude,Complex.add_im,Complex.mul_im,← Nat.cast_pow] using e
  · have hn : n = 4*(n/4)+2 := by omega
    have e := congrArg Complex.re (Gain118.fourPlusTwo (n/4))
    rw [← hn] at e
    left
    simpa [Gain118.amplitude,Complex.add_re,Complex.mul_re,← Nat.cast_pow] using e

private theorem superTick (u : Num4) (f g : Slice) (k : Fin 3) :
    tickField k (superpose u f g) = superpose u (tickField k f) (tickField k g) := by
  funext p; apply Num4.ext <;>
    simp [superpose,tickField,MarkWorld.relay,nadd,num,TwoWays.cmul] <;> ring

theorem homeSlice (u : Num4) (n : ℕ) :
    (advance^[n]) (onlyAt site u) site = num (gain n) u := by
  have split : onlyAt site u = superpose u (impulse false) (impulse true) := by
    funext p
    by_cases e : p = site <;> apply Num4.ext <;>
      simp [onlyAt,impulse,superpose,num,nadd,TwoWays.cmul,e]
  have move (f g : Slice) :
      advance (superpose u f g) = superpose u (advance f) (advance g) := by
    simp only [advance,superTick]
  have moves : (advance^[n]) (superpose u (impulse false) (impulse true)) =
      superpose u ((advance^[n]) (impulse false)) ((advance^[n]) (impulse true)) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,move]
  rw [split,moves]
  simp only [superpose,FlightSymbol.equalDiagonal,Before117.upperReturn,exchange]
  apply Num4.ext <;> simp [nadd,num,TwoWays.cmul] <;> ring

theorem pureProduct (a b : ℤ × ℤ) (ha : Pure a) (hb : Pure b) :
    Pure (gaussianProduct a b) := by
  rcases ha with h | h <;> rcases hb with k | k <;> simp [Pure,gaussianProduct,h,k]

theorem home {b F} (s : Shape b 0 0 F) :
    ∃ v, Pure v ∧ F site site = joint v (FirstPairRecord.rawJoint b) := by
  obtain ⟨n,m,c,h,rfl⟩ := s
  refine ⟨gaussianProduct c (gaussianProduct (gain n) (gain m)),
    pureProduct _ _ h (pureProduct _ _ (gainPure n) (gainPure m)),?_⟩
  change joint c (TwoWays.pairOf ((advance^[n]) (onlyAt site (left b)) site)
    ((advance^[m]) (onlyAt site (right b)) site)) = _
  rw [homeSlice,homeSlice]
  cases b <;> apply Prod.ext <;> apply Num4.ext <;>
    simp [left,right,FirstPairRecord.rawJoint,gaussianProduct,joint,num,TwoWays.pairOf,TwoWays.cmul] <;> ring

end Seeker.Pre128
