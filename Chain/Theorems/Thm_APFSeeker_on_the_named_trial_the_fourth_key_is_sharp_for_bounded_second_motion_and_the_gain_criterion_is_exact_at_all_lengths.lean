/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_on_the_named_trial_the_fourth_key_is_sharp_for_bounded_second_motion_and_the_gain_criterion_is_exact_at_all_lengths
title: The exact budget boundary on the original trial
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, original APFOne and Paper 6 grid, 111A item 3, Seeker 115 and 116.
status: Supplied original world. The arbitrary length criterion is about the original gain.
statement: The reached cuts agree on all short tests exactly below the fourth key. At all lengths the only additional question is the scalar zero pattern. Both complete histories retain the full original service.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_first_extra_key_separates_the_two_reached_histories_exactly_when_the_whole_budget_allows_four

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.MarkGrid (tickField onlyAt behind ahead)
open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField tickFirst tickSecond swapJ zeroJ gainPair onlyAtJ)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.CornerScalar (state joint field num)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (site)
open Seeker.FlightSymbol (Slice gain advance impulse exchange)
open Seeker.Dispatch (keys Room)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101 roomAdd101)
open Seeker.Return (satisfies)
open Seeker.Order102 (previous102)
open Seeker.Price086 (bill86)
open Seeker.Reuse116

namespace Seeker.Before117

private theorem forcesOld (C : NNReal) (small : cap C gTwo < 4) {x : Room}
    (p : Word Fr gTwo gTwo) (paid : charge p = keys) (u : WordFrom Fr gTwo)
    (ok : remaining C x p u) : resource gTwo u ⊆ keys := by
  have h : ((charge (p.append u.2)).card : NNReal) < 4 := lt_of_le_of_lt ok.2 small
  have count : (charge (p.append u.2)).card < 4 := by exact_mod_cast h
  exact (paidKeys _ _ paid).mp (by omega)

theorem shortBoundary (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (met : satisfies C hr y) (b : Bool) :
    (∀ u : WordFrom Fr gTwo, seconds u.2 + 3 * previous102 b < 15 →
       (remaining C x (prefixWord b .recover) u ↔ remaining C x (prefixWord b .onward) u)) ↔
    cap C gTwo < 4 := by
  constructor
  · intro h
    obtain ⟨q,_,_,e,_,_,_,no,yes⟩ := extraAddress C hc hr run ad met b
    apply lt_of_not_ge
    intro enough
    apply no
    apply (h ⟨gTwo,Seeker.Radius102.test .first q⟩ ?_).mpr (yes.mpr enough)
    change seconds (Seeker.Radius102.test .first q) + 3 * previous102 b < 15
    rw [e]
    cases b <;> decide
  · intro small u early
    have a := (routeFacts C hc hr run b .recover).2.2.2.1
    have d := (routeFacts C hc hr run b .onward).2.2.2.1
    constructor
    · intro ok
      exact (shortTests C hc hr run ad met b u (forcesOld C small _ a u ok) early).mp ok
    · intro ok
      exact (shortTests C hc hr run ad met b u (forcesOld C small _ d u ok) early).mpr ok

/-- Exact unrestricted criterion. The fourth key obstruction and the
coefficient condition are proved necessary as well as sufficient. -/
theorem allBoundary (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (met : satisfies C hr y) (b : Bool) :
    remaining C x (prefixWord b .recover) = remaining C x (prefixWord b .onward) ↔
    cap C gTwo < 4 ∧ (∀ n : ℕ, 2 ≤ n → (gain n = (0,0) ↔ n % 2 = 1)) := by
  rw [← supportIff C hc hr run ad met b]
  constructor
  · intro eq
    exact ⟨(shortBoundary C hc hr run ad met b).mp (fun u _ => iff_of_eq (congrFun eq u)),
      fun u _ => iff_of_eq (congrFun eq u)⟩
  · rintro ⟨small,tests⟩
    funext u
    apply propext
    have a := (routeFacts C hc hr run b .recover).2.2.2.1
    have d := (routeFacts C hc hr run b .onward).2.2.2.1
    exact ⟨fun ok => (tests u (forcesOld C small _ a u ok)).mp ok,
      fun ok => (tests u (forcesOld C small _ d u ok)).mpr ok⟩

theorem named117 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (side b : Bool) (m : Seeker.Contact.Memory) :
    let x := FirstPairRecord.start site side m
    let y := flatFinish m
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x y ∧ satisfies C hr y ∧
    (∀ r, Executes step (prefixWord b r) x (finish b r y) ∧
      InClass C gTwo x ⟨gTwo,prefixWord b r⟩ ∧ satisfies C hr (finish b r y) ∧
      charge (prefixWord b r) = keys ∧ (∀ ε, bill86 ε (prefixWord b r) = 3*ε) ∧
      ∀ {t : Ctx} (u : Word Fr gTwo t),
        InClass C gTwo x ⟨t,(prefixWord b r).append u⟩ ↔
        (∃ v, Executes step u (finish b r y) v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) ∧
    InClass C gTwo (finish b .recover y) ≠ InClass C gTwo (finish b .onward y) ∧
    ((∀ u : WordFrom Fr gTwo, seconds u.2 + 3 * previous102 b < 15 →
       (remaining C x (prefixWord b .recover) u ↔ remaining C x (prefixWord b .onward) u)) ↔
       cap C gTwo < 4) ∧
    (SameTests C x b ↔ ∀ n : ℕ, 2 ≤ n → (gain n = (0,0) ↔ n % 2 = 1)) ∧
    (remaining C x (prefixWord b .recover) = remaining C x (prefixWord b .onward) ↔
       cap C gTwo < 4 ∧ (∀ n : ℕ, 2 ≤ n → (gain n = (0,0) ↔ n % 2 = 1))) := by
  intro x y
  obtain ⟨present,member,ad,run,met,_,_,distinct,_⟩ := named116 C hc hr side b m
  refine ⟨present,member,ad,run,met,?_,distinct,shortBoundary C hc hr run ad met b,
    supportIff C hc hr run ad met b,allBoundary C hc hr run ad met b⟩
  intro r
  obtain ⟨go,ok,full,paid,price,_⟩ := routeFacts C hc hr run b r
  exact ⟨go,ok,full,paid,price,fun u => Seeker.Ring109.suffixAfterThreeKeys C _ go paid u⟩

end Seeker.Before117
