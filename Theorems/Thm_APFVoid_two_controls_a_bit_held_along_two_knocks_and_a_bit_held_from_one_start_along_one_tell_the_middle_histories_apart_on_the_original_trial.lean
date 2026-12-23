/-
name: APFVoid_two_controls_a_bit_held_along_two_knocks_and_a_bit_held_from_one_start_along_one_tell_the_middle_histories_apart_on_the_original_trial
title: Two controls: a bit held along two knocks, and a bit held from one start along one, tell the middle histories apart on the original trial
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. diagFacts, doubleHeld: the diagonal bit is read from the delivery, tells the two middle histories apart, and is held along two knocks of either member at a time.
 2. screenFacts, singleHeld: a fixed screen gives a bit that tells them apart and is held along one knock of either from one named start.
 3. screenCost, originalTrial: both controls are on the original launches, and the screen with its question is three epsilon for a yes.
 4. outside: whatever tells the two apart cannot be told at both delivery times.
note: So `excluded` needs both starts and one knock. The one record kept here is the original booking. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheDiagonalBitAFixedScreenAndABitHeldOnTheRoomWithTheBookingAsItsOneRecord
import Theorems.Thm_APFVoid_a_bit_held_at_both_middle_histories_along_one_knock_of_either_member_and_read_from_the_exchange_blind_delivery_does_not_tell_them_apart
import Theorems.Thm_APFVoid_after_any_finite_run_of_knocks_of_either_member_one_wire_fixed_by_its_length_brings_back_the_starting_heading_at_three_epsilon
import Definitions.Def_APFVoid_TheTwoMiddleHistoriesAndAReadingThatTheExchangeBlindDeliveryAllows
import Definitions.Def_APFVoid_ARunOfKnocksOfEitherMemberAndTheWireThatBringsBackTheHeadingFromItsLength

set_option autoImplicit false

namespace Astra.HeldControl316

open LawsOfForm APFOne APFPaper1.Continuation APFSib.Basement

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local Lead wireAt runAt see)

open Astra.SumKeeper316 Astra.ExchangeMates316 Astra.KnockAfterKeeper316

open Astra.CommonRead316 Astra.HeldCross316

theorem diagFacts : OnDelivery diagonal ∧ diagonal east ≠ diagonal west ∧
    ∀ (i : Bool) (a : Setting), diagonal (move i (move i a)) = !diagonal a := by
  unfold OnDelivery
  decide

theorem screenFacts : OnDelivery answer ∧ answer east ≠ answer west ∧
    ∀ (i : Bool) (a : Setting), stationary i a = leftSign →
      answer (move i a) = !answer a := by
  unfold OnDelivery
  decide +kernel

theorem screenCost {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}
    (p : paid C hr x w s) (book : booked s) (g : Gate) :
    let u := (watched true w).append (terminal g)
    let yes := g.eval (bit true (signAt s 0) (signAt s 1)) = true
    (InClass C gTwo x ⟨gTwo,u⟩ ↔ yes) ∧
      (yes → ∀ ε, Seeker.Price086.bill86 ε u = 3*ε) := by
  let z := runAt (lead g) (endRoom true s)
  have q := Seeker.Meet317.applyWire (funded p book true).1 (lead g) (fun _ => rfl)
  have h : value (z.2.2 0) = g.eval (bit true (signAt s 0) (signAt s 1)) := by
    change see (endRoom true s) g.expr = _
    rw [interpretation]
    exact congrArg (fun v => g.eval v) (funext (keptBits p book true))
  have test := Seeker.Cells151.readIff (.inr (0 : Fin 18)) z
  have ok (b : g.eval (bit true (signAt s 0) (signAt s 1)) = true) :=
    Seeker.Meet317.attach q (Astra.RawCrossed316.query 0) z.2
      ((test z).mpr ⟨h.trans b,rfl⟩) (fun _ => rfl) (Seeker.Cells151.cost (.inr (0 : Fin 18)))
  dsimp only [terminal]
  simp only [← Word.append_assoc]
  refine ⟨⟨?_,fun b => (ok b).2.1⟩, fun b => (ok b).2.2.2.2.1⟩
  intro adm
  obtain ⟨⟨fin,go⟩,_⟩ := (q.2.2.2.2.2 _).mp adm
  exact h.symm.trans ((test fin).mp go).1

private theorem orbit {P : Room → Prop} {F : Setting → Bool} {step : Room → Room} {s : Room}
    (start : P s) (book : ∀ z, P z → booked z) (keep : ∀ z, P z → P (step z))
    (flip : ∀ z, P z → F (CommonRead316.signs (step z)) = !F (CommonRead316.signs z)) :
    held F step s := by
  have all (n : ℕ) : P (step^[n] s) := by
    induction n with
    | zero => exact start
    | succ n ih => rw [Function.iterate_succ_apply']; exact keep _ ih
  constructor
  · intro t r _
    exact book _ (all t)
  · intro t
    change F (CommonRead316.signs (step^[t+1] s)) =
      value (.cross (normal (F (CommonRead316.signs (step^[t] s)))))
    rw [Function.iterate_succ_apply']
    exact (flip _ (all t)).trans (by cases F (CommonRead316.signs (step^[t] s)) <;> rfl)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

private theorem single (i : Bool) {z : Room} (p : ready C hr x z) :
    ready C hr x (place z (some i)) ∧
    CommonRead316.signs (place z (some i)) = move i (CommonRead316.signs z) := by
  obtain ⟨⟨v,q⟩,b⟩ := p
  obtain ⟨r,g,e⟩ := atCut q (some i)
  exact ⟨⟨⟨_,r⟩, by unfold booked; rw [g]; exact b⟩,e⟩

theorem doubleHeld (p : paid C hr x w s) (book : booked s) (i : Bool) :
    held diagonal (fun z => place (place z (some i)) (some i)) s := by
  apply orbit (P := ready C hr x) ⟨⟨_,p⟩,book⟩ (fun _ r => r.2)
  · exact fun _ r => (single i (single i r).1).1
  · intro z r
    rw [(single i (single i r).1).2,(single i r).2]
    exact diagFacts.2.2 i _

theorem singleHeld (p : paid C hr x w s) (book : booked s)
    (a : CommonRead316.signs s = anchor) (i : Bool) :
    held answer (fun z => place z (some i)) s := by
  let P (z : Room) := ready C hr x z ∧ stationary i (CommonRead316.signs z) = leftSign
  have atStart : P s := ⟨⟨⟨_,p⟩,book⟩,by rw [a]; cases i <;> rfl⟩
  apply orbit atStart (fun _ r => r.1.2)
  · intro z r
    have turn := single i r.1
    refine ⟨turn.1,?_⟩
    rw [turn.2]
    have unchanged : ∀ (j : Bool) (u : Setting), stationary j (move j u) = stationary j u := by decide
    exact (unchanged _ _).trans r.2
  · intro z r
    rw [(single i r.1).2]
    exact screenFacts.2.2 i _ r.2

theorem outside (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side i : Bool)
    (F : Setting → Bool) (diff : F east ≠ F west) :
    let x := Seeker.Source241.initial (Astra.Launch316.realInput side)
    ¬ (readable C hr x none F ∧ readable C hr x (some i) F) := by
  intro x obs
  obtain ⟨f,h⟩ := (CommonRead316.original C hc hr side i F).mp obs
  exact diff ((h east).trans ((congrArg f middle.1).trans (h west).symm))

/-- The two concrete controls start from the actual common preparation and its
    physical exchange. Every longer word here includes the fixed screen and query. -/
theorem originalTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side : Bool) :
    let x := Seeker.Source241.initial (Astra.Launch316.realInput side)
    ∃ (w : Local) (s : Room), paid C hr x w s ∧ booked s ∧
      ∀ swap : Bool,
      let v := before (if swap then w.append Seeker.Frame194.exchangeWord else w) true
      let z := first true (if swap then Seeker.Frame194.exchangeRoom s else s)
      let a := if swap then west else east
      paid C hr x v z ∧ CommonRead316.signs z = a ∧
      (∀ i, held diagonal (fun u => place (place u (some i)) (some i)) z) ∧
      (a = anchor → ∀ i, held answer (fun u => place u (some i)) z) ∧
      (InClass C gTwo x ⟨gTwo,(watched true v).append (terminal screen)⟩ ↔ answer a = true) ∧
      (answer a = true → ∀ ε, Seeker.Price086.bill86 ε ((watched true v).append (terminal screen)) = 3*ε) := by
  intro x
  obtain ⟨w,s,p,b,l,r,_⟩ := Astra.ExchangeMates316.original C hc hr side leftSign rightSign
  refine ⟨w,s,p,b,?_⟩
  intro swap v z a
  obtain ⟨pe,pw⟩ := starts p true
  obtain ⟨⟨se,te⟩,sw,tw⟩ := Astra.ExchangeMates316.signs p true
  have q : paid C hr x v z := by cases swap <;> first | exact pe | exact pw
  have bz : booked z := by cases swap <;> exact b
  have sa : CommonRead316.signs z = a := by
    cases swap
    · exact Prod.ext (se.trans (congrArg (moved true) l)) (te.trans r)
    · exact Prod.ext (sw.trans (congrArg (moved true) r)) (tw.trans l)
  refine ⟨q,sa,doubleHeld q bz,fun h => singleHeld q bz (sa.trans h),?_⟩
  have test := screenCost q bz screen
  change (_ ↔ answer (CommonRead316.signs z) = true) ∧ (answer (CommonRead316.signs z) = true → _) at test
  rwa [sa] at test

theorem namedAnchor : west = anchor := by decide

end Astra.HeldControl316
