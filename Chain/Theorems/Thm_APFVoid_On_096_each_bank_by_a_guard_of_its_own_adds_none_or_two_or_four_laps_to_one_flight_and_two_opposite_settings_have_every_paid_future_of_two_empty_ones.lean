/-
name: APFVoid_On_096_each_bank_by_a_guard_of_its_own_adds_none_or_two_or_four_laps_to_one_flight_and_two_opposite_settings_have_every_paid_future_of_two_empty_ones
title: On 096 each bank by a guard of its own adds none or two or four laps to one flight, and two opposite settings have every paid future of two empty ones
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 036, two local sign controls on one 096 flight (Closet void/member-local-units-096), 23 December 2026, 13:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. localRead, check, runs, chargePair: each guard asks of its own bank alone, and runs exactly when it fits.
 2. future, cancel: equal totals agree in every word, at every capacity.
note: The waits, and which setting takes which, are supplied. It is of one prepared family. It gives neither of the two family laws that P10 asks. P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_GuardsThatAskOneBankAndTheLapsThatTheyAdd
import Theorems.Thm_APFVoid_A_finished_total_keeps_a_question_of_its_own_old_port_open_through_every_paid_word_so_no_later_word_makes_it_like_another_and_one_bill_for_all_five_needs_nine_records

set_option autoImplicit false

noncomputable section

namespace Astra.LocalFlights096

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3 LawsOfForm

open APFMark.Inside (twoModulators Wire)

open OccupiedFlight (charge charge_append)

open UnitSeats096 (Seat held val before)

open HeldPortGate (acted applyWire)

open EmissionMultiplicity (W source kept state)

open Seeker.Dispatch (Room keys)

open Seeker.Lineage091 (move91)

open PortGate093 (flag)

open TicksBeforePair (site)

theorem localRead (a b : Seat) (n : Nat) (bank : Fin 2) (k : Seat) :
    flag (question bank k) (waiting a b n)=true ↔ k=(if bank=0 then a else b) := by
  change flag (question bank k) (held a b) = true ↔ _
  fin_cases bank <;> fin_cases k <;> fin_cases a <;> fin_cases b <;> decide +kernel

private theorem restore (a b : Seat) (n : Nat) (i : Fin 2) (k : Seat) :
    acted resetListed (acted (copying i k) (waiting a b n)) = waiting a b n := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · have embedded (m : Seeker.Contact.Memory) (f : Form) : APFMark.Inside.drawCell twoModulators.dims m (embed f)=f := by
        induction f <;> simp_all [APFMark.Inside.drawCell,embed]
      funext j
      change APFMark.Inside.drawCell _ _ (embed (kept.2.1 j)) = _
      rw [embedded]; fin_cases j <;> rfl
    · funext j; fin_cases j <;> rfl

theorem check (a b : Seat) (n : Nat) (i : Fin 2) (k : Seat) (u : Room) :
    Executes step (guarded i k) (waiting a b n) u ↔
    k=(if i=0 then a else b) ∧ u=waiting a b n := by
  have once (s t : Room) : Executes step (guard i k) s t ↔ flag (question i k) s=true ∧ t=acted (copying i k) s := by
    constructor
    · rintro ⟨_,⟨_,rfl⟩,_,⟨hit,rfl⟩,rfl⟩; exact ⟨hit,rfl⟩
    · rintro ⟨hit,rfl⟩; exact ⟨_,⟨trivial,rfl⟩,_,⟨hit,rfl⟩,rfl⟩
  constructor
  · intro go
    obtain ⟨m,pre,tail⟩ := (executes_append step _ _ _ _).mp go
    obtain ⟨hit,rfl⟩ := (once _ _).mp pre
    obtain ⟨_,⟨_,rfl⟩,rfl⟩ := tail
    exact ⟨(localRead _ _ _ _ _).mp hit,restore _ _ _ _ _⟩
  · rintro ⟨yes,rfl⟩
    exact (executes_append step _ _ _ _).mpr ⟨_,(once _ _).mpr ⟨(localRead _ _ _ _ _).mpr yes,rfl⟩,
      _,⟨trivial,rfl⟩,restore a b n i k⟩

private theorem advance (a b : Seat) (n d : Nat) : move91^[d] (waiting a b n) = waiting a b (n+d) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply',ih]; rfl

private theorem leg (a b : Seat) (n : Nat) (i : Fin 2) (k : Seat) (u : Room) :
    Executes step (arm i k) (waiting a b n) u ↔
    k=(if i=0 then a else b) ∧ u=waiting a b (n+duration k) := by
  have flight := (HeldPortFlight.flight (duration k) (waiting a b n)).1
  rw [advance] at flight
  constructor
  · intro run
    obtain ⟨_,pr,tail⟩ := (executes_append step _ _ _ _).mp run
    obtain ⟨yes,rfl⟩ := (check _ _ _ _ _ _).mp pr
    exact ⟨yes,(Seeker.Pair083.reached83 _ tail).symm.trans (Seeker.Pair083.reached83 _ flight)⟩
  · rintro ⟨yes,rfl⟩; exact (executes_append step _ _ _ _).mpr ⟨_,(check _ _ _ _ _ _).mpr ⟨yes,rfl⟩,flight⟩

theorem runs (a b l r : Seat) (u : Room) : Executes step (pair a b l r) source u ↔
    l=a ∧ r=b ∧ u=state (level a b) := by
  have f := (HeldPortFlight.flight 2 (waiting a b 0)).1
  rw [advance] at f
  have p : Executes step (launchWord a b) source (waiting a b 2) :=
    (executes_append step _ _ _ _).mpr ⟨_,(UnitSeats096.setup a b).1,f⟩
  have reset (n : Nat) : Executes step HeldRoute096.clean (waiting a b n) (state n) := by
    have h := HeldRoute096.cleanRun (waiting a b n)
    change Executes step _ _ ((state n).1,kept.2) at h
    rwa [← (EmissionMultiplicity.flightBook n).2] at h
  constructor
  · intro go
    obtain ⟨_,prior,cl⟩ := (executes_append step _ _ _ _).mp go
    obtain ⟨_,earlier,R⟩ := (executes_append step _ _ _ _).mp prior
    obtain ⟨_,st,L⟩ := (executes_append step _ _ _ _).mp earlier
    rw [(Seeker.Pair083.reached83 _ st).symm.trans (Seeker.Pair083.reached83 _ p)] at L
    obtain ⟨hl,rfl⟩ := (leg _ _ _ _ _ _).mp L
    obtain ⟨hr,rfl⟩ := (leg _ _ _ _ _ _).mp R
    change l=a at hl; change r=b at hr; subst l; subst r
    exact ⟨rfl,rfl,(Seeker.Pair083.reached83 _ cl).symm.trans (Seeker.Pair083.reached83 _ (reset _))⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact (executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
      ⟨_,(executes_append step _ _ _ _).mpr ⟨_,p,(leg _ _ _ _ _ _).mpr ⟨rfl,rfl⟩⟩,
       (leg _ _ _ _ _ _).mpr ⟨rfl,rfl⟩⟩,reset _⟩

theorem chargePair (a b l r : Seat) : charge (pair a b l r)=keys := by
  have wire (w : Wire twoModulators.dims) : charge (applyWire w) ⊆ keys := by
    change keptFrag _ _ _ (.marks (0,0) (.wire twoModulators w)) ∪ ∅ ⊆ keys
    rw [Finset.union_empty]; exact Seeker.Dispatch.wireCost _
  have fee (i : Fin 2) (k : Seat) : charge (guard i k) ⊆ keys := by
    change keptFrag _ _ _ (.marks (0,0) (.wire twoModulators (copying i k))) ∪
        ((∅ : Finset (Fin 2)).map (inrE gTwo) ∪ ∅) ⊆ keys
    rw [Finset.union_empty]; apply Finset.union_subset (Seeker.Dispatch.wireCost _)
    intro x h; obtain ⟨j,hj,_⟩ := Finset.mem_map.mp h; exact (Finset.notMem_empty j hj).elim
  have feeArm (i : Fin 2) (k : Seat) : charge (arm i k) ⊆ keys := by
    rw [arm,guarded,charge_append,charge_append,(HeldPortFlight.flight _ kept).2,Finset.union_empty]
    exact Finset.union_subset (fee _ _) (wire _)
  have reset : charge HeldRoute096.clean ⊆ keys := by
    change keptFrag _ _ _ (.marks (0,0) (.wire twoModulators _)) ∪ ∅ ⊆ keys
    rw [Finset.union_empty]; exact Seeker.Dispatch.wireCost _
  rw [pair,launchWord,charge_append,charge_append,charge_append,charge_append,(UnitSeats096.setup _ _).2,
    (HeldPortFlight.flight _ kept).2,Finset.union_empty,Finset.union_eq_left.mpr (feeArm _ _),
    Finset.union_eq_left.mpr (feeArm _ _),Finset.union_eq_left.mpr reset]

theorem future (a b : Seat) {g : Ctx} (u : Word Fr gTwo g) (C : NNReal) :
    InClass C gTwo source ⟨_,(chosen a b).append u⟩ ↔
      (∃ y,Executes step u (state (level a b)) y) ∧ ((keys ∪ charge u).card:NNReal) ≤ cap C gTwo := by
  change (_ ∧ ((charge _).card:NNReal) ≤ _) ↔ _
  rw [charge_append,chosen,chargePair]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨_,go⟩; obtain ⟨s,pr,tail⟩ := (executes_append step _ _ _ _).mp go
    exact ⟨_,((runs _ _ _ _ _).mp pr).2.2 ▸ tail⟩
  · rintro ⟨_,go⟩; exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,(runs _ _ _ _ _).mpr ⟨rfl,rfl,rfl⟩,go⟩⟩

theorem cancel (a b c d : Seat) (equal : val a+val b=val c+val d)
    {g : Ctx} (u : Word Fr gTwo g) (C : NNReal) :
    InClass C gTwo source ⟨_,(chosen a b).append u⟩ ↔ InClass C gTwo source ⟨_,(chosen c d).append u⟩ := by
  have same : level a b=level c d := by simp [UnitSeats096.val] at equal; unfold level duration; omega
  rw [future,future,same]

end Astra.LocalFlights096
