/-
APF Foundation Ledger — reconstruction for Sib 325 item 3.
name: APFSeeker_the_original_flight_reaches_its_sharp_support_and_its_profile_determines_depth_at_every_clock
title: Sharp support determines the depth of the original flight at all three clocks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 101 original flight and tick cuts, 102 sharp profile depth, 105 launch commutator.
status: The supplied original serving world and its actual outward flights.
statement: Every original serving finish generates a frontier that advances exactly once per native tick. The original continuation reading distinguishes any two depths at a common clock.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheClockCutsAndExtremeSupportOfTheOriginalFlight
import Theorems.Thm_APFSeeker_two_flights_and_the_home_writer_return_each_successful_original_finish_up_to_its_nonzero_gain
import Theorems.Thm_APFSeeker_trial_091_six_ticks_at_no_added_address_the_home_reading_that_opens_the_writer_the_named_return_and_the_suppliers_they_use

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWays (Joint2 secondOpen)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond onlyAtJ openSecondAt gainPair)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay SideOpen)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFMark.Inside (twoModulators)
open Seeker.Lineage091 (flightWord91 move91)
open Seeker.Lineage092 (served92)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Service097 (LocalWord)
open Seeker.Coupling (height)
open Seeker.Orbit101 (room101)
open Seeker.TickOrbit101 (Offset placed clock)
open Seeker.Lineage091 (lapRuns91)

namespace Seeker.Coupling
/-- The two physical source neighbors lie one layer below and above the target. -/
theorem neighbors (p : V3) (k : Fin 3) :
    height (behind k p) = height p - 1 ∧ height (ahead k p) = height p + 1 := by
  fin_cases k <;> simp [height,behind,ahead] <;> omega
end Seeker.Coupling

namespace Seeker.Orbit101
theorem roomSucc101 (n : ℕ) (y : Room) : room101 (n+1) y = move91 (room101 n y) := by
  simp [room101,Function.iterate_succ_apply',move91,Seeker.Lineage091.lap91]

theorem lapRun101 (n : ℕ) (y : Room) : Executes step (laps101 n) y (room101 n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (executes_append step _ _ _ _).mpr ⟨_,ih,(lapRuns91 _ _).1.mpr (roomSucc101 n y)⟩

theorem lapCharge101 (n : ℕ) : charge (laps101 n) = ∅ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [laps101,charge_append,ih,show charge flightWord91 = ∅ from APFOne.SourceHandoff.free,Finset.empty_union]

end Seeker.Orbit101

namespace Seeker.Bill101
open Seeker.Orbit101 (lapCharge101)
theorem outwardCharge101 (n : ℕ) : charge (outward101 n) = keys := by
  rw [outward101,charge_append,Seeker.Coupling.cost.2.1,lapCharge101,Finset.union_empty]

end Seeker.Bill101

namespace Seeker.Radius102
open Seeker.Coupling (neighbors)
open Seeker.Orbit101 (roomSucc101)

private theorem behindAhead (k : Fin 3) (q : V3) : behind k (ahead k q) = q := by
  obtain ⟨a,b,c⟩ := q
  fin_cases k <;> simp [ahead,behind]

private theorem rise (k : Fin 3) {F : JField} {h : ℤ} (hf : sharp F h) :
    sharp (tickSecond k F) (h+1) ∧ visible (tickSecond k F) (h+1) := by
  obtain ⟨bound,q,atH,live⟩ := hf
  have beyond : bounded (tickSecond k F) (h+1) := by
    intro p v tall
    have lo := bound p (behind k v) (by rw [(neighbors v k).1]; omega)
    have hi := bound p (ahead k v) (by rw [(neighbors v k).2]; omega)
    simp [tickSecond,tickField,lo,hi,relay,zeroJ]
  let u := ahead k q
  have uq : height u = h+1 := (neighbors q k).2.trans (by rw [atH])
  have empty := bound site (ahead k u) (by rw [(neighbors u k).2,uq]; omega)
  have arrived : tickSecond k F site u = front (F site q) := by
    change tickSecond k F site (ahead k q) = _
    have far : F site (ahead k (ahead k q)) = zeroJ := empty
    simp only [tickSecond,tickField,behindAhead,far]
    rfl
  have fixed (j : Joint2) : front (front j) = front j := by simp [front,relay]
  have yes (j : Joint2) (nonzero : front j ≠ zeroJ) : secondOpen true (front j) := by
    simp [secondOpen,SideOpen,front,relay,zeroJ,Num4.mk.injEq] at nonzero ⊢
    tauto
  refine ⟨⟨beyond,u,uq,?_⟩,u,uq,site,?_⟩
  · rw [arrived,fixed]; exact live
  · rw [arrived]; exact yes _ live

private theorem startSharp (C : NNReal) (hr : Respects C) (base y : Room)
    (hy : y ∈ served92 C hr base) : sharp y.1.2 0 := by
  obtain ⟨x,_,_,run,_⟩ := hy
  obtain ⟨j,loc,_,live⟩ := Seeker.Home100.servedShape run
  have far : bounded y.1.2 0 := by
    intro p q gt
    have off : q ≠ site := by rintro rfl; exact (lt_irrefl 0) gt
    simp [loc,onlyAtJ,off]
  refine ⟨far,site,rfl,?_⟩
  rw [loc]
  simp only [onlyAtJ,and_self,if_true]
  intro eq
  apply live
  simp [front,gainPair,relay,zeroJ,Num4.mk.injEq] at eq ⊢
  omega

private theorem laps (C : NNReal) (hr : Respects C) (base y : Room) (hy : y ∈ served92 C hr base)
    (n : ℕ) : sharp (room101 n y).1.2 (3*(n : ℤ)) ∧
      (0 < n → visible (room101 n y).1.2 (3*(n : ℤ))) := by
  induction n with
  | zero => simpa [room101] using And.intro (startSharp C hr base y hy) (by omega : 0 < (0:ℕ) → visible y.1.2 0)
  | succ n ih =>
    have h := rise 0 (rise 2 (rise 1 ih.1).1).1
    rw [roomSucc101]
    rw [show (3*((n+1 : ℕ):ℤ))=3*(n:ℤ)+1+1+1 by push_cast; omega]
    exact ⟨h.1,fun _ => h.2⟩

/-- Exact support height at every native clock offset, on both independently
    variable opposed components of every reached original serving finish. -/
theorem height102 (C : NNReal) (hr : Respects C) (base y : Room) (hy : y ∈ served92 C hr base)
    (n : ℕ) (o : Offset) : sharp (reached n o y).1.2 (elapsed n o) ∧
      (0 < elapsed n o → visible (reached n o y).1.2 (elapsed n o)) := by
  obtain ⟨h,v⟩ := laps C hr base y hy n
  cases o with
  | first =>
    have e : elapsed n .first = 3*(n:ℤ) := by simp [elapsed,phaseTicks]
    rw [e]; exact ⟨h,fun hpos => v (by omega)⟩
  | second =>
    have e : elapsed n .second = 3*(n:ℤ)+1 := by simp [elapsed,phaseTicks]
    rw [e]; exact ⟨(rise 1 h).1,fun _ => (rise 1 h).2⟩
  | third =>
    have e : elapsed n .third = 3*(n:ℤ)+1+1 := by simp [elapsed,phaseTicks]; omega
    rw [e]; exact ⟨(rise 2 (rise 1 h).1).1,fun _ => (rise 2 (rise 1 h).1).2⟩

/-- The supremum is attained. Equal actual fields determine the same
    elapsed tick count, even for different completed original services. -/
theorem rawDepth102 (C : NNReal) (hr : Respects C) (b y b' y' : Room)
    (hy : y ∈ served92 C hr b) (hy' : y' ∈ served92 C hr b')
    (n m : ℕ) (o u : Offset)
    (eq : (reached n o y).1.2 = (reached m u y').1.2) : elapsed n o = elapsed m u := by
  obtain ⟨⟨hn,q,qn,lit⟩,_⟩ := height102 C hr b y hy n o
  obtain ⟨⟨hm,r,rm,lit'⟩,_⟩ := height102 C hr b' y' hy' m u
  apply le_antisymm <;> by_contra! k
  · exact lit (by rw [eq,hm site q (by omega)]; rfl)
  · exact lit' (by rw [←eq,hn site r (by omega)]; rfl)

theorem cost102 (o : Offset) (q : V3) :
    calibration (clock o) (resource (clock o) ⟨clock o,test o q⟩) = 1 := by
  change (({_} : Finset (Rec (clock o))).card : NNReal) = 1
  simp

theorem reading102 (C : NNReal) (hc : 1 ≤ C) (o : Offset) (q : V3) (x : St (clock o)) :
    InClass C (clock o) x ⟨clock o,test o q⟩ ↔ openSecondAt q true x.1.2 := by
  constructor
  · rintro ⟨⟨_,_,⟨ok,_⟩,_⟩,_⟩; exact ok
  · intro ok
    refine ⟨⟨_,_,⟨ok,rfl⟩,rfl⟩,?_⟩
    rw [cost102]
    exact hc.trans (le_add_of_nonneg_right zero_le)

/-- At a common clock, different depths always have different full original
    continuation profiles. One known way-write separates the selected pair. -/
theorem distinguish102 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b y b' y' : Room)
    (hy : y ∈ served92 C hr b) (hy' : y' ∈ served92 C hr b') (n m : ℕ) (less : n < m) (o : Offset) :
    ∃ q, height q = elapsed m o ∧ InClass C (clock o) (reached m o y') ⟨clock o,test o q⟩ ∧
      ¬ InClass C (clock o) (reached n o y) ⟨clock o,test o q⟩ := by
  have s := (height102 C hr b y hy n o).1.1
  have vm := (height102 C hr b' y' hy' m o).2 (by unfold elapsed; omega)
  obtain ⟨q,hq,ok⟩ := vm
  refine ⟨q,hq,(reading102 C hc o q _).mpr ok,?_⟩
  intro wrong
  obtain ⟨p,openAtQ⟩ := (reading102 C hc o q _).mp wrong
  have atQ := s p q (by rw [hq]; unfold elapsed; omega)
  rw [atQ] at openAtQ
  exact (by simp [TwoWays.secondOpen,SideOpen,zeroJ] at openAtQ)

theorem profileDepth102 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b y b' y' : Room)
    (hy : y ∈ served92 C hr b) (hy' : y' ∈ served92 C hr b') (n m : ℕ) (o : Offset)
    (eq : InClass C (clock o) (reached n o y) = InClass C (clock o) (reached m o y')) : n=m := by
  rcases lt_trichotomy n m with lt | same | gt
  · obtain ⟨q,_,yes,no⟩ := distinguish102 C hc hr b y b' y' hy hy' n m lt o
    exact False.elim (no ((congrFun eq ⟨clock o,test o q⟩).mpr yes))
  · exact same
  · obtain ⟨q,_,yes,no⟩ := distinguish102 C hc hr b' y' b y hy' hy m n gt o
    exact False.elim (no ((congrFun eq ⟨clock o,test o q⟩).mp yes))

end Seeker.Radius102
