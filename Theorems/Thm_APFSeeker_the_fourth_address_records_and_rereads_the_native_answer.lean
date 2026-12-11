/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_fourth_address_records_and_rereads_the_native_answer
title: Making the fourth-address answer and reading it again
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the original tied grid and Seeker 117.
status: On the supplied original world.
statement: The native probe writes the positive entry when its field guard succeeds. The native read returns the same entire room. Every subsequent execution keeps the positive entry.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheFourthAddressAndItsNativeRead
import Theorems.Thm_APFSeeker_the_first_extra_key_separates_the_two_reached_histories_exactly_when_the_whole_budget_allows_four
import Theorems.Thm_APFOne_in_the_one_world_no_step_undraws_a_grid_record_so_no_grid_record_is_a_mark_that_re_enters_along_a_step_its_words_carry_out

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Dispatch (Room)
open Seeker.Radius102 (test probeKey)

namespace Seeker.Record119

theorem address (q : V3) : probeKey .first q = Sum.inl (entry q) := rfl

/-- The making guard depends on the field. Its result specifies the entire book, field and memory. -/
theorem writeIff (q : V3) (y z : Room) : Executes step (test .first q) y z ↔
    TwoWaysGrid.openSecondAt q true y.1.2 ∧ z = written q y := by
  constructor
  · rintro ⟨w,⟨h,rfl⟩,rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨_,⟨h,rfl⟩,rfl⟩

theorem readIff (q : V3) (y z : Room) : Executes step (read q) y z ↔
    bit q y = true ∧ y = z := by
  constructor
  · rintro ⟨w,⟨h,rfl⟩,rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨_,⟨h,rfl⟩,rfl⟩

theorem afterWrite (q : V3) {y z : Room} (h : Executes step (test .first q) y z) :
    bit q z = true ∧ Executes step (read q) z z := by
  obtain ⟨_,rfl⟩ := (writeIff q y z).mp h
  have on : bit q (written q y) = true := by simp [bit,written]
  exact ⟨on,(readIff _ _ _).mpr ⟨on,rfl⟩⟩

/-- Making the same side a second time runs on the actual already-written room and fixes it. -/
theorem makeAgain (q : V3) {y z : Room} (h : Executes step (test .first q) y z) :
    bit q z = true ∧ Executes step (test .first q) z z := by
  refine ⟨(afterWrite q h).1,?_⟩
  obtain ⟨gate,rfl⟩ := (writeIff q y z).mp h
  apply (writeIff q _ _).mpr
  constructor
  · obtain ⟨p,hp⟩ := gate
    refine ⟨p,?_⟩
    simpa [written,TwoWaysGrid.madeF,TwoWaysGrid.madeSecondF,
      TwoWays.secondOpen,TwoWays.gainSecond,MarkWorld.SideOpen,MarkWorld.partOn] using hp
  · have field : TwoWaysGrid.madeF false q true (TwoWaysGrid.madeF false q true y.1.2) =
        TwoWaysGrid.madeF false q true y.1.2 := by
      funext p q'
      by_cases he : q' = q <;>
        simp [TwoWaysGrid.madeF,TwoWaysGrid.madeSecondF,he,TwoWays.gainSecond,MarkWorld.partOn]
    simp [written,Function.update_idem,field]

/-- The other entries, including the opposite side's address, retain their prior values. -/
theorem elsewhere (q : V3) {y z : Room} (h : Executes step (test .first q) y z)
    (a : TiedGrid.Rc) (ha : a ≠ entry q) : z.1.1 a = y.1.1 a := by
  obtain ⟨_,rfl⟩ := (writeIff q y z).mp h
  exact Function.update_of_ne ha ..

theorem freshIff (q : V3) {y z : Room} (h : Executes step (test .first q) y z) :
    (z.1.1 ≠ y.1.1 ↔ bit q y = false) ∧ (z.1.1 = y.1.1 ↔ bit q y = true) := by
  have on := (afterWrite q h).1
  have eqIff : z.1.1 = y.1.1 ↔ bit q y = true := by
    constructor
    · intro eq
      simpa only [bit,eq] using on
    · intro old
      obtain ⟨_,rfl⟩ := (writeIff q y z).mp h
      change Function.update y.1.1 (entry q) true = y.1.1
      funext a
      by_cases ha : a = entry q
      · subst a
        exact (Function.update_self ..).trans old.symm
      · exact Function.update_of_ne ha ..
  exact ⟨by rw [Ne,eqIff]; cases bit q y <;> decide, eqIff⟩

/-- Arbitrarily many reads of a retained entry leave the complete room fixed. -/
theorem readsIff (q : V3) (n : ℕ) (y z : Room) :
    Executes step (reads q n) y z ↔ bit q y = true ∧ y = z := by
  induction n generalizing y z with
  | zero => exact readIff q y z
  | succ n ih =>
    rw [reads,executes_append]
    constructor
    · rintro ⟨w,hs,ht⟩
      obtain ⟨on,rfl⟩ := (ih y w).mp hs
      exact ⟨on,((readIff q y z).mp ht).2⟩
    · rintro ⟨on,rfl⟩
      exact ⟨y,(ih y y).mpr ⟨on,rfl⟩,(readIff q y y).mpr ⟨on,rfl⟩⟩

theorem readCharge (q : V3) : charge (read q) = {probeKey .first q} := by
  simp [read,charge,Word.single,keptByFragments,keptFrag,TiedGrid.kf,probeKey,inlE]
  rfl

theorem readsCharge (q : V3) (n : ℕ) : charge (reads q n) = {probeKey .first q} := by
  induction n with
  | zero => exact readCharge q
  | succ n ih => rw [reads,charge_append,ih,readCharge,Finset.union_self]

/-- Every later executed word retains the drawn grid entry, including words changing the marks' context. -/
theorem retained (q : V3) {y z : Room} (h : Executes step (test .first q) y z)
    {t : Ctx} (u : Word Fr gTwo t) {v : St t} (hu : Executes step u z v) :
    v.1.1 (entry q) = true :=
  GridRecordsThm.grid_records_stay_drawn_along_words u z v hu (entry q) (afterWrite q h).1

/-- At any later visit to the original context, a positive run of native reads succeeds. -/
theorem rereadAfter (q : V3) {y z v : Room} (h : Executes step (test .first q) y z)
    (u : Word Fr gTwo gTwo) (hu : Executes step u z v) (n : ℕ) :
    Executes step (reads q n) v v :=
  (readsIff q n v v).mpr ⟨retained q h u hu,rfl⟩

end Seeker.Record119
