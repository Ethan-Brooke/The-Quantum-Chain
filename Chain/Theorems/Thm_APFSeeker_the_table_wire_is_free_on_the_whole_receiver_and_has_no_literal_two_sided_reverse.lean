/-
APF Foundation Ledger — private research, Seeker 304
name: APFSeeker_the_table_wire_is_free_on_the_whole_receiver_and_has_no_literal_two_sided_reverse
title: A native wire with empty kept set and a raw obstruction
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B01 and B06, R115 and master 215307ec.
statement: The guarded wire implements its table with both places drawn and preserves interior values otherwise. Every output interior form has a constructor that prevents raw surjectivity.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_every_table_on_the_eighteen_interior_readings_has_a_native_mark_expression

set_option autoImplicit false

namespace Seeker.Return304
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Domain089 (context89)
open Seeker.Prepare150 (reached)
open Seeker.Time185 (startLeg)
open Seeker.Origin188
open APFOne.ReturnTest APFOne.TurnWriter
open Seeker.Timing299
open APFPaper5.K2 (heldFamily recordedClass)

open Seeker.Record300
open APFMark.Inside (twoModulators Wire)
open APFPaper5.K1.SideAndRing (held)
open Seeker.Split150 (tick)
open APFSib.E4Ring (ofCode)
open Seeker.Interface149 (input eight)
open Seeker.Prepare150 (nextPhase atPhase knocks)

open Seeker.Latch301
open APFPaper1.Enforce
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord KeepsNoRecord)

open Seeker.Recovery302
open APFSib.Basement (HeldOnD ReEnters)
open APFMark.Inside (runWire)

open Seeker.Reentry303

variable {C : NNReal} {n : Fin 4}

theorem runsWire (u : Wire twoModulators.dims) :
    APFPaper5.K2.ExecutesAs step (instruction u) (push u) := by
  intro x y
  constructor
  · rintro ⟨z,⟨_,rfl⟩,rfl⟩
    rfl
  · rintro rfl
    exact ⟨push u x,⟨trivial,rfl⟩,rfl⟩

theorem runOne (u : Wire twoModulators.dims) (x : Room) :
    Executes step (instruction u) x (push u x) := (runsWire u x _).mpr rfl

theorem leftAlone (e : Fin 18 → Expr) (x : Room) :
    (push (guarded e) x).1 = x.1 ∧ (push (guarded e) x).2.1 = x.2.1 := by
  refine ⟨rfl,?_⟩
  funext i
  fin_cases i <;> rfl

theorem guardedRead (e : Fin 18 → Expr) (x : Room) (i : Fin 18) :
    bits (push (guarded e) x) i =
      if readExpr x enabled then readExpr x (e i) else bits x i := by
  change readExpr x (selectBit enabled (e i) (pinBit i)) = _
  rw [atChoice,atPin]

theorem emptyKeys (e : Fin 18 → Expr) : charge (instruction (guarded e)) = ∅ := by
  have h : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators (guarded e)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨z,hz⟩ := (APFMark.Words.what_a_wire_keeps _ _ i).mp hi
    let x : Room := (home.1,z)
    apply hz
    by_cases l : litAt x
    · change (value ((push (guarded e) x).2.1 i) || _) = (value (x.2.1 i) || _)
      rw [(leftAlone e x).2,l]
      rfl
    · have old (j : Fin 18) : bits (push (guarded e) x) j = bits x j := by
        rw [guardedRead,if_neg (fun a => l ((atEnable x).mp a))]
      fin_cases i
      · change (value (x.2.1 0) || !bits (push (guarded e) x) 0) =
          (value (x.2.1 0) || !bits x 0)
        rw [old]
      · change (value (x.2.1 1) || !bits (push (guarded e) x) 9) =
          (value (x.2.1 1) || !bits x 9)
        rw [old]
  change (APFMark.Words.keptFrag _ _ _ (.wire _ (guarded e))).map (inrE gTwo) ∪ ∅ = ∅
  rw [h,Finset.map_empty,Finset.union_empty]

theorem tableOn (e : Fin 18 → Expr) (x : Room) (lit : litAt x) :
    bits (push (guarded e) x) = fun i => readExpr x (e i) := by
  funext i
  rw [guardedRead,if_pos ((atEnable x).mpr lit)]

theorem admitted (C : NNReal) (u : Wire twoModulators.dims)
    (none : charge (instruction u) = ∅) (x : Room) :
    InClass C gTwo x ⟨gTwo,instruction u⟩ := by
  refine ⟨⟨_,runOne u x⟩,?_⟩
  change calibration gTwo (charge (instruction u)) ≤ _
  rw [none]
  simp [calibration]

/-- A right inverse on all raw rooms would have to reach a blank cell. -/
theorem missesBlank (e : Fin 18 → Expr) :
    ¬ Function.Surjective (push (guarded e)) := by
  intro all
  let blankRoom : Room := (home.1,home.2.1,fun _ => Form.blank)
  obtain ⟨x,h⟩ := all blankRoom
  have b := congrArg (fun z : Room => z.2.2 0) h
  change Form.beside _ _ = Form.blank at b
  cases b

theorem noRaw (C : NNReal) (e : Fin 18 → Expr) (w : LocalWord) :
    ¬ IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
        (fun g u j => j ∈ resource g u) step (instruction (guarded e)) w := by
  rintro ⟨_,_,f,g,go,_,_,back⟩
  apply missesBlank e
  intro x
  exact ⟨g x, ((go _ _).mp (runOne (guarded e) (g x))).trans (back x)⟩

end Seeker.Return304
