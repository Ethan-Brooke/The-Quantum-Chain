/-
APF Foundation Ledger — private research, Seeker 304
name: APFSeeker_on_the_lit_receiver_the_eighteen_cell_tests_determine_the_complete_paid_future_at_fixed_grid_and_book
title: All eighteen internal readings are physically testable using the spent keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B01 and B06, R115 and master 215307ec.
statement: For two completed histories with equal grid and book, lit places and the same launch, agreement on the eighteen cells is equivalent to B01 equality and to agreement of all paid continuations.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_table_wire_is_free_on_the_whole_receiver_and_has_no_literal_two_sided_reverse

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

theorem litAgree {x y : Room} (g : x.1 = y.1) (lx : litAt x) (ly : litAt y)
    (mem : bits x = bits y) : agrees x y :=
  ⟨g,fun i => (lx i).trans (ly i).symm,congrFun mem⟩

/-- A single native read can ask about each of the eighteen internal cells. -/
theorem cellTest {hr : Respects C} {b : Bool} {p : LocalWord} {x : Room}
    (d : Complete C hr b p x) (j : Fin 18) :
    let test := Cells151.readCell (.inr j)
    (InClass C gTwo x ⟨gTwo,test⟩ ↔ bits x j = true) ∧
    (InClass C gTwo (launch b) ⟨gTwo,p.append test⟩ ↔ bits x j = true) := by
  intro test
  have fit := Profile186.budget C hr b _ _ d
  have cost : charge test ⊆ keys := Cells151.cost _
  have ex : (∃ z, Executes step test x z) ↔ bits x j = true :=
    ⟨fun ⟨z,hz⟩ => ((Cells151.readIff _ x z).mp hz).1,
      fun hx => ⟨x,(Cells151.readIff _ x x).mpr ⟨hx,rfl⟩⟩⟩
  constructor
  · exact ⟨fun yes => ex.mp yes.1,fun hx => ⟨ex.mpr hx,
      le_trans (Nat.cast_le.mpr (Finset.card_le_card cost)) fit⟩⟩
  · rw [d.2.2.2.2.2 test, Finset.union_eq_left.mpr cost,ex]
    exact and_iff_left fit

theorem observableBits {hr : Respects C} {b : Bool} {p q : LocalWord} {x y : Room}
    (d : Complete C hr b p x) (e : Complete C hr b q y)
    (g : x.1 = y.1) (lx : litAt x) (ly : litAt y) :
    (InClass C gTwo x = InClass C gTwo y ↔ bits x = bits y) ∧
    ((∀ {a : Ctx} (w : Word Fr gTwo a),
        InClass C gTwo (launch b) ⟨a,p.append w⟩ ↔
        InClass C gTwo (launch b) ⟨a,q.append w⟩) ↔ bits x = bits y) := by
  constructor
  · constructor
    · intro eq
      funext i
      apply Bool.eq_iff_iff.mpr
      rw [← (cellTest d i).1,← (cellTest e i).1,eq]
    · exact fun h => agree_gives_same_profile C _ _ (litAgree g lx ly h)
  · constructor
    · intro eq
      funext i
      apply Bool.eq_iff_iff.mpr
      exact (cellTest d i).2.symm.trans ((eq (Cells151.readCell (.inr i))).trans (cellTest e i).2)
    · intro h a w
      rw [d.2.2.2.2.2 w,e.2.2.2.2.2 w]
      exact and_congr (Return297.moves w (litAgree g lx ly h)).2 Iff.rfl

end Seeker.Return304
