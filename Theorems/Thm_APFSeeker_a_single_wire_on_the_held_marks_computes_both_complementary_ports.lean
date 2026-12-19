/-
APF Foundation Ledger — private research, Seeker 295
name: APFSeeker_a_single_wire_on_the_held_marks_computes_both_complementary_ports
title: A single wire on the held marks computes both complementary ports
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 291, 293, 294 and master c9a3405e.
statement: A single wire on the held marks computes both complementary ports. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_OneBinaryContactWithBothHeldDriveSigns

set_option autoImplicit false

namespace Seeker.Switch295

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (readCell)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Domain089 (context89)
open APFMark.Inside (twoModulators Wire runWire)
open Seeker.Destination291
open APFTwoG (NumG)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open Seeker.Orbit101 (laps101 room101)
open Seeker.Reference292
open APFPaper6.TurnRule3 (V3)
open Seeker.Home293 (fits)
open APFTwoG.TwoWays (jquarter)
open Seeker.Track294 (view turn checked)
open APFSib.Predictor (run SameFuture)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem cost : charge sense ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators circuit)) ∪ ∅ ⊆ keys
  simpa only [Finset.union_empty] using Dispatch.wireCost circuit

theorem reset (s : Room) :
    (shown s).2.1 = s.2.1 ∧ put true (shown s) = finish s ∧
      context89 (shown s).2 1 = context89 s.2 1 := by
  refine ⟨?_,?_,?_⟩
  · funext i
    fin_cases i <;> rfl
  · refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext i <;> fin_cases i <;> rfl
  · refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> rfl

theorem ports (h : paired s a) :
    Cells151.bit (shown s) (site 0) = mixed a ∧
    Cells151.bit (shown s) (site 1) = !mixed a := by
  have x : value (s.2.2 0) = Interface149.input a.1 := congrArg Prod.fst h.1
  have y : value (s.2.2 9) = Interface149.input a.2 := congrArg Prod.fst h.2
  let l := Cells151.bit (Track294.shown s) (site 0)
  let r := !(!(value (s.2.2 0)) || !(value (s.2.2 9)))
  let X := fun u v : Bool => (!(!u || !(!v))) || (!(!(!u) || !v))
  change X l r = mixed a ∧ (!(X l r)) = !mixed a
  unfold l r
  rw [(Track294.bothPorts h).1,x,y]
  unfold mixed
  cases Track294.bit a <;> cases Interface149.input a.1 <;> cases Interface149.input a.2 <;> decide

theorem portIff (h : paired s a) (t : Bool) :
    Cells151.bit (shown s) (Track294.port t) = true ↔ t = mixed a := by
  obtain ⟨l,r⟩ := ports h
  cases t <;> simp only [Track294.port, Bool.false_eq_true, if_false, if_true,l,r]
  · cases mixed a <;> decide
  · exact eq_comm

end Seeker.Switch295
