import GateGap
import PairHistory
import TieOrbit

set_option autoImplicit false
set_option maxRecDepth 8000
open APFPaper6.TurnRule3 APFMark.Inside LawsOfForm
open APFOne.ServiceMemory APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.GateSymmetry APFOne.ReciprocalPair APFOne.PaidRelativeTurn APFOne.RelativeRead
open APFPaper5.K1.SideAndRing (held)

namespace APFOne.PhysicalRelation

def endpoint (i j : Fin 8) (n : Nat) (s : St gTwo) :=
  ServingMotion.finish (PairHistory.prepare (PairHistory.separated i j n) (ServingMotion.finish s))

private noncomputable def realized (p : V3) (z : Ring) : St gTwo :=
  ((occTwo p).1, fun _ => marked, fun j =>
    if j.val = 9 then normal z.1 else
    if j.val ≥ 10 then normal (z.2 ⟨(j.val-10)%8,Nat.mod_lt _ (by decide)⟩) else Form.blank)

private theorem ring_realized (p : V3) (z : Ring) : GateWord.ring (realized p z) = z := by
  apply Prod.ext
  · exact APFPaper5.K1.a_simple_form_reads_as_it_is_named _
  · funext k
    fin_cases k <;> apply APFPaper5.K1.a_simple_form_reads_as_it_is_named

private theorem stable_cut (z : Ring) : held (two (two z)) ↔ held (two z) := by
  have cycle : two (two (two z)) = two z := (RingBasin.after_two z).1
  have lhs : two (two (two z)) ≠ two (two z) ↔ held (two (two z)) := (RingBasin.after_two (two z)).2.1
  have rhs : two (two z) ≠ two z ↔ held (two z) := (RingBasin.after_two z).2.1
  rw [cycle] at lhs
  exact lhs.symm.trans (ne_comm.trans rhs)

/-- On the original paid grid, equality of the two sets of assignments is decided
by the actual ring at the endpoint of the two complete services. -/
theorem exact_at_endpoint (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (i j : Fin 8) (n : Nat) :
    TieOrbit.obtainable (endpoint i j n s) = TieOrbit.gridAssignments p ↔
      held (GateGap.elapsed i j n (GateWord.ring s)) := by
  let out := endpoint i j n s
  have paidOut : out.1.1 (pairKey p) = true :=
    (congrArg (fun grid : APFPaper6.TiedGrid.St => grid.1 (pairKey p))
      (PairHistory.grid_same (PairHistory.separated i j n) (ServingMotion.finish s))).trans paid
  have eq := (TieOrbit.one_overlap_iff_exact C hc p out paidOut).2.2
  have long := physical_four_iff_survives C hc p out paidOut
  have test := eq.trans (long.trans (held_iff_asymmetry_survives _).symm)
  have after : GateWord.ring out = GateGap.elapsed i j n (GateWord.ring s) :=
    PairHistory.reads_served_separated i j n s
  change TieOrbit.obtainable out = TieOrbit.gridAssignments p ↔ held (two (GateWord.ring out)) at test
  rw [after] at test
  exact test.trans (stable_cut _)

/-- All 512 raw rings can occur on this very same original occupied grid.
For the given two visits this characterizes universal transfer in the physical
family, including necessity at the original inputs. -/
theorem same_grid_all_histories_iff (C : NNReal) (hc : 1 ≤ C) (p : V3) (i j : Fin 8) (n : Nat) :
    (∀ s : St gTwo, s.1 = (occTwo p).1 →
      TieOrbit.obtainable (endpoint i j n s) = TieOrbit.gridAssignments p) ↔
    innerPair i = true ∧ innerPair j = true ∧ n % 2 = 1 := by
  rw [← GateGap.all_inputs_iff]
  have base : (occTwo p).1.1 (pairKey p) = true := decide_eq_true rfl
  constructor
  · intro h z
    have e := (exact_at_endpoint C hc p (realized p z) base i j n).mp (h (realized p z) rfl)
    rwa [ring_realized] at e
  · intro h s grid
    have paid := (congrArg (fun g : APFPaper6.TiedGrid.St => g.1 (pairKey p)) grid).trans base
    exact (exact_at_endpoint C hc p s paid i j n).mpr (h _)

private def coords (t : St gTwo) := outputsAsCoords (secondOf t.2)

private def signed (z : Ring) : ℝ × ℝ × ℝ × ℝ := (signOf (z.2 3),signOf (z.2 7),0,0)

private theorem service_coords (t : St gTwo) : coords (ServingMotion.finish t) = coords t := by
  let f : (Inside → Form) → ℝ × ℝ × ℝ × ℝ := fun cells =>
    (signOf (value (cells 13)),signOf (value (cells 17)),0,0)
  change f ((ServingMotion.finish t).2.2) = f (t.2.2)
  exact congrArg f (funext (inside_through_service t))

private theorem two_quarters_move (z : Ring) : APFPaper5.K3.coordQuarter^[2] (signed z) ≠ signed z := by
  intro h
  have e := congrArg Prod.fst h
  change -signOf (z.2 3) = signOf (z.2 3) at e
  cases u : z.2 3 <;> simp [u,signOf] at e <;> norm_num at e

/-- The actual signed K3 coordinates of every complete-service continuation
rotate by its native quarter operator exactly on the branch that realizes the tie. -/
theorem exact_iff_carrier_quarters (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (i j : Fin 8) (n : Nat) :
    let out := endpoint i j n s
    TieOrbit.obtainable out = TieOrbit.gridAssignments p ↔
      ∀ k : Nat, outputsAsCoords (secondOf (ServingMotion.finish (moved out 0 k)).2) =
        APFPaper5.K3.coordQuarter^[k] (outputsAsCoords (secondOf out.2)) := by
  dsimp only
  let out := endpoint i j n s
  let z := U j (APFPaper5.K1.SideAndRing.knock^[n] (U i (two (GateWord.ring s))))
  have after : GateWord.ring out = two z := PairHistory.reads_served_separated i j n s
  have fit := exact_at_endpoint C hc p s paid i j n
  change TieOrbit.obtainable out = TieOrbit.gridAssignments p ↔ held (two z) at fit
  constructor
  · intro eq k
    have ready : held (GateWord.ring out) := after.symm ▸ fit.mp eq
    exact (service_coords _).trans ((congrArg outputsAsCoords
      (APFMark.Wired.the_two_parts_after_knocks_of_both_places 0 k out.2).2).trans
      (with_the_ring_settled_n_knocks_are_n_quarter_turns_of_the_carrier k _ ready))
  · intro h
    apply fit.mpr
    apply (RingBasin.after_two z).2.1.mp
    intro same
    have returned : two (GateWord.ring out) = GateWord.ring out := by rw [after]; exact same
    have kread : GateWord.ring (moved out 0 2) = two (GateWord.ring out) :=
      (congrArg readsCell (APFMark.Wired.the_two_parts_after_knocks_of_both_places 0 2 out.2).2).trans
        (knocks_given_the_cell_read_as_the_archives_knocks 2 _)
    have atTwo : coords (ServingMotion.finish (moved out 0 2)) = coords out :=
      (service_coords _).trans (congrArg signed (kread.trans returned))
    exact two_quarters_move (GateWord.ring out) ((h 2).symm.trans atTwo)

#print axioms exact_iff_carrier_quarters

#print axioms exact_at_endpoint
#print axioms same_grid_all_histories_iff
end APFOne.PhysicalRelation
