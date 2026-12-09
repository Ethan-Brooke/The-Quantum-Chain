import QuarterCriterion

set_option autoImplicit false
set_option maxRecDepth 8000
open LawsOfForm APFMark.Inside APFPaper5.K1.SideAndRing
open APFOne.TurnWriter APFOne.RelativeRead APFOne.OccupiedFlight APFOne.PaidRelativeTurn
open APFOne.ServiceMemory APFOne.QuarterCriterion APFPaper6.TurnRule3

namespace APFOne.GateSymmetry

abbrev RingState := APFPaper5.K1.SideAndRing.St
abbrev Gates := Fin 8 → Bool

/-- Exchange the two matching halves of the original NOR graph. -/
def partner (i : Fin 8) : Fin 8 :=
  match i.val with
  | 0 => 4 | 1 => 5 | 2 => 3 | 3 => 2 | 4 => 0 | 5 => 1 | 6 => 7 | _ => 6

def exchangeGates (s : Gates) : Gates := fun i => s (partner i)
def exchange (z : RingState) : RingState := (z.1,exchangeGates z.2)
def two (z : RingState) := APFPaper5.K1.SideAndRing.knock (APFPaper5.K1.SideAndRing.knock z)

theorem exchange_involutive : Function.Involutive exchange := by
  intro z
  refine Prod.ext rfl (funext ?_)
  intro i; fin_cases i <;> rfl

/-- The same gate involution respects the original update at either drive. -/
theorem update_commutes (a : Bool) (s : Gates) :
    exchangeGates (eightStep a s) = eightStep a (exchangeGates s) := by
  have flip (u v : Bool) : nor2 u v = nor2 v u := by simp [nor2,Bool.or_comm]
  funext i
  fin_cases i <;> first | rfl | exact flip _ _

theorem knock_commutes (z : RingState) :
    exchange (APFPaper5.K1.SideAndRing.knock z) = APFPaper5.K1.SideAndRing.knock (exchange z) := by
  have dwell (a : Bool) (s : Gates) (n : Nat) :
      exchangeGates (settle eightStep a n s) = settle eightStep a n (exchangeGates s) := by
    induction n with
    | zero => rfl
    | succ n ih => exact (update_commutes a _).trans (congrArg (eightStep a) ih)
  exact Prod.ext rfl (dwell (!z.1) z.2 4)

theorem two_commutes (z : RingState) : exchange (two z) = two (exchange z) :=
  (knock_commutes _).trans (congrArg APFPaper5.K1.SideAndRing.knock (knock_commutes z))

private def swapCode (v : RingBasin.Packed) : RingBasin.Packed :=
  (v.1,RingBasin.pack (exchangeGates (RingBasin.bits v.2)))

private theorem decode_swap (v : RingBasin.Packed) :
    RingBasin.decode (swapCode v) = exchange (RingBasin.decode v) :=
  Prod.ext rfl (RingBasin.bits_pack _)

private theorem decode_two (v : RingBasin.Packed) :
    RingBasin.decode (RingBasin.step (RingBasin.step v)) = two (RingBasin.decode v) := by
  rw [RingBasin.decode_step,RingBasin.decode_step,two]

/-- On the terminal states identified in the two-knock basin theorem, the
wiring symmetry is exactly the action of two further ordinary knocks. -/
theorem exchange_is_half_turn (z : RingState) : exchange (two z) = two (two z) := by
  have table : ∀ a : Bool, ∀ k : Fin 256,
      let v : RingBasin.Packed := (a,BitVec.ofNat 8 k.val)
      (RingBasin.settledCode v || RingBasin.shortCode v) = true →
        swapCode v = RingBasin.step (RingBasin.step v) := by decide +kernel
  let v := RingBasin.step (RingBasin.step (RingBasin.encode z))
  have terminal := RingBasin.terminal_cases (RingBasin.encode z)
  change (RingBasin.settledCode v || RingBasin.shortCode v) = true at terminal
  have eq : swapCode v = RingBasin.step (RingBasin.step v) := by
    simpa using table v.1 ⟨v.2.toNat,v.2.isLt⟩ (by simpa using terminal)
  have cut : RingBasin.decode v = two z :=
    (decode_two _).trans (congrArg two (RingBasin.decode_encode z))
  rw [←cut,←decode_swap,eq,decode_two]

/-- The criterion lives on the two-knock image. Entrance asymmetry which has
already disappeared cannot support the four-step response. -/
theorem held_iff_asymmetry_survives (z : RingState) :
    APFPaper5.K1.SideAndRing.held (two z) ↔ two (exchange z) ≠ two z := by
  rw [←two_commutes,exchange_is_half_turn]
  exact (RingBasin.after_two z).2.1.symm

/-- For any deterministic preparation commuting with the gate involution,
a symmetric input remains in the short regime after the fixed transient. -/
theorem symmetric_preparation_stays_short (f : RingState → RingState)
    (commutes : Function.Commute exchange f) (z : RingState) (fixed : exchange z = z) :
    two (two (f z)) = two (f z) := by
  rw [←exchange_is_half_turn,two_commutes,commutes z,fixed]

/-- A visible entrance asymmetry which the two-knock map erases. -/
theorem asymmetric_input_can_merge :
    let z := RingBasin.decode (false,2)
    exchange z = RingBasin.decode (false,32) ∧ exchange z ≠ z ∧ two (exchange z) = two z := by
  dsimp only
  have moved : exchange (RingBasin.decode (false,2)) = RingBasin.decode (false,32) := by
    refine Prod.ext rfl (funext ?_)
    intro i; fin_cases i <;> rfl
  refine ⟨moved,?_,?_⟩
  · intro eq
    exact Bool.noConfusion (show false = true from congrArg (fun t : RingState => t.2 1) eq)
  · rw [moved,←decode_two,←decode_two]
    rfl

/-- The same criterion for the served B01 classes in the original paid
two-ring world, with its full serving process left in place. -/
theorem physical_four_iff_survives (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : APFOne.St gTwo)
    (paid : s.1.1 (pairKey p) = true) :
    let z := readsCell (secondOf s.2)
    servedPhase C s 4 ≠ servedPhase C s 2 ↔ two (exchange z) ≠ two z := by
  dsimp only
  have period := paid_bit_decides_physical_turn C hc p s paid true
  have iffHeld := period.2.2.1.symm.trans period.2.2.2
  have cut : readsCell (secondOf (moved s 0 2).2) = two (readsCell (secondOf s.2)) :=
    (congrArg readsCell (APFMark.Wired.the_two_parts_after_knocks_of_both_places 0 2 s.2).2).trans
      (knocks_given_the_cell_read_as_the_archives_knocks 2 _)
  rw [cut] at iffHeld
  exact iffHeld.trans (held_iff_asymmetry_survives _)

#print axioms exchange_involutive
#print axioms update_commutes
#print axioms knock_commutes
#print axioms exchange_is_half_turn
#print axioms held_iff_asymmetry_survives
#print axioms symmetric_preparation_stays_short
#print axioms asymmetric_input_can_merge
#print axioms physical_four_iff_survives
end APFOne.GateSymmetry
