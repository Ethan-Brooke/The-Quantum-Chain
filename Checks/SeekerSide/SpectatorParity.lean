import Spectator

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter

namespace APFOne.RemoteRepair

def parity (p : V3) : Int := (p.x + p.y + p.z) % 2

def Supported (F : JField) (k : Int) : Prop :=
  ∀ p q, parity p ≠ k % 2 → F p q = zeroJ

def Mono {g : Ctx} (x : St g) : Prop := ∃ k : Int, Supported x.1.2 k

private theorem adjacent_parities (a : Fin 3) (p : V3) (k : Int)
    (off : parity p ≠ (k+1) % 2) :
    parity (MarkGrid.behind a p) ≠ k % 2 ∧ parity (MarkGrid.ahead a p) ≠ k % 2 := by
  fin_cases a <;> simp [parity, MarkGrid.behind, MarkGrid.ahead] at * <;> omega

private theorem tick_first_support (a : Fin 3) (F : JField) (k : Int) (on : Supported F k) :
    Supported (tickFirst a F) (k+1) := by
  intro p q off
  obtain ⟨back,front⟩ := adjacent_parities a p k off
  simp [tickFirst, MarkGrid.tickField, on _ q back, on _ q front, swapJ, MarkWorld.relay, zeroJ]

private theorem tick_second_support (a : Fin 3) (F : JField) (k : Int) (on : Supported F k) :
    Supported (tickSecond a F) k := by
  intro p q off
  simp [tickSecond, MarkGrid.tickField, fun r => on p r off, MarkWorld.relay, zeroJ]

private theorem gain_support (b : Bool) (p : V3) (s : Bool) (F : JField) (k : Int)
    (on : Supported F k) : Supported (madeF b p s F) k := by
  intro v w off
  cases b with
  | true =>
    by_cases hv : v = p
    · subst v
      cases s <;> simp [madeF, madeFirstF, on p w off, TwoWays.gainFirst, zeroJ]
    · simp [madeF, madeFirstF, hv]
  | false =>
    by_cases hw : w = p
    · subst w
      cases s <;> simp [madeF, madeSecondF, on v p off, TwoWays.gainSecond, MarkWorld.partOn, zeroJ]
    · simp [madeF, madeSecondF, hw]

/-- Every pair maker localizes the entire field to its first-site parity. -/
theorem mkPair_mono (a : GCtx) (b : MCtx) (p : V3) (u : Bool) (x : St (a,b)) :
    Mono (act (Fr.grid b (.mkPair a p u)) x) := by
  refine ⟨p.x + p.y + p.z, fun v w off => ?_⟩
  have h : v ≠ p := fun e => off (congrArg parity e)
  change onlyAtJ p p _ v w = zeroJ
  simp [onlyAtJ, h]

/-- Once a single first-site parity supports the field, every original
fragment preserves that property. Only a first-way tick swaps the parity. -/
theorem mono_act {g h : Ctx} (f : Fr g h) (x : St g) (hm : Mono x) : Mono (act f x) := by
  obtain ⟨k, on⟩ := hm
  cases f with
  | marks => exact ⟨k, on⟩
  | knockBoth =>
    refine ⟨k, fun p q off => ?_⟩
    change turnJ (x.1.2 p q) = zeroJ
    exact (turnJ_eq_zeroJ_iff _).mpr (on p q off)
  | grid b z =>
    cases z with
    | rd | rdPair => exact ⟨k, on⟩
    | mk way p side => exact ⟨k, gain_support way p side x.1.2 k on⟩
    | mkPair p side => exact mkPair_mono _ _ p side x
    | tick1 => exact ⟨k+1, tick_first_support _ x.1.2 k on⟩
    | tick2 => exact ⟨k, tick_second_support _ x.1.2 k on⟩

private theorem open_implies_local_parity (F : JField) (k : Int) (on : Supported F k)
    (p : V3) (ready : openPairAt p false F) : parity p = k % 2 := by
  by_contra off
  have cell := on p p off
  simp [openPairAt, pairOpen, cell, gainPair, zeroJ] at ready

theorem mono_excludes_two_probes (C : NNReal) (hC : 1 ≤ C) (p q : V3)
    (different : parity p ≠ parity q) (y : St gTwo) (hm : Mono y) :
    ¬ (InClass C gTwo y (probe p) ∧ InClass C gTwo y (probe q)) := by
  rintro ⟨hp, hq⟩
  obtain ⟨k, on⟩ := hm
  have atP := open_implies_local_parity _ k on p ((probe_iff C hC p y).mp hp)
  have atQ := open_implies_local_parity _ k on q ((probe_iff C hC q y).mp hq)
  exact different (atP.trans atQ.symm)

theorem target_accepts_both (C : NNReal) (hC : 1 ≤ C) (p q : V3)
    (different : parity p ≠ parity q) :
    InClass C gTwo (target p q) (probe p) ∧ InClass C gTwo (target p q) (probe q) := by
  refine ⟨(probe_iff C hC p _).mpr ?_, target_accepts_probe C hC p q (fun e => different (congrArg parity e.symm))⟩
  change pairOpen false (field p q p p)
  have localEq : field p q p p = TwoWays.singlet := by simp [field]
  rw [localEq]
  exact ByTheTie.at_the_tie_only_the_side_opposed_can_be_gained_and_each_way_can_gain_either_side.2.1

#print axioms mkPair_mono
#print axioms mono_act
#print axioms mono_excludes_two_probes
#print axioms target_accepts_both
end APFOne.RemoteRepair
