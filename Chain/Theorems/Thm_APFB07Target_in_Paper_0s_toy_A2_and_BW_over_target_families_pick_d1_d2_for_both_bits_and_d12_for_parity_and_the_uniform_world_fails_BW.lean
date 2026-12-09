/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFB07Target_in_Paper_0s_toy_A2_and_BW_over_target_families_pick_d1_d2_for_both_bits_and_d12_for_parity_and_the_uniform_world_fails_BW
title: In Paper 0's own toy, A2 and BW over the families that settle exactly the target pick {d1, d2} for both bits and {d12} for the parity, as the paper says; read loosely the parity has a tie no symmetry labels; and every uniform-cost world fails BW (a)
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Paper 0 v6.2.56 (pinned), lines 3408 to 3421 (the toy and what PLEC locates), 3337 (BW's
 countermodel), 4182 (R4). The definition nodes APFB07Target_A2OverFamiliesThatSettleExactlyTheTargetAndBWAsTheCountermodelsNegationWithRegimeRsSelection
 and APFB07Target_PaperZerosToyInterfaceTwoBitsAndTheirParity. The author, 2026-11-28 17:51 Pacific (calls A and B).
status: PROVED of SUPPLIED data. The toy's facts are checked by decide over all eight families of three
 distinctions and all sixteen pairs of states. The last theorem is for any interfaces and any cost type.
statement: in words.
 1. Target both bits: a family is a cheapest admissible one exactly when it is {d1, d2}.
 2. Target the parity, settled exactly: a family is a cheapest admissible one exactly when it is {d12}.
 3. Target the parity, settled loosely: {d12} and {d1, d2} are both cheapest.
 4. So on the loose reading BW (b) fails in the toy: no symmetry carries a family of one member to one of two.
 5 and 6. BW (b) holds in the toy for both targets, settled exactly.
 7. BW (a) holds in the toy.
 8 and 9. A2 over target families holds in the toy, with the families Paper 0 names realized.
 10. BW over target families holds in the toy, for both targets.
 11. Where every distinction at every interface costs the same, BW (a) fails.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFB07Target_PaperZerosToyInterfaceTwoBitsAndTheirParity
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false

namespace APFB07Target

/-- 1. Target both bits: the one cheapest admissible family is {d1, d2}. -/
theorem bits_cheapest_iff (F : Finset (Fin 3)) :
    IsCheapestAmong toyBits (Admissible toyBits) F ↔ F = {0, 1} := by
  revert F
  unfold IsCheapestAmong Admissible SettlesExactly InCapacity SameReadings cost
  dsimp only [toyBits]
  decide

/-- 2. Target the parity, settled exactly: the one cheapest admissible family is {d12}. -/
theorem parity_cheapest_iff (F : Finset (Fin 3)) :
    IsCheapestAmong toyParity (Admissible toyParity) F ↔ F = {2} := by
  revert F
  unfold IsCheapestAmong Admissible SettlesExactly InCapacity SameReadings cost
  dsimp only [toyParity]
  decide

/-- 3. Target the parity, settled loosely: {d12} and {d1, d2} are both cheapest. -/
theorem parity_loosely_tie :
    IsCheapestAmong toyParity (AdmissibleLoosely toyParity) {2} ∧
      IsCheapestAmong toyParity (AdmissibleLoosely toyParity) {0, 1} := by
  unfold IsCheapestAmong AdmissibleLoosely Settles InCapacity SameReadings cost
  dsimp only [toyParity]
  decide

/-- 4. On the loose reading no symmetry carries {d12} to {d1, d2}, so BW (b) fails in the toy. -/
theorem parity_loosely_not_controlled :
    ¬ ControlledSelection toyParity (AdmissibleLoosely toyParity) := by
  intro h
  obtain ⟨M, -, hM, hsym⟩ := h ⟨{2}, parity_loosely_tie.1.1⟩
  have h2 : ({2} : Finset (Fin 3)) ∈ M := (hM _).2 parity_loosely_tie.1
  have h01 : ({0, 1} : Finset (Fin 3)) ∈ M := (hM _).2 parity_loosely_tie.2
  obtain ⟨σ, -, hσ⟩ := hsym _ h2 _ h01
  have := congrArg Finset.card hσ
  rw [Finset.card_map] at this
  exact absurd this (by decide)

/-- The identity is a symmetry of any interface. -/
theorem symmetry_refl (I : Interface ℕ) : IsSymmetry I (Equiv.refl I.Dist) :=
  ⟨fun _ => rfl, Equiv.refl _, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

/-- 5. BW (b) holds in the toy with the target both bits. -/
theorem bits_controlled : ControlledSelection toyBits (Admissible toyBits) := by
  intro _
  refine ⟨{{0, 1}}, Finset.singleton_nonempty _, fun F => ?_, fun F hF G hG => ?_⟩
  · rw [Finset.mem_singleton, bits_cheapest_iff]
  · rw [Finset.mem_singleton] at hF hG
    subst hF; subst hG
    exact ⟨Equiv.refl _, symmetry_refl _, Finset.map_refl⟩

/-- 6. BW (b) holds in the toy with the target the parity, settled exactly. -/
theorem parity_controlled : ControlledSelection toyParity (Admissible toyParity) := by
  intro _
  refine ⟨{{2}}, Finset.singleton_nonempty _, fun F => ?_, fun F hF G hG => ?_⟩
  · rw [Finset.mem_singleton, parity_cheapest_iff]
  · rw [Finset.mem_singleton] at hF hG
    subst hF; subst hG
    exact ⟨Equiv.refl _, symmetry_refl _, Finset.map_refl⟩

/-- 7. BW (a) holds in the toy: {d1} and {d12} have one member each and cost 1 and 2. -/
theorem toy_not_every_equal_size_tie : NotEveryEqualSizeTie (fun _ : Unit => toyBits) := by
  refine ⟨(), {0}, {2}, ?_⟩
  unfold InCapacity cost
  dsimp only [toyBits]
  decide

/-- 8. A2 over target families holds in the toy with the target both bits, realized {d1, d2}. -/
theorem a2_bits : A2OverTargetFamilies (fun _ : Unit => toyBits) (fun _ => ({0, 1} : Finset (Fin 3))) :=
  fun _ _ => (bits_cheapest_iff _).2 rfl

/-- 9. A2 over target families holds in the toy with the target the parity, realized {d12}. -/
theorem a2_parity : A2OverTargetFamilies (fun _ : Unit => toyParity) (fun _ => ({2} : Finset (Fin 3))) :=
  fun _ _ => (parity_cheapest_iff _).2 rfl

/-- 10. BW over target families holds in the toy, both targets. -/
theorem bw_bits : BWOverTargetFamilies (fun _ : Unit => toyBits) :=
  ⟨toy_not_every_equal_size_tie, fun _ => bits_controlled⟩

theorem toy_parity_not_every_equal_size_tie : NotEveryEqualSizeTie (fun _ : Unit => toyParity) := by
  refine ⟨(), {0}, {2}, ?_⟩
  unfold InCapacity cost
  dsimp only [toyParity]
  decide

theorem bw_parity : BWOverTargetFamilies (fun _ : Unit => toyParity) :=
  ⟨toy_parity_not_every_equal_size_tie, fun _ => parity_controlled⟩

/-- 11. Where every distinction at every interface costs the same, BW (a) fails: the countermodel is excluded. -/
theorem uniform_fails_bw_a {Cost : Type} [AddCommMonoid Cost] [LE Cost] {ι : Type}
    (I : ι → Interface Cost) (μ : ι → Cost) (hμ : ∀ i d, (I i).eps d = μ i) :
    ¬ NotEveryEqualSizeTie I := by
  rintro ⟨i, F, G, -, -, hc, hne⟩
  apply hne
  unfold cost
  simp only [hμ, Finset.sum_const, hc]

end APFB07Target
