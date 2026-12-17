/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-15; not gated, not reviewed)
name: APFSib_rings_joined_through_their_drive_slots_each_world_knock_settles_in_a_chain_ring_r_is_knocked_once_every_2_to_the_r_and_in_a_tree_the_children_take_turns
title: Rings joined through their drive slots: each knock of the world settles; in a chain, ring r is knocked once
 every 2^r knocks; in a tree, the two children take turns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-15 23:36 Pacific: "lets formalize these parts: ... Many rings joined through their
 drive slots".
status: PROVED (standard axioms) of the SUPPLIED joining (this seat's construction; not on file).
statement: in words. Every ring is E4, stepping all its marks at once; its drive slots (marks 0 and 4, the slots that
 hold the input) read the world's input or a named output of another ring.
 1. A joined ring steps as E4 does at the input its drive slots read.
 2. The chain after N knocks of the world (ring r at held state (N / 2^r) mod 4, ring r + 1 driven by mark 3 of
    ring r) is at rest, for every number of rings and every N.
 3. That configuration depends on N only modulo 2^(k + 1).
 4. With two, three and four rings, every knock of the world settles: from the configuration after N knocks, crossing
    the world's input brings the whole chain to the configuration after N + 1 knocks, at step 7, 9 and 11, for every
    N. (Checked by the kernel over one cycle of N, then carried to every N by 3.)
 5. In the chain, for every number of rings, the input of ring r turns at the (N + 1)-th knock of the world exactly
    when 2^r divides N + 1: ring r is knocked once every 2^r knocks of the world.
 6. The tree (ring 0 driven by the world, ring 1 by its mark 3, ring 2 by its mark 7) is at rest after every N,
    and every knock of the world settles at step 8.
 7. In the tree the two children take turns: at the (N + 1)-th knock of the world ring 1 is knocked exactly when
    N + 1 is even, and ring 2 exactly when it is odd.
note: What it shows. Put one ring's output in another's drive slots and the rings run as a counter: each ring halves
 the rate of the ring driving it, and a ring's two outputs drive two rings in turn. The chain is a ripple counter in
 circuit terms. What it does not show. That places are joined this way: nothing on file says what drives a place's
 input, and this joining runs one way, with nothing read back by the driving ring; the grid's links on file carry a
 number between places both ways and are not these. The settling of every knock is typed for two to four rings in a
 chain and for the tree of three; the rest (2) and the rate (5) are typed for every number of rings. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoMemoriesTheirKnockStraightUpAndCrossedDownAndRingsJoinedThroughTheirDriveSlotsInAChainAndATree

set_option autoImplicit false

namespace APFSib.TwoMemories

open APFSib.EightMarks APFSib.FifthRest

/-- **1.** A joined ring steps as E4 does at the input its drive slots read. -/
theorem a_joined_ring_steps_as_E4_at_its_drive {k : ℕ} (d : Drive k) (w : Bool)
    (z : Fin k → Fin 8 → Bool) (r : Fin k) :
    stepJoined d w z r = step e4Net (driveValue d w z r) (z r) := rfl

/-- Each held state rests at its own input. -/
theorem held_states_rest : ∀ c : Fin 4, step e4Net (inputAt c) (e4HeldStates c) = e4HeldStates c := by
  decide

/-- Output 3 is marked at held states 2 and 3. -/
theorem output_three_marked (c : Fin 4) : e4HeldStates c 3 = decide (2 ≤ c.val) := by
  revert c; decide

/-- In the chain, ring `r`'s drive reads the input of its own held state. -/
theorem chain_drive_reads (k N : ℕ) (r : Fin k) :
    driveValue (chainDrive k 3) (worldAt N) (chainConfig k N) r = inputAt (heldIndex (N / 2 ^ r.val)) := by
  unfold driveValue chainDrive
  by_cases h : r.val = 0
  · simp only [h, dite_true, worldAt, inputAt, heldIndex, pow_zero, Nat.div_one]
    exact decide_eq_decide.mpr (by omega)
  · simp only [h, dite_false, chainConfig, output_three_marked, inputAt, heldIndex]
    have e : N / 2 ^ r.val = N / 2 ^ (r.val - 1) / 2 := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      congr 2
      omega
    rw [e]
    exact decide_eq_decide.mpr (by omega)

/-- **2.** The chain after `N` knocks of the world is at rest. -/
theorem the_chain_rests (k N : ℕ) :
    stepJoined (chainDrive k 3) (worldAt N) (chainConfig k N) = chainConfig k N := by
  funext r
  rw [a_joined_ring_steps_as_E4_at_its_drive, chain_drive_reads]
  exact held_states_rest _

/-- **3.** The chain's configuration depends on `N` only modulo `2^(k+1)`. -/
theorem chainConfig_periodic (k x : ℕ) : chainConfig k x = chainConfig k (x % 2 ^ (k + 1)) := by
  funext r
  simp only [chainConfig]
  congr 1
  apply Fin.ext
  simp only [heldIndex]
  have hr : r.val < k := r.isLt
  have hsplit : 2 ^ (k + 1) = 2 ^ r.val * 2 ^ (k + 1 - r.val) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have h4 : 4 ∣ 2 ^ (k + 1 - r.val) := by
    have := Nat.pow_dvd_pow 2 (show 2 ≤ k + 1 - r.val by omega)
    simpa using this
  rw [hsplit, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ h4]

/-- From one cycle of `N` to every `N`. -/
theorem chain_settles_of_one_cycle (k T : ℕ)
    (h : ∀ n : Fin (2 ^ (k + 1)), runJoined (chainDrive k 3) (worldAt (n.val + 1)) (chainConfig k n.val) T =
      chainConfig k (n.val + 1)) (N : ℕ) :
    runJoined (chainDrive k 3) (worldAt (N + 1)) (chainConfig k N) T = chainConfig k (N + 1) := by
  have hM : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
  have h2 : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (Nat.succ_ne_zero k)
  have hm := Nat.mod_mod_of_dvd N h2
  have hw : worldAt (N + 1) = worldAt (N % 2 ^ (k + 1) + 1) := by
    unfold worldAt
    exact decide_eq_decide.mpr (by omega)
  have e : (N + 1) % 2 ^ (k + 1) = (N % 2 ^ (k + 1) + 1) % 2 ^ (k + 1) := (Nat.mod_add_mod N _ 1).symm
  rw [chainConfig_periodic k N, hw, chainConfig_periodic k (N + 1), e,
    ← chainConfig_periodic k (N % 2 ^ (k + 1) + 1)]
  exact h ⟨N % 2 ^ (k + 1), Nat.mod_lt _ hM⟩

/-- **4a.** A chain of two rings: every knock of the world settles by step 7. -/
theorem the_chain_of_two_settles (N : ℕ) :
    runJoined (chainDrive 2 3) (worldAt (N + 1)) (chainConfig 2 N) 7 = chainConfig 2 (N + 1) :=
  chain_settles_of_one_cycle 2 7 (by decide +kernel) N

/-- **4b.** A chain of three rings: every knock of the world settles by step 9. -/
theorem the_chain_of_three_settles (N : ℕ) :
    runJoined (chainDrive 3 3) (worldAt (N + 1)) (chainConfig 3 N) 9 = chainConfig 3 (N + 1) :=
  chain_settles_of_one_cycle 3 9 (by decide +kernel) N

/-- **4c**, the first quarter of the cycle. -/
theorem the_chain_of_four_settles_first_quarter : ∀ n : Fin 8,
    runJoined (chainDrive 4 3) (worldAt (n.val + 1)) (chainConfig 4 n.val) 11 = chainConfig 4 (n.val + 1) := by
  decide +kernel

/-- **4c**, the second quarter of the cycle. -/
theorem the_chain_of_four_settles_second_quarter : ∀ n : Fin 8,
    runJoined (chainDrive 4 3) (worldAt (n.val + 8 + 1)) (chainConfig 4 (n.val + 8)) 11 =
      chainConfig 4 (n.val + 8 + 1) := by
  decide +kernel

/-- **4c**, the third quarter of the cycle. -/
theorem the_chain_of_four_settles_third_quarter : ∀ n : Fin 8,
    runJoined (chainDrive 4 3) (worldAt (n.val + 16 + 1)) (chainConfig 4 (n.val + 16)) 11 =
      chainConfig 4 (n.val + 16 + 1) := by
  decide +kernel

/-- **4c**, the last quarter of the cycle. -/
theorem the_chain_of_four_settles_last_quarter : ∀ n : Fin 8,
    runJoined (chainDrive 4 3) (worldAt (n.val + 24 + 1)) (chainConfig 4 (n.val + 24)) 11 =
      chainConfig 4 (n.val + 24 + 1) := by
  decide +kernel

/-- **4c.** A chain of four rings: every knock of the world settles by step 11. -/
theorem the_chain_of_four_settles (N : ℕ) :
    runJoined (chainDrive 4 3) (worldAt (N + 1)) (chainConfig 4 N) 11 = chainConfig 4 (N + 1) := by
  refine chain_settles_of_one_cycle 4 11 ?_ N
  intro n
  have hn : n.val < 32 := n.isLt
  by_cases h1 : n.val < 8
  · exact the_chain_of_four_settles_first_quarter ⟨n.val, h1⟩
  by_cases h2 : n.val < 16
  · have e : n.val = (n.val - 8) + 8 := by omega
    rw [e]
    exact the_chain_of_four_settles_second_quarter ⟨n.val - 8, by omega⟩
  by_cases h3 : n.val < 24
  · have e : n.val = (n.val - 16) + 16 := by omega
    rw [e]
    exact the_chain_of_four_settles_third_quarter ⟨n.val - 16, by omega⟩
  · have e : n.val = (n.val - 24) + 24 := by omega
    rw [e]
    exact the_chain_of_four_settles_last_quarter ⟨n.val - 24, by omega⟩

/-- **5.** In the chain, ring `r`'s input turns at the `(N+1)`-th knock exactly when `2^r` divides `N + 1`. -/
theorem ring_r_is_knocked_once_every_two_to_the_r (k N : ℕ) (r : Fin k) :
    driveValue (chainDrive k 3) (worldAt (N + 1)) (chainConfig k (N + 1)) r ≠
        driveValue (chainDrive k 3) (worldAt N) (chainConfig k N) r ↔ 2 ^ r.val ∣ N + 1 := by
  rw [chain_drive_reads, chain_drive_reads]
  simp only [inputAt, heldIndex]
  by_cases h : 2 ^ r.val ∣ N + 1
  · rw [Nat.succ_div_of_dvd h]
    simp only [h, iff_true]
    intro heq
    have hi := decide_eq_decide.mp heq
    have h1 := hi.mp
    have h2 := hi.mpr
    omega
  · rw [Nat.succ_div_of_not_dvd h]
    simp [h]

/-- The tree's configuration depends on `N` only modulo 8. -/
theorem treeConfig_periodic (x : ℕ) : treeConfig x = treeConfig (x % 8) := by
  have hA : heldIndex x = heldIndex (x % 8) := Fin.ext (by simp only [heldIndex]; omega)
  have hB : heldIndex (x / 2) = heldIndex (x % 8 / 2) := Fin.ext (by simp only [heldIndex]; omega)
  have hC : heldIndex (1 + (x + 1) / 2) = heldIndex (1 + (x % 8 + 1) / 2) :=
    Fin.ext (by simp only [heldIndex]; omega)
  unfold treeConfig
  rw [hA, hB, hC]

theorem worldAt_mod_eight (x : ℕ) : worldAt x = worldAt (x % 8) := by
  unfold worldAt
  exact decide_eq_decide.mpr (by omega)

/-- **6a.** The tree is at rest after every `N`. -/
theorem the_tree_rests (N : ℕ) : stepJoined treeDrive (worldAt N) (treeConfig N) = treeConfig N := by
  have h : ∀ n : Fin 8, stepJoined treeDrive (worldAt n.val) (treeConfig n.val) = treeConfig n.val := by
    decide +kernel
  rw [treeConfig_periodic N, worldAt_mod_eight N]
  exact h ⟨N % 8, Nat.mod_lt _ (by decide)⟩

/-- **6b.** In the tree, every knock of the world settles by step 8. -/
theorem the_tree_settles (N : ℕ) :
    runJoined treeDrive (worldAt (N + 1)) (treeConfig N) 8 = treeConfig (N + 1) := by
  have h : ∀ n : Fin 8, runJoined treeDrive (worldAt (n.val + 1)) (treeConfig n.val) 8 =
      treeConfig (n.val + 1) := by
    decide +kernel
  have hw : worldAt (N + 1) = worldAt (N % 8 + 1) := by
    unfold worldAt
    exact decide_eq_decide.mpr (by omega)
  have e : (N + 1) % 8 = (N % 8 + 1) % 8 := by omega
  rw [treeConfig_periodic N, hw, treeConfig_periodic (N + 1), e, ← treeConfig_periodic (N % 8 + 1)]
  exact h ⟨N % 8, Nat.mod_lt _ (by decide)⟩

/-- **7.** In the tree the two children take turns. -/
theorem in_the_tree_the_children_take_turns (N : ℕ) :
    (driveValue treeDrive (worldAt (N + 1)) (treeConfig (N + 1)) 1 ≠
        driveValue treeDrive (worldAt N) (treeConfig N) 1 ↔ (N + 1) % 2 = 0) ∧
      (driveValue treeDrive (worldAt (N + 1)) (treeConfig (N + 1)) 2 ≠
        driveValue treeDrive (worldAt N) (treeConfig N) 2 ↔ (N + 1) % 2 = 1) := by
  have h : ∀ n : Fin 8,
      (driveValue treeDrive (worldAt (n.val + 1)) (treeConfig (n.val + 1)) 1 ≠
          driveValue treeDrive (worldAt n.val) (treeConfig n.val) 1 ↔ (n.val + 1) % 2 = 0) ∧
        (driveValue treeDrive (worldAt (n.val + 1)) (treeConfig (n.val + 1)) 2 ≠
          driveValue treeDrive (worldAt n.val) (treeConfig n.val) 2 ↔ (n.val + 1) % 2 = 1) := by
    decide +kernel
  have hw : worldAt (N + 1) = worldAt (N % 8 + 1) := by
    unfold worldAt
    exact decide_eq_decide.mpr (by omega)
  have e : (N + 1) % 8 = (N % 8 + 1) % 8 := by omega
  have e2 : (N + 1) % 2 = (N % 8 + 1) % 2 := by omega
  rw [treeConfig_periodic N, worldAt_mod_eight N, hw, treeConfig_periodic (N + 1), e,
    ← treeConfig_periodic (N % 8 + 1), e2]
  exact h ⟨N % 8, Nat.mod_lt _ (by decide)⟩

end APFSib.TwoMemories
