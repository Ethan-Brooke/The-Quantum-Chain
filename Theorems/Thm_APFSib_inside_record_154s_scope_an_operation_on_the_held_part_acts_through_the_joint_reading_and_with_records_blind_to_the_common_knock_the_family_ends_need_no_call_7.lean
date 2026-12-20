/-
APF Foundation Ledger — private research, Sib
name: APFSib_inside_record_154s_scope_an_operation_on_the_held_part_acts_through_the_joint_reading_and_with_records_blind_to_the_common_knock_the_family_ends_need_no_call_7
title: Inside record 154's scope an operation on the held part acts through the joint reading; with records blind to the common knock, the family ends need no call 7
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (07:13, "Yes"). Record 154 typed as `RetainsOnlyJoint` (row 610); the compact 097
 certificate (row 611: `retainsFinish97`, `boundary97`, `sourceReading97`); row 2279 (the family ends where every
 step acts through the number); the any-rings ends (`a_knocked_tallys_number_is_i_times`); Sib's Gaussian number from
 oriented multiplicity (`two_tallies_have_one_number_exactly_when_they_have_one_oriented_multiplicity`).
status: theorems on supplied definitions and on rows 610, 611 and the any-rings ends.
statement:
 1. Inside record 154's split with its other half (the held part keeps the joint reading), an operation that keeps
    the domain and acts on the held part acts through the joint reading; so does every run of such operations.
 2. Controls, each on three states: drop record 154 (only the joint), or its other half, or the operation's acting
    on the held part, and the conclusion fails.
 3. Control, class against number: inside both halves, an operation can act through the joint reading and not
    through a finer exact number.
 4. On canonical 097 the held finish keeps the joint reading, so both halves hold there; every operation on 097's
    histories that keeps the canonical domain and acts on the finish acts through the joint reading.
 5. A knocked run of a tally: its number is i to the k times the number.
 6. A record that reads only oriented multiplicity and is blind to the common knock reads two tallies alike whenever
    one tally's number is a power of i times the other's.
 7. So inside both halves, where the joint reading is the number up to a power of i, every step keeps the domain and
    acts on the held part, and every record reads only oriented multiplicity and is blind to the common knock: two
    states of one oriented multiplicity read alike after every run. These are the family ends' premise (D-OM) on
    the domain, with no call 7 and no premise that a step acts through the exact number.
note: What is supplied in 7, and where it may be on file, for the Auditor: record 154's other half (on 097 a theorem,
 statement 4); that every step acts on the held part and keeps the domain (a locality premise; 097's continuation
 words run from the finish but leave the domain, and a step on the finish alone keeps the domain only if it leaves
 each finish where it is, wherever the start fixes the setting, which is not typed here); that the joint reading is the number up to a power of i (on 097
 it is the sum up to a unit, R155; that the units are the powers of i, and the tally's number is the members' sum, are
 not typed here); and that records are blind to the common knock (the K2 readout ruling of 9 December, a common
 phase record-null, and record 153's phase-blind shadow, if they are read of the family's records). No count change.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_RecordOneFiftyFoursOtherHalfAnOperationOnTheHeldPartActingThroughAReadingAndToyControls
import Theorems.Thm_APFSeeker_the_compact_097_certificate_held_two_member_families_on_the_canonical_domain_their_retained_finish_and_the_two_family_ends
import Theorems.Thm_APFOccupant_the_ends_at_a_place_and_at_the_field_hold_for_contexts_of_any_number_of_held_rings_so_no_end_needs_two
import Theorems.Thm_APFSib_the_gaussian_number_of_a_tally_is_its_oriented_multiplicity_with_the_knock_acting_knocking_twice_is_minus_one_and_every_such_reading_is_forced_through_it

set_option autoImplicit false

namespace APFSib.ScopeSteps

open APFOccupant.Retains507 APFOccupant.AnyRings APFOriented

variable {R Hold JD Fam : Type}

/-- 1. Inside both halves, an operation on the held part that keeps the domain acts through the joint reading. -/
theorem inside_both_halves_an_operation_on_the_held_part_acts_through_the_joint_reading
    (S : Set R) (φ : R → Fam) (Jt : Fam → JD) (π : R → Hold)
    (hOnly : RetainsOnlyJoint S φ Jt π) (hThe : RetainsTheJoint S φ Jt π) (F : R → R)
    (hK : KeepsTheDomain S F) (hA : ActsOnTheHeldPart S π F) :
    ActsThrough S (fun r => Jt (φ r)) F :=
  fun r hr r' hr' h => hThe (F r) (hK r hr) (F r') (hK r' hr') (hA r hr r' hr' (hOnly r hr r' hr' h))

/-- 1. So does every run of such operations, and the run stays in the domain. -/
theorem inside_both_halves_one_joint_reading_stays_one_along_every_run
    (S : Set R) (φ : R → Fam) (Jt : Fam → JD) (π : R → Hold)
    (hOnly : RetainsOnlyJoint S φ Jt π) (hThe : RetainsTheJoint S φ Jt π) (ops : List (R → R))
    (hops : ∀ F ∈ ops, KeepsTheDomain S F ∧ ActsOnTheHeldPart S π F) (r r' : R) (hr : r ∈ S) (hr' : r' ∈ S)
    (h : Jt (φ r) = Jt (φ r')) :
    runOps ops r ∈ S ∧ runOps ops r' ∈ S ∧ Jt (φ (runOps ops r)) = Jt (φ (runOps ops r')) := by
  induction ops with
  | nil => exact ⟨hr, hr', h⟩
  | cons F ops ih =>
    obtain ⟨hK, hA⟩ := hops F (List.mem_cons_self ..)
    obtain ⟨h1, h2, h3⟩ := ih (fun G hG => hops G (List.mem_cons_of_mem _ hG))
    exact ⟨hK _ h1, hK _ h2,
      inside_both_halves_an_operation_on_the_held_part_acts_through_the_joint_reading S φ Jt π hOnly hThe F hK hA
        _ h1 _ h2 h3⟩

/-- 2. Control: without record 154 (only the joint), the conclusion fails. -/
theorem without_record_154_an_operation_on_the_held_part_can_split_one_joint_reading :
    RetainsTheJoint Set.univ id toyN id ∧ KeepsTheDomain Set.univ toyF ∧
    ActsOnTheHeldPart Set.univ id toyF ∧ ¬ RetainsOnlyJoint Set.univ id toyN id ∧
    ¬ ActsThrough Set.univ (fun r => toyN (id r)) toyF := by
  refine ⟨fun r _ r' _ h => by rw [h], fun _ _ => trivial,
    fun r _ r' _ h => by have e : r = r' := h; rw [e], fun h => ?_, fun h => ?_⟩
  · exact absurd (h 0 trivial 1 trivial rfl) (by decide)
  · exact absurd (h 0 trivial 1 trivial rfl) (by decide)

/-- 2. Control: without record 154's other half, the conclusion fails. -/
theorem without_the_other_half_an_operation_on_the_held_part_can_split_one_joint_reading :
    RetainsOnlyJoint Set.univ id toyN (fun _ => ()) ∧ KeepsTheDomain Set.univ toyF ∧
    ActsOnTheHeldPart Set.univ (fun _ => ()) toyF ∧ ¬ RetainsTheJoint Set.univ id toyN (fun _ => ()) ∧
    ¬ ActsThrough Set.univ (fun r => toyN (id r)) toyF := by
  refine ⟨fun _ _ _ _ _ => rfl, fun _ _ => trivial, fun _ _ _ _ _ => rfl, fun h => ?_, fun h => ?_⟩
  · exact absurd (h 0 trivial 2 trivial rfl) (by decide)
  · exact absurd (h 0 trivial 1 trivial rfl) (by decide)

/-- 2. Control: inside both halves, an operation that does not act on the held part can split one joint reading. -/
theorem inside_both_halves_an_operation_not_on_the_held_part_can_split_one_joint_reading :
    RetainsOnlyJoint Set.univ id toyN toyN ∧ RetainsTheJoint Set.univ id toyN toyN ∧
    KeepsTheDomain Set.univ toyF ∧ ¬ ActsOnTheHeldPart Set.univ toyN toyF ∧
    ¬ ActsThrough Set.univ (fun r => toyN (id r)) toyF := by
  refine ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ => trivial, fun h => ?_, fun h => ?_⟩
  · exact absurd (h 0 trivial 1 trivial rfl) (by decide)
  · exact absurd (h 0 trivial 1 trivial rfl) (by decide)

/-- 3. Control, class against number: inside both halves an operation can act through the joint reading and not
through a finer exact number. -/
theorem inside_both_halves_acting_through_the_joint_reading_need_not_act_through_the_exact_number :
    RetainsOnlyJoint Set.univ id (fun _ : Fin 3 => ()) (fun _ => ()) ∧
    RetainsTheJoint Set.univ id (fun _ : Fin 3 => ()) (fun _ => ()) ∧
    KeepsTheDomain Set.univ toyG ∧ ActsOnTheHeldPart Set.univ (fun _ => ()) toyG ∧
    ActsThrough Set.univ (fun _ : Fin 3 => ()) toyG ∧ ¬ ActsThrough Set.univ toyNumber toyG := by
  refine ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => trivial, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun h => ?_⟩
  exact absurd (h 0 trivial 2 trivial rfl) (by decide)

/-- 4. On canonical 097 the held finish keeps the joint reading: record 154's other half holds there. -/
theorem on_canonical_097_the_held_finish_keeps_the_joint_reading :
    RetainsTheJoint Seeker.HeldEnd097.domain97 Seeker.HeldEnd097.sourceFamily97 Seeker.HeldEnd097.reading97
      Prod.snd := by
  rintro p ⟨a, x, y, rfl⟩ q ⟨b, z, w, rfl⟩ e
  rw [Seeker.HeldEnd097.sourceReading97, Seeker.HeldEnd097.sourceReading97]
  exact (Seeker.Original097.boundary97 x y z w).2.mp e

/-- 4. So on canonical 097 every operation on histories that keeps the domain and acts on the finish acts through
the joint reading. -/
theorem on_canonical_097_an_operation_on_the_finish_acts_through_the_joint_reading
    (F : Seeker.HeldEnd097.History → Seeker.HeldEnd097.History)
    (hK : KeepsTheDomain Seeker.HeldEnd097.domain97 F) (hA : ActsOnTheHeldPart Seeker.HeldEnd097.domain97 Prod.snd F) :
    ActsThrough Seeker.HeldEnd097.domain97
      (fun p => Seeker.HeldEnd097.reading97 (Seeker.HeldEnd097.sourceFamily97 p)) F :=
  inside_both_halves_an_operation_on_the_held_part_acts_through_the_joint_reading _ _ _ _
    Seeker.HeldEnd097.retainsFinish97 on_canonical_097_the_held_finish_keeps_the_joint_reading F hK hA

variable {n : ℕ}

/-- 5. A tally knocked k times: its number is i to the k times its number. -/
theorem a_tally_knocked_k_times_has_i_to_the_k_times_its_number (t : WayN n → ℤ) (k : ℕ) :
    numN (knockedN^[k] t) = fun j => (⟨0, 1⟩ : GaussianInt) ^ k * numN t j := by
  induction k with
  | zero => funext j; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', a_knocked_tallys_number_is_i_times, ih]
    funext j
    rw [pow_succ]
    ring

/-- 6. A record reading only oriented multiplicity and blind to the common knock reads two tallies alike when one's
number is a power of i times the other's. -/
theorem a_record_blind_to_the_common_knock_reads_a_tally_only_up_to_a_power_of_i {β : Type}
    (ρ : (WayN n → ℤ) → β) (hOM : ReadsOnlyOrientedMultiplicity oppN ρ) (hblind : ∀ t, ρ (knockedN t) = ρ t)
    (t t' : WayN n → ℤ) (k : ℕ) (h : numN t' = fun j => (⟨0, 1⟩ : GaussianInt) ^ k * numN t j) :
    ρ t' = ρ t := by
  have hk : ∀ m : ℕ, ρ (knockedN^[m] t) = ρ t := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', hblind, ih]
  rw [← hk k]
  apply hOM
  rw [← APFSib.GaussianFromOM.two_tallies_have_one_number_exactly_when_they_have_one_oriented_multiplicity,
    a_tally_knocked_k_times_has_i_to_the_k_times_its_number, h]

/-- 7. Inside both halves, with the joint reading the number up to a power of i, steps on the held part that keep
the domain, and records reading only oriented multiplicity and blind to the common knock: two states of one oriented
multiplicity read alike after every run. -/
theorem inside_both_halves_with_records_blind_to_the_common_knock_one_oriented_multiplicity_reads_alike_after_every_run
    (S : Set R) (φ : R → Fam) (Jt : Fam → JD) (π : R → Hold) (tal : R → (WayN n → ℤ))
    (hOnly : RetainsOnlyJoint S φ Jt π) (hThe : RetainsTheJoint S φ Jt π)
    (hJt : ∀ r ∈ S, ∀ r' ∈ S, Jt (φ r) = Jt (φ r') ↔
      ∃ k : ℕ, numN (tal r') = fun j => (⟨0, 1⟩ : GaussianInt) ^ k * numN (tal r) j)
    (ops : List (R → R)) (hops : ∀ F ∈ ops, KeepsTheDomain S F ∧ ActsOnTheHeldPart S π F)
    {κ β : Type} (ρ : κ → (WayN n → ℤ) → β) (hOM : ∀ c, ReadsOnlyOrientedMultiplicity oppN (ρ c))
    (hblind : ∀ c t, ρ c (knockedN t) = ρ c t)
    (r r' : R) (hr : r ∈ S) (hr' : r' ∈ S) (h : omult oppN (tal r) = omult oppN (tal r')) (c : κ) :
    ρ c (tal (runOps ops r)) = ρ c (tal (runOps ops r')) := by
  have hn : numN (tal r) = numN (tal r') :=
    (APFSib.GaussianFromOM.two_tallies_have_one_number_exactly_when_they_have_one_oriented_multiplicity _ _).2 h
  have hj : Jt (φ r) = Jt (φ r') := (hJt r hr r' hr').2 ⟨0, by funext j; simp [hn]⟩
  obtain ⟨h1, h2, h3⟩ := inside_both_halves_one_joint_reading_stays_one_along_every_run S φ Jt π hOnly hThe ops
    hops r r' hr hr' hj
  obtain ⟨k, hk⟩ := (hJt _ h1 _ h2).1 h3
  exact (a_record_blind_to_the_common_knock_reads_a_tally_only_up_to_a_power_of_i (ρ c) (hOM c) (hblind c) _ _ k
    hk).symm

end APFSib.ScopeSteps
