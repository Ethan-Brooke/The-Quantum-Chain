/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_G_prime_the_tied_grids_field_holds_a_family_of_fields_only_by_its_sum_every_fragment_acts_on_each_member_alike_and_a_makings_guard_reads_the_sum
title: G′'s remainder: the tied grid's field holds a family of fields only by its sum, every fragment acts on each
 member alike, and a making's guard reads the sum
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 19:24: "Yes, also tee up the language I need to rule on", to this seat's
 question of 19:22 (take G′'s remainder next). Used: the tied grid of the one world (APFPaper6.TiedGrid: St, Fr,
 runs, act, made, madePair); the joint field and its ticks, makings and guards (APFPaper6.TwoWaysGrid: tickFirst,
 tickSecond, swapJ, madeF, madePairF, onlyAtJ, gainPair, openAt); a way's field and its tick
 (APFPaper6.MarkGrid.tickField; APFPaper6.MarkWorld.relay, partOn); a way's number as a member of a ring
 (APFPaper6.TurnRule3: Num4, its sum and reverse); record 154's split as the Seeker's 097 words
 (APFOccupant.Retains507: RetainsOnlyJoint, SuccessIsLocal); record 155's reading of a family by the sum of its
 members; record 156's raw-form families; this packet's eighteenth to twentieth files (G′ and the calibrations).
 Basis line: built against master 76b2c9b, BASIS 58; bears on G′, call F of this seat's tee-up of 19:25, record
 156's exits and call 7 at the grid; no counted end imports it.
status: PROVED for the definitions supplied. Nothing here is an input.
statement: in words. A family of fields is a list of joint fields over pairs of places; its sum is one joint field.
 1. (the_relay_adds, a_tick_of_a_field_adds) The rule's relay adds, so a tick of a way's field adds.
 2. (the_exchange_adds, each_ways_tick_of_the_joint_field_adds) Exchanging the two ways adds, so each way's tick of
    the joint field adds.
 3. (keeping_a_side_adds, each_makings_field_part_adds) Keeping one side adds, so each making's field part adds: a
    way's making at a place, and the making of the pair's mark.
 4. (every_fragment_of_the_tied_grid_acts_on_the_field_by_adding) So every fragment of the tied grid acts on the
    field by adding, and what it leaves of the records does not read the field.
 5. (a_map_that_adds_acts_on_a_familys_sum_as_on_each_member,
    every_fragment_acts_on_a_familys_sum_as_on_each_member_alike) So every fragment acts on the field of a family's
    sum as on each member alike.
 6. (a_family_of_fields_held_by_its_sum_has_the_split, every_fragments_running_is_local_to_the_held_state) A family
    of fields held by its sum, the records beside it, has record 154's split on every sector of one record; and every
    fragment's running reads only the held state.
 7. (two_different_families_of_one_sum_lie_in_one_sector) Two different families of one sum lie in every such sector.
 8. (a_field_open_for_a_making, a_makings_guard_reads_the_sum) A making's guard reads the sum: where a field is open
    for the first way's making at a place, so is its reverse, and their sum is not. Such fields exist.
note: What it shows. On the tied grid, a family of fields is a source the held state does not keep: the state holds
 its sum (6). The split there is not vacuous: different families of one sum share a sector (7), and by locality they
 run every fragment alike. Every fragment carries such a family member by member, by theorem (5): call F's (b),
 "acting on each member alike, and on the held part as on the members' joint reading", holds here as typed, and is
 no input at the grid. Only the makings' guards are not member by member: a making runs on the sum (8), so where
 members cancel, no record can be made. That is the difference between a superposition and a mixture of its members.
 G′'s open item "which family a reached place holds" has no answer in the held state, and by 5 and 6 needs none.
 These are record 156's raw-form families (grid amplitudes read by their sum), here on every family under one record
 and every fragment of the tied grid, not on one base room. Not by this file: whether a family of fields counts as a
 held family for record 156's exit (i) (record 156 keeps the objects separate); families read off runs (the field
 after ticks as a sum over runs); G′'s correspondence of places with oriented multiplicities in the field world;
 runs of fragments typed as words (here per fragment; composing maps that add is immediate). No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TheTieAsAWord
import Definitions.Def_APFPaper6_AWaysNumberAsAMemberOfARing
import Definitions.Def_APFSeeker_TheWordsOfTheCompact097Certificate

set_option autoImplicit false

namespace APFSib.MobiusOccupant.TheFieldKeepsTheSum

open APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFOccupant.Retains507

/-! ## A number's parts under the sum and the reverse -/

theorem sum_r (q q' : Num4) : (q + q').r = q.r + q'.r := rfl
theorem sum_x (q q' : Num4) : (q + q').x = q.x + q'.x := rfl
theorem sum_y (q q' : Num4) : (q + q').y = q.y + q'.y := rfl
theorem sum_z (q q' : Num4) : (q + q').z = q.z + q'.z := rfl
theorem nothing_parts : (0 : Num4) = ⟨0, 0, 0, 0⟩ := rfl
theorem zeroJ_is_nothing : zeroJ = 0 := rfl

/-- 1. The rule's relay adds. -/
theorem the_relay_adds (q q' : Num4) :
    APFPaper6.MarkWorld.relay (q + q') = APFPaper6.MarkWorld.relay q + APFPaper6.MarkWorld.relay q' := by
  apply Num4.ext <;> simp only [APFPaper6.MarkWorld.relay, sum_r, sum_x, sum_y, sum_z] <;> ring

/-- 1. A tick of a way's field adds. -/
theorem a_tick_of_a_field_adds (k : Fin 3) (ψ φ : V3 → Num4) :
    APFPaper6.MarkGrid.tickField k (ψ + φ) = APFPaper6.MarkGrid.tickField k ψ + APFPaper6.MarkGrid.tickField k φ := by
  funext p
  simp only [APFPaper6.MarkGrid.tickField, Pi.add_apply, the_relay_adds]
  apply Num4.ext <;> simp only [sum_r, sum_x, sum_y, sum_z]

/-- 2. Exchanging the two ways adds. -/
theorem the_exchange_adds (J K : APFPaper6.TwoWays.Joint2) : swapJ (J + K) = swapJ J + swapJ K := by
  refine Prod.ext ?_ ?_ <;> apply Num4.ext <;>
    simp only [swapJ, Prod.fst_add, Prod.snd_add, sum_r, sum_x, sum_y, sum_z]

/-- 2. Each way's record of the rule, on the joint field, adds. -/
theorem each_ways_tick_of_the_joint_field_adds (k : Fin 3) (Ψ Φ : JField) :
    tickFirst k (Ψ + Φ) = tickFirst k Ψ + tickFirst k Φ ∧ tickSecond k (Ψ + Φ) = tickSecond k Ψ + tickSecond k Φ := by
  constructor
  · funext p q
    have h1 : (fun p' => (swapJ (Ψ p' q + Φ p' q)).1) = (fun p' => (swapJ (Ψ p' q)).1) + (fun p' => (swapJ (Φ p' q)).1) := by
      funext p'; simp only [Pi.add_apply, the_exchange_adds, Prod.fst_add]
    have h2 : (fun p' => (swapJ (Ψ p' q + Φ p' q)).2) = (fun p' => (swapJ (Ψ p' q)).2) + (fun p' => (swapJ (Φ p' q)).2) := by
      funext p'; simp only [Pi.add_apply, the_exchange_adds, Prod.snd_add]
    simp only [tickFirst, Pi.add_apply]
    rw [h1, h2, a_tick_of_a_field_adds, a_tick_of_a_field_adds, Pi.add_apply, Pi.add_apply, ← Prod.mk_add_mk,
      the_exchange_adds]
  · funext p q
    have h1 : (fun q' => (Ψ p q' + Φ p q').1) = (fun q' => (Ψ p q').1) + (fun q' => (Φ p q').1) := by
      funext q'; simp only [Pi.add_apply, Prod.fst_add]
    have h2 : (fun q' => (Ψ p q' + Φ p q').2) = (fun q' => (Ψ p q').2) + (fun q' => (Φ p q').2) := by
      funext q'; simp only [Pi.add_apply, Prod.snd_add]
    simp only [tickSecond, Pi.add_apply]
    rw [h1, h2, a_tick_of_a_field_adds, a_tick_of_a_field_adds, Pi.add_apply, Pi.add_apply, Prod.mk_add_mk]

/-- 3. Keeping one side of a number adds. -/
theorem keeping_a_side_adds (s : Bool) (q q' : Num4) :
    APFPaper6.MarkWorld.partOn s (q + q') = APFPaper6.MarkWorld.partOn s q + APFPaper6.MarkWorld.partOn s q' := by
  cases s <;> apply Num4.ext <;> simp [APFPaper6.MarkWorld.partOn, sum_r, sum_x, sum_y, sum_z]

/-- 3. Each making's field part adds: a way's making at a place, and the making of the pair's mark. -/
theorem each_makings_field_part_adds (w : Bool) (p : V3) (s : Bool) (u : Bool) (Ψ Φ : JField) :
    madeF w p s (Ψ + Φ) = madeF w p s Ψ + madeF w p s Φ ∧ madePairF p u (Ψ + Φ) = madePairF p u Ψ + madePairF p u Φ := by
  constructor
  · funext a b
    cases w
    · simp only [madeF, madeSecondF, Pi.add_apply]
      split_ifs
      · cases s <;> refine Prod.ext ?_ ?_ <;> apply Num4.ext <;>
          simp [APFPaper6.TwoWays.gainSecond, keeping_a_side_adds, Prod.fst_add, Prod.snd_add, sum_r, sum_x, sum_y, sum_z]
      · rw [zeroJ_is_nothing, add_zero]
    · simp only [madeF, madeFirstF, Pi.add_apply]
      split_ifs
      · cases s <;> refine Prod.ext ?_ ?_ <;> apply Num4.ext <;>
          simp [APFPaper6.TwoWays.gainFirst, Prod.fst_add, Prod.snd_add, sum_r, sum_x, sum_y, sum_z]
      · rw [zeroJ_is_nothing, add_zero]
  · funext a b
    simp only [madePairF, onlyAtJ, Pi.add_apply]
    split_ifs
    · cases u <;> refine Prod.ext ?_ ?_ <;> apply Num4.ext <;>
        simp [gainPair, Prod.fst_add, Prod.snd_add, sum_r, sum_x, sum_y, sum_z]
    · rw [zeroJ_is_nothing, add_zero]

/-- 4. Every fragment of the tied grid acts on the field part by adding, and what it leaves of the records does not
read the field. -/
theorem every_fragment_of_the_tied_grid_acts_on_the_field_by_adding {g h : APFPaper6.TiedGrid.Ctx}
    (f : APFPaper6.TiedGrid.Fr g h) (rec : APFPaper6.TiedGrid.Rc → Bool) (Ψ Φ : JField) :
    (APFPaper6.TiedGrid.act f (rec, Ψ + Φ)).2 = (APFPaper6.TiedGrid.act f (rec, Ψ)).2 + (APFPaper6.TiedGrid.act f (rec, Φ)).2 ∧
      (APFPaper6.TiedGrid.act f (rec, Ψ)).1 = (APFPaper6.TiedGrid.act f (rec, Φ)).1 := by
  cases f with
  | rd w p s => exact ⟨rfl, rfl⟩
  | rdPair p u => exact ⟨rfl, rfl⟩
  | mk w p s => exact ⟨(each_makings_field_part_adds w p s true Ψ Φ).1, rfl⟩
  | mkPair p u => exact ⟨(each_makings_field_part_adds true p true u Ψ Φ).2, rfl⟩
  | tick1 => exact ⟨(each_ways_tick_of_the_joint_field_adds (g.1 + 1) Ψ Φ).1, rfl⟩
  | tick2 => exact ⟨(each_ways_tick_of_the_joint_field_adds (g.2 + 1) Ψ Φ).2, rfl⟩

/-- 5. A map that adds acts on a family's sum as on each member alike. -/
theorem a_map_that_adds_acts_on_a_familys_sum_as_on_each_member {A B : Type*} [AddGroup A] [AddGroup B]
    (g : A → B) (hadd : ∀ a b, g (a + b) = g a + g b) (L : List A) : g L.sum = (L.map g).sum := by
  simpa using map_list_sum (AddMonoidHom.mk' g hadd) L

/-- 5. So every fragment of the tied grid acts on the field of a family's sum as on each member alike. -/
theorem every_fragment_acts_on_a_familys_sum_as_on_each_member_alike {g h : APFPaper6.TiedGrid.Ctx}
    (f : APFPaper6.TiedGrid.Fr g h) (rec : APFPaper6.TiedGrid.Rc → Bool) (L : List JField) :
    (APFPaper6.TiedGrid.act f (rec, L.sum)).2 = (L.map fun Ψ => (APFPaper6.TiedGrid.act f (rec, Ψ)).2).sum :=
  a_map_that_adds_acts_on_a_familys_sum_as_on_each_member (fun Ψ => (APFPaper6.TiedGrid.act f (rec, Ψ)).2)
    (fun Ψ Φ => (every_fragment_of_the_tied_grid_acts_on_the_field_by_adding f rec Ψ Φ).1) L

/-- 6. Record 154's split, for a family of fields held by its sum, on a sector of one record. -/
theorem a_family_of_fields_held_by_its_sum_has_the_split (rec0 : APFPaper6.TiedGrid.Rc → Bool) :
    RetainsOnlyJoint {r : (APFPaper6.TiedGrid.Rc → Bool) × List JField | r.1 = rec0} (fun r => r.2) List.sum
      (fun r => ((r.1, r.2.sum) : APFPaper6.TiedGrid.St)) := by
  rintro ⟨a, L⟩ ha ⟨b, M⟩ hb e
  change a = rec0 at ha
  change b = rec0 at hb
  change L.sum = M.sum at e
  change ((a, L.sum) : APFPaper6.TiedGrid.St) = (b, M.sum)
  rw [ha, hb, e]

/-- 6. Every fragment's running reads only the held state. -/
theorem every_fragments_running_is_local_to_the_held_state (S : Set ((APFPaper6.TiedGrid.Rc → Bool) × List JField)) :
    SuccessIsLocal S (fun r => ((r.1, r.2.sum) : APFPaper6.TiedGrid.St))
      (fun (w : Σ g : APFPaper6.TiedGrid.Ctx, Σ h : APFPaper6.TiedGrid.Ctx, APFPaper6.TiedGrid.Fr g h) r =>
        APFPaper6.TiedGrid.runs w.2.2 ((r.1, r.2.sum) : APFPaper6.TiedGrid.St)) := by
  intro w r _ r' _ e
  change ((r.1, r.2.sum) : APFPaper6.TiedGrid.St) = (r'.1, r'.2.sum) at e
  change APFPaper6.TiedGrid.runs w.2.2 (r.1, r.2.sum) ↔ APFPaper6.TiedGrid.runs w.2.2 (r'.1, r'.2.sum)
  rw [e]

/-- 7. Two different families of one sum lie in every sector of one record. -/
theorem two_different_families_of_one_sum_lie_in_one_sector (rec0 : APFPaper6.TiedGrid.Rc → Bool) (Ψ Φ : JField) :
    (rec0, [Ψ]) ∈ {r : (APFPaper6.TiedGrid.Rc → Bool) × List JField | r.1 = rec0} ∧
      (rec0, [Ψ, Φ, -Φ]) ∈ {r : (APFPaper6.TiedGrid.Rc → Bool) × List JField | r.1 = rec0} ∧
      [Ψ] ≠ [Ψ, Φ, -Φ] ∧ [Ψ].sum = [Ψ, Φ, -Φ].sum := by
  refine ⟨rfl, rfl, by simp, ?_⟩
  simp

/-- 8. A field open for the first way's making at a place: one at every pair of places, the first way's part one. -/
theorem a_field_open_for_a_making (p : V3) : openAt true p true (fun _ _ => ((1 : Num4), (0 : Num4))) := by
  refine ⟨p, ?_⟩
  show (1 : Num4) ≠ ⟨0, 0, 0, 0⟩
  intro h
  have h1 : (1 : Num4).r = 0 := congrArg Num4.r h
  exact absurd h1 (by decide)

/-- 8. A making's guard reads the sum: where a field is open for the first way's making, so is its reverse, and
their sum is not. -/
theorem a_makings_guard_reads_the_sum (p : V3) (s : Bool) (Ψ : JField) (hΨ : openAt true p s Ψ) :
    openAt true p s (-Ψ) ∧ ¬ openAt true p s (Ψ + -Ψ) := by
  constructor
  · obtain ⟨q, hq⟩ := hΨ
    refine ⟨q, ?_⟩
    cases s
    · intro h
      apply hq
      have h' : -((Ψ p q).2) = 0 := h
      exact neg_eq_zero.mp h'
    · intro h
      apply hq
      have h' : -((Ψ p q).1) = 0 := h
      exact neg_eq_zero.mp h'
  · rw [add_neg_cancel]
    rintro ⟨q, hq⟩
    cases s <;> exact hq rfl

end APFSib.MobiusOccupant.TheFieldKeepsTheSum
