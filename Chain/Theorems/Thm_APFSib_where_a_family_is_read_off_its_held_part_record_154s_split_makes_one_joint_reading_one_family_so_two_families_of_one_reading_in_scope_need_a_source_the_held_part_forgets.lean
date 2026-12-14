/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_where_a_family_is_read_off_its_held_part_record_154s_split_makes_one_joint_reading_one_family_so_two_families_of_one_reading_in_scope_need_a_source_the_held_part_forgets
title: Where a family is read off its held part, record 154's split makes one joint reading one family; so two
 families of one reading in scope need a source the held part forgets
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 19:07: "Proceed", to this seat's next step (back to M6, DRAFT v3's bridges).
 Used: record 154's split as the Seeker's 097 words (APFOccupant.Retains507: RetainsOnlyJoint, SuccessIsLocal),
 with the step of the Seeker's d_om_in_scope written out in one line; record 156's exit (i) ("a held family of
 two or more members is in scope, with D-OM"); the one world (APFOne: Fr.marks, runs, act); the knock of the first
 place as one wire (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two,
 the_two_parts_after_knocks_of_both_places); with the ring settled one knock is a quarter turn
 (APFMark.Inside); Seeker 090's two-member family (Seeker.Families090.paired90, Seeker.Settled.familyOf,
 Seeker.Load084.left84 and right84, Seeker.RingTest.J); this packet's twenty-fifth file (the two-member family's
 number does not see the first ring; its members are held).
 Basis line: built against master 76b2c9b, BASIS 58; bears on record 156's exit (i), call 7 at the family sites
 and F1; no counted end imports it.
status: PROVED for the definitions supplied. Nothing here is an input.
statement: in words. Read a sector S of raw states with record 154's split: a family map, a joint reading, a held
 part.
 1. (where_the_family_is_read_off_the_held_part_one_joint_reading_is_one_family, and back) Where the family is
    read off the held part, the split says exactly that, in S, one joint reading is one family.
 2. (so_D_OM_in_scope_there_compares_a_family_only_with_itself) So D-OM in scope, there, compares a family only
    with itself.
 3. (two_different_families_of_one_joint_reading_in_scope_are_not_read_off_the_held_part) Two different families
    of one joint reading, both in S, are read off something the held part does not keep.
 4. (a_move_keeping_the_joint_reading_and_changing_the_held_part_closes_no_nonempty_sector_where_the_split_holds)
    A move that keeps the joint reading and changes the held part closes no nonempty sector with the split.
 5. (the_first_places_knock_is_a_fragment_of_the_one_world) The first place's knock is a fragment of the one world;
    it runs from every state.
 6. (on_held_rings_the_first_places_knock_turns_the_first_way_and_leaves_the_second,
    the_quarter_turn_moves_every_way) On held rings it turns the first ring's way by a quarter turn, which moves
    every way, leaves the second, and keeps both held.
 7. (on_held_rings_the_first_places_knock_keeps_the_two_member_familys_number) It keeps Seeker 090's family's
    number.
 8. (no_nonempty_held_sector_closed_under_the_first_places_knock_has_the_split_for_the_two_member_family) So no
    nonempty sector of held memories closed under it has the split for that family, for any joint reading the
    number fixes and any held part that sees the first ring's way.
 9. (the_two_member_family_is_read_off_its_two_rings_ways) That family is read off its two rings' ways, so where
    the held part sees both, the split makes one joint reading one family.
 10. (one_memory_is_a_sector_in_scope_with_D_OM_and_a_held_family_of_two_members) A sector of one memory has the
    split and locality, so D-OM in scope, for every joint reading, held part and success; and its family has two
    members, both held.
note: What it shows. Record 156's exit (i), read with the split on a sector, is met by one memory with no
 superposition (10). Superposition in scope needs two different families of one joint reading in one sector, and by
 3 that needs a family read off a source the held part does not keep: the Seeker's 097 reads its family off the
 history and holds the finish, and its companions are such pairs (Auditor 042). Families read off their own held
 rings, as Seeker 090's is, carry none (1, 9), and the world's own knock of one place shuts them out of every
 sector it closes (8). This types record 154's note that D395's families fall outside row 562's scope, and its
 caution on vacuity. Not by this file: which sources the original occupant gives beyond chosen forgetting; F1 for
 families read off a source; G'. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_which_fragments_of_the_one_world_read_only_the_number_every_grid_fragment_the_coupled_step_on_the_two_member_family_and_no_fragment_that_sees_the_first_ring
import Definitions.Def_APFSeeker_TheWordsOfTheCompact097Certificate

set_option autoImplicit false

namespace APFSib.MobiusOccupant.InScope

open APFOccupant.Retains507

section General
universe u₁ u₂ u₃ u₄ u₅
variable {R : Type u₁} {Hold : Type u₂} {JD : Type u₃} {Fam : Type u₄}

/-- 1. Where the family is read off the held part, record 154's split says that one joint reading is one family. -/
theorem where_the_family_is_read_off_the_held_part_one_joint_reading_is_one_family
    (S : Set R) (φ : R → Fam) (Jt : Fam → JD) (π : R → Hold) (ψ : Hold → Fam)
    (hφ : ∀ r ∈ S, φ r = ψ (π r)) (hR : RetainsOnlyJoint S φ Jt π) :
    ∀ r ∈ S, ∀ r' ∈ S, Jt (φ r) = Jt (φ r') → φ r = φ r' := by
  intro r hr r' hr' e
  rw [hφ r hr, hφ r' hr', hR r hr r' hr' e]

/-- 1. And back: where the held part is read off the family, one joint reading being one family is the split. -/
theorem where_the_held_part_is_read_off_the_family_one_joint_reading_being_one_family_is_the_split
    (S : Set R) (φ : R → Fam) (Jt : Fam → JD) (π : R → Hold) (ρ : Fam → Hold)
    (hπ : ∀ r ∈ S, π r = ρ (φ r))
    (h : ∀ r ∈ S, ∀ r' ∈ S, Jt (φ r) = Jt (φ r') → φ r = φ r') : RetainsOnlyJoint S φ Jt π := by
  intro r hr r' hr' e
  rw [hπ r hr, hπ r' hr', h r hr r' hr' e]

/-- 2. So D-OM in scope, there, compares a family only with itself. -/
theorem so_D_OM_in_scope_there_compares_a_family_only_with_itself {Wd : Type u₅}
    (S : Set R) (φ : R → Fam) (Jt : Fam → JD) (π : R → Hold) (ψ : Hold → Fam) (runs : Wd → R → Prop)
    (hφ : ∀ r ∈ S, φ r = ψ (π r)) (hR : RetainsOnlyJoint S φ Jt π) (hL : SuccessIsLocal S π runs) :
    ∀ r ∈ S, ∀ r' ∈ S, Jt (φ r) = Jt (φ r') → φ r = φ r' ∧ ∀ w, (runs w r ↔ runs w r') :=
  fun r hr r' hr' e =>
    ⟨where_the_family_is_read_off_the_held_part_one_joint_reading_is_one_family S φ Jt π ψ hφ hR r hr r' hr' e,
      fun w => hL w r hr r' hr' (hR r hr r' hr' e)⟩

/-- 3. Two different families of one joint reading, both in a sector where the split holds, are not read off the
held part. -/
theorem two_different_families_of_one_joint_reading_in_scope_are_not_read_off_the_held_part
    (S : Set R) (φ : R → Fam) (Jt : Fam → JD) (π : R → Hold) (hR : RetainsOnlyJoint S φ Jt π)
    (r r' : R) (hr : r ∈ S) (hr' : r' ∈ S) (e : Jt (φ r) = Jt (φ r')) (hne : φ r ≠ φ r') :
    ¬ ∃ ψ : Hold → Fam, ∀ r ∈ S, φ r = ψ (π r) := by
  rintro ⟨ψ, hφ⟩
  exact hne (where_the_family_is_read_off_the_held_part_one_joint_reading_is_one_family S φ Jt π ψ hφ hR r hr r' hr' e)

/-- 4. A move that keeps the joint reading and changes the held part closes no nonempty sector where the split
holds. -/
theorem a_move_keeping_the_joint_reading_and_changing_the_held_part_closes_no_nonempty_sector_where_the_split_holds
    (S : Set R) (φ : R → Fam) (Jt : Fam → JD) (π : R → Hold) (k : R → R)
    (hk : ∀ r ∈ S, k r ∈ S) (hJ : ∀ r ∈ S, Jt (φ (k r)) = Jt (φ r)) (hπ : ∀ r ∈ S, π (k r) ≠ π r)
    (hR : RetainsOnlyJoint S φ Jt π) : S = ∅ := by
  ext r
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hr
  exact hπ r hr (hR (k r) (hk r hr) r hr (hJ r hr))

end General

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing APFSib.MobiusOccupant.Readout APFSib.MobiusOccupant.StepByStep
open APFSib.MobiusOccupant.WhichFragments
open APFMark.Inside (twoModulators knockFirst knockSecond firstOf secondOf readsCell knockFirstWire)

/-- 5. The first place's knock is a fragment of the one world. It runs from every state, and it knocks the first
place and leaves the grid. -/
theorem the_first_places_knock_is_a_fragment_of_the_one_world (a : APFOne.GCtx) (x : APFOne.St (a, twoModulators)) :
    APFOne.runs (APFOne.Fr.marks a (APFMark.Words.Fr.wire twoModulators knockFirstWire)) x ∧
      APFOne.act (APFOne.Fr.marks a (APFMark.Words.Fr.wire twoModulators knockFirstWire)) x = (x.1, knockFirst x.2) := by
  refine ⟨trivial, ?_⟩
  show (x.1, APFMark.Inside.runWire twoModulators.dims knockFirstWire x.2) = _
  rw [(APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two x.2).1]

/-- 6. On held rings, the first place's knock turns the first ring's way by a quarter turn, leaves the second, and
keeps both rings held. -/
theorem on_held_rings_the_first_places_knock_turns_the_first_way_and_leaves_the_second (m : Seeker.Contact.Memory)
    (h1 : held (readsCell (firstOf m))) (h2 : held (readsCell (secondOf m))) :
    Seeker.Load084.left84 (knockFirst m) = Seeker.RingTest.J (Seeker.Load084.left84 m) ∧
      Seeker.Load084.right84 (knockFirst m) = Seeker.Load084.right84 m ∧
      held (readsCell (firstOf (knockFirst m))) ∧ held (readsCell (secondOf (knockFirst m))) := by
  have hp := APFMark.Wired.the_two_parts_after_knocks_of_both_places 1 0 m
  simp only [Function.iterate_one, Function.iterate_zero, id] at hp
  have k1 := APFMark.Inside.with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs _ h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Seeker.Load084.left84, Seeker.RingTest.readD, Seeker.RingTest.J, hp.1, k1.2.1, k1.2.2]
  · simp only [Seeker.Load084.right84, hp.2]
  · rw [hp.1]; exact k1.1
  · rw [hp.2]; exact h2

/-- 7. The quarter turn moves every way. -/
theorem the_quarter_turn_moves_every_way (u : Seeker.RingTest.D) : Seeker.RingTest.J u ≠ u := by
  rcases u with ⟨_ | _, _ | _⟩ <;> decide

/-- 7. On held rings, the first place's knock keeps the two-member family's number. -/
theorem on_held_rings_the_first_places_knock_keeps_the_two_member_familys_number (m : Seeker.Contact.Memory)
    (h1 : held (readsCell (firstOf m))) (h2 : held (readsCell (secondOf m))) :
    numN (tallyN (Seeker.Families090.paired90 (knockFirst m))) = numN (tallyN (Seeker.Families090.paired90 m)) := by
  simp only [Seeker.Families090.paired90]
  rw [(on_held_rings_the_first_places_knock_turns_the_first_way_and_leaves_the_second m h1 h2).2.1]
  exact the_two_member_familys_number_does_not_see_the_first_ring _ _ _

/-- 8. No nonempty sector of memories with both rings held, closed under the first place's knock, has the split for
the two-member family, for any joint reading the number fixes and any held part that sees the first ring's way. -/
theorem no_nonempty_held_sector_closed_under_the_first_places_knock_has_the_split_for_the_two_member_family
    {Hold JD : Type} (S : Set Seeker.Contact.Memory) (Jt : FamilyN 2 → JD)
    (hJt : ∀ f f' : FamilyN 2, numN (tallyN f) = numN (tallyN f') → Jt f = Jt f')
    (π : Seeker.Contact.Memory → Hold) (g : Hold → Seeker.RingTest.D) (hg : ∀ m, g (π m) = Seeker.Load084.left84 m)
    (hS : ∀ m ∈ S, held (readsCell (firstOf m)) ∧ held (readsCell (secondOf m)))
    (hk : ∀ m ∈ S, knockFirst m ∈ S)
    (hR : RetainsOnlyJoint S Seeker.Families090.paired90 Jt π) : S = ∅ := by
  apply a_move_keeping_the_joint_reading_and_changing_the_held_part_closes_no_nonempty_sector_where_the_split_holds
    S Seeker.Families090.paired90 Jt π knockFirst hk _ _ hR
  · intro m hm
    exact hJt _ _ (on_held_rings_the_first_places_knock_keeps_the_two_member_familys_number m (hS m hm).1 (hS m hm).2)
  · intro m hm e
    have h := congrArg g e
    rw [hg, hg, (on_held_rings_the_first_places_knock_turns_the_first_way_and_leaves_the_second m
      (hS m hm).1 (hS m hm).2).1] at h
    exact the_quarter_turn_moves_every_way _ h

/-- 9. The two-member family is read off its two rings' ways. So where the held part sees both ways, the split
makes one joint reading one family. -/
theorem the_two_member_family_is_read_off_its_two_rings_ways {Hold JD : Type} (S : Set Seeker.Contact.Memory)
    (Jt : FamilyN 2 → JD) (π : Seeker.Contact.Memory → Hold)
    (g : Hold → Seeker.RingTest.D × Seeker.RingTest.D)
    (hg : ∀ m, g (π m) = (Seeker.Load084.left84 m, Seeker.Load084.right84 m))
    (hR : RetainsOnlyJoint S Seeker.Families090.paired90 Jt π) :
    ∀ m ∈ S, ∀ m' ∈ S, Jt (Seeker.Families090.paired90 m) = Jt (Seeker.Families090.paired90 m') →
      Seeker.Families090.paired90 m = Seeker.Families090.paired90 m' :=
  where_the_family_is_read_off_the_held_part_one_joint_reading_is_one_family S Seeker.Families090.paired90 Jt π
    (fun h => (Seeker.Settled.familyOf (g h).1 (g h).2).map toN)
    (fun m _ => by simp only [Seeker.Families090.paired90, hg]) hR

/-- 10. A sector of one memory has the split and locality, so D-OM in scope, for every joint reading, held part and
success; and its family has two members, both held. -/
theorem one_memory_is_a_sector_in_scope_with_D_OM_and_a_held_family_of_two_members {Hold JD Wd : Type}
    (m : Seeker.Contact.Memory) (Jt : FamilyN 2 → JD) (π : Seeker.Contact.Memory → Hold)
    (runs : Wd → Seeker.Contact.Memory → Prop) :
    RetainsOnlyJoint {m} Seeker.Families090.paired90 Jt π ∧ SuccessIsLocal {m} π runs ∧
      (∀ r ∈ ({m} : Set Seeker.Contact.Memory), ∀ r' ∈ ({m} : Set Seeker.Contact.Memory),
        Jt (Seeker.Families090.paired90 r) = Jt (Seeker.Families090.paired90 r') → ∀ w, (runs w r ↔ runs w r')) ∧
      (Seeker.Families090.paired90 m).length = 2 ∧ HeldFam (Seeker.Families090.paired90 m) := by
  have hR : RetainsOnlyJoint {m} Seeker.Families090.paired90 Jt π := by
    rintro r rfl r' rfl _
    rfl
  have hL : SuccessIsLocal {m} π runs := by
    rintro w r rfl r' rfl _
    exact Iff.rfl
  exact ⟨hR, hL, fun r hr r' hr' e w => hL w r hr r' hr' (hR r hr r' hr' e), rfl, paired90_held m⟩

end APFSib.MobiusOccupant.InScope
