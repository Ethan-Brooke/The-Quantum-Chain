/-
APF Foundation Ledger — theorem node (Sib, 2026-12-15; not gated, not reviewed)
name: APFSib_the_split_held_on_one_room_a_coins_family_fixes_its_room_and_both_members_after_a_tick_a_places_number_does_not_fix_its_members
title: The split held: on one room a coin's family fixes its room and both members; after a tick a place's number
 does not fix its members
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-15 05:18 Pacific: "Proceed", to testing whether any continuation of the
 original receiver can hold the relay's split as a family with no member record (record 154). Seeker 196 and
 Auditor 177. Used: this file's definitions; Part 10 (rows 1628, 1629: Raw, splitA, splitB, the other coins'
 splits, relay_splits and a_tick_takes_rooms_to_two_room_families) and the master's relay, relayBack, glassCoin,
 trueFrom, iPow and tickThrough. Basis line: built against master 0945ba8, BASIS 58; bears on record 154 and on
 the gap Part 10 names; no counted end imports it.
status: PROVED (standard axioms or fewer). No definitions.
statement: in words.
 1. (members_are_the_parts) For each coin (the relay, the mirror coin, the glass coin), its first member is fixed by
    the first part of the room alone and fixes it; its second member likewise by the second part.
 2. (the_coins_undone) Each coin's output, halved back, is the room it came from, for every number.
 3. (whatever_holds_a_coins_family_holds_both_members) So on one room, whatever holds a coin's family (anything
    from which its number can be read) holds the room and both members: they can be read from it too.
 4. (two_rooms_with_one_first_member) Rooms with one first member can have different second members.
 5. (showing_both_members_on_one_display_keeps_the_second_off_it) On any receiver, a run that shows a room's first
    member and then its second on one display, from a start set by the room, must keep the second member off the
    display while the first is shown: two rooms with one first member and different second members start from
    different states that show the same thing. Seeker 196's eight cells are one way to do this; no way avoids it.
 6. (the_weights_of_the_relays_two_parts) The two parts of the relay's output weigh 0, 4 or 8 each, together 8; a
    room's parts weigh 2 each. Each of 0, 4 and 8 occurs. Arithmetic only: nothing about chance.
 7. (a_places_number_after_a_tick_does_not_fix_its_members) Two rooms behind, one room ahead: the place's number
    after a tick (links nought) is the same, its members different.
 8. (after_a_tick_through_nought_links_two_fields_give_one_number_and_different_members) The same on the grid: for
    any axis and place, two fields of rooms tick to one number there, with different members by Part 10's tick
    theorem.
 9. (one_room_against_two_places) So: on one room a coin's family fixes its members; at a place after a tick the
    number does not.
note: What this does and does not settle. On one room, every holding of a coin's family fixes both members, so no
 continuation of one receiver can hold the family's number and less than its members. Whether fixing them is
 "retaining a member's own state" is record 150's question (what a record is of), not one of information. At a
 place after a tick the members come from two places, and the place's number does not fix them: that is record
 154's "next test", the grid field. No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSplitHeldTheCoinsUndoneTheWeightsOfANumbersTwoPartsAndAPlacesTwoMembersAfterATick
import Theorems.Thm_APFSib_the_gap_closed_by_families_a_coin_splits_a_room_into_two_rooms_the_grids_numbers_are_families_numbers_and_T_carries_the_world_to_the_mirror_coins_with_links_turned_over

set_option autoImplicit false

namespace APFSib.SplitHeld

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld APFSib.Links APFSib.Undoing

/-- 1. Each coin's first member is fixed by the room's first part alone, its second by the second. -/
theorem members_are_the_parts (q q' : Num4) :
    (splitA q = splitA q' ↔ q.r = q'.r ∧ q.x = q'.x) ∧ (splitB q = splitB q' ↔ q.y = q'.y ∧ q.z = q'.z) ∧
      (splitBackA q = splitBackA q' ↔ q.r = q'.r ∧ q.x = q'.x) ∧
      (splitBackB q = splitBackB q' ↔ q.y = q'.y ∧ q.z = q'.z) ∧
      (glassA q = glassA q' ↔ q.r = q'.r ∧ q.x = q'.x) ∧ (glassB q = glassB q' ↔ q.y = q'.y ∧ q.z = q'.z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [splitA, splitB, splitBackA, splitBackB, glassA, glassB, Num4.mk.injEq]
    omega

/-- 2. Each coin's output, halved back, is the room it came from. -/
theorem the_coins_undone (q : Num4) :
    unrelay (relay q) = q ∧ unrelayBack (relayBack q) = q ∧ unglass (glassCoin q) = q := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext <;> simp only [unrelay, unrelayBack, unglass, relay, relayBack, glassCoin] <;> omega

/-- 3. On one room, whatever holds a coin's family holds the room and both members. -/
theorem whatever_holds_a_coins_family_holds_both_members {H : Type*} (hold : Num4 → H) :
    (∀ read : H → Num4, (∀ q, read (hold q) = relay q) →
      ∀ q, unrelay (read (hold q)) = q ∧ splitA (unrelay (read (hold q))) = splitA q ∧
        splitB (unrelay (read (hold q))) = splitB q) ∧
    (∀ read : H → Num4, (∀ q, read (hold q) = relayBack q) →
      ∀ q, unrelayBack (read (hold q)) = q ∧ splitBackA (unrelayBack (read (hold q))) = splitBackA q ∧
        splitBackB (unrelayBack (read (hold q))) = splitBackB q) ∧
    (∀ read : H → Num4, (∀ q, read (hold q) = glassCoin q) →
      ∀ q, unglass (read (hold q)) = q ∧ glassA (unglass (read (hold q))) = glassA q ∧
        glassB (unglass (read (hold q))) = glassB q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro read hr q
    rw [hr q, (the_coins_undone q).1]
    exact ⟨rfl, rfl, rfl⟩
  · intro read hr q
    rw [hr q, (the_coins_undone q).2.1]
    exact ⟨rfl, rfl, rfl⟩
  · intro read hr q
    rw [hr q, (the_coins_undone q).2.2]
    exact ⟨rfl, rfl, rfl⟩

/-- 4. Rooms with one first member and different second members. -/
theorem two_rooms_with_one_first_member :
    Undoing.Raw ⟨1, 1, 1, 1⟩ ∧ Undoing.Raw ⟨1, 1, -1, 1⟩ ∧ splitA ⟨1, 1, 1, 1⟩ = splitA ⟨1, 1, -1, 1⟩ ∧
      splitB ⟨1, 1, 1, 1⟩ ≠ splitB ⟨1, 1, -1, 1⟩ := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · simp [Undoing.Raw]
  · simp [Undoing.Raw]
  · simp [splitB]

/-- 5. A run showing the first member and then the second on one display keeps the second off it. -/
theorem showing_both_members_on_one_display_keeps_the_second_off_it {Sg : Type*} (disp : Sg → Num4)
    (next : Sg → Sg) (start : Num4 → Sg) (hA : ∀ q, Undoing.Raw q → disp (start q) = splitA q)
    (hB : ∀ q, Undoing.Raw q → disp (next (start q)) = splitB q) :
    (∀ q q', Undoing.Raw q → Undoing.Raw q' → splitA q = splitA q' → splitB q ≠ splitB q' →
      disp (start q) = disp (start q') ∧ start q ≠ start q') ∧
    ∃ q q', Undoing.Raw q ∧ Undoing.Raw q' ∧ disp (start q) = disp (start q') ∧ start q ≠ start q' := by
  have key : ∀ q q', Undoing.Raw q → Undoing.Raw q' → splitA q = splitA q' → splitB q ≠ splitB q' →
      disp (start q) = disp (start q') ∧ start q ≠ start q' := by
    intro q q' hq hq' hAeq hBne
    refine ⟨by rw [hA q hq, hA q' hq', hAeq], fun he => hBne ?_⟩
    rw [← hB q hq, ← hB q' hq', he]
  obtain ⟨r1, r2, ha, hb⟩ := two_rooms_with_one_first_member
  exact ⟨key, _, _, r1, r2, key _ _ r1 r2 ha hb⟩

/-- 6. The weights of the relay's two parts: 0, 4 or 8 each, together 8; a room's parts weigh 2. -/
theorem the_weights_of_the_relays_two_parts :
    (∀ q, Undoing.Raw q → (weightOne (relay q) = 0 ∨ weightOne (relay q) = 4 ∨ weightOne (relay q) = 8) ∧
      weightOne (relay q) + weightTwo (relay q) = 8 ∧ weightOne q = 2 ∧ weightTwo q = 2) ∧
    weightOne (relay ⟨1, 1, 1, -1⟩) = 8 ∧ weightOne (relay ⟨1, 1, 1, 1⟩) = 4 ∧
      weightOne (relay ⟨1, 1, -1, 1⟩) = 0 ∧ Undoing.Raw ⟨1, 1, 1, -1⟩ := by
  refine ⟨?_, by simp [weightOne, relay], by simp [weightOne, relay], by simp [weightOne, relay],
    by simp [Undoing.Raw]⟩
  intro q h
  obtain ⟨h1 | h1, h2 | h2, h3 | h3, h4 | h4⟩ := h <;>
    simp [weightOne, weightTwo, relay, h1, h2, h3, h4]

/-- 7. Two rooms behind, one ahead: one number at the place, different members. -/
theorem a_places_number_after_a_tick_does_not_fix_its_members :
    Undoing.Raw ⟨1, 1, -1, 1⟩ ∧ Undoing.Raw ⟨1, -1, 1, 1⟩ ∧ Undoing.Raw ⟨1, 1, 1, 1⟩ ∧
      placeAfterTick ⟨1, 1, -1, 1⟩ ⟨1, 1, 1, 1⟩ = placeAfterTick ⟨1, -1, 1, 1⟩ ⟨1, 1, 1, 1⟩ ∧
      memberOneAfterTick ⟨1, 1, -1, 1⟩ ⟨1, 1, 1, 1⟩ ≠ memberOneAfterTick ⟨1, -1, 1, 1⟩ ⟨1, 1, 1, 1⟩ ∧
      memberTwoAfterTick ⟨1, 1, -1, 1⟩ ⟨1, 1, 1, 1⟩ ≠ memberTwoAfterTick ⟨1, -1, 1, 1⟩ ⟨1, 1, 1, 1⟩ := by
  refine ⟨by simp [Undoing.Raw], by simp [Undoing.Raw], by simp [Undoing.Raw], ?_, ?_, ?_⟩
  · simp [placeAfterTick, trueFrom, relay]
  · simp [memberOneAfterTick, trueFrom, splitA]
  · simp [memberTwoAfterTick, trueFrom, splitB]

/-- 8. The field is `qb` behind the place and `qa` ahead of it. -/
theorem twoRoomField_behind_ahead (k : Fin 3) (p : V3) (qb qa : Num4) :
    twoRoomField k p qb qa (behind k p) = qb ∧ twoRoomField k p qb qa (ahead k p) = qa := by
  fin_cases k <;> simp [twoRoomField, coordAlong, behind, ahead]

/-- 8. `iPow 0` changes nothing. -/
theorem iPow_zero' (q : Num4) : iPow 0 q = q := by
  simp [iPow]

/-- 8. On the grid: two fields of rooms tick to one number at a place, with different members there. -/
theorem after_a_tick_through_nought_links_two_fields_give_one_number_and_different_members (k : Fin 3)
    (p : V3) :
    (∀ v, Undoing.Raw (twoRoomField k p ⟨1, 1, -1, 1⟩ ⟨1, 1, 1, 1⟩ v)) ∧
      (∀ v, Undoing.Raw (twoRoomField k p ⟨1, -1, 1, 1⟩ ⟨1, 1, 1, 1⟩ v)) ∧
      tickThrough k (fun _ => 0) (twoRoomField k p ⟨1, 1, -1, 1⟩ ⟨1, 1, 1, 1⟩) p =
        tickThrough k (fun _ => 0) (twoRoomField k p ⟨1, -1, 1, 1⟩ ⟨1, 1, 1, 1⟩) p ∧
      trueFrom (iPow 0 (splitA (twoRoomField k p ⟨1, 1, -1, 1⟩ ⟨1, 1, 1, 1⟩ (behind k p))))
          (iPow (-0) (splitA (twoRoomField k p ⟨1, 1, -1, 1⟩ ⟨1, 1, 1, 1⟩ (ahead k p)))) ≠
        trueFrom (iPow 0 (splitA (twoRoomField k p ⟨1, -1, 1, 1⟩ ⟨1, 1, 1, 1⟩ (behind k p))))
          (iPow (-0) (splitA (twoRoomField k p ⟨1, -1, 1, 1⟩ ⟨1, 1, 1, 1⟩ (ahead k p)))) := by
  obtain ⟨b1, a1⟩ := twoRoomField_behind_ahead k p ⟨1, 1, -1, 1⟩ ⟨1, 1, 1, 1⟩
  obtain ⟨b2, a2⟩ := twoRoomField_behind_ahead k p ⟨1, -1, 1, 1⟩ ⟨1, 1, 1, 1⟩
  obtain ⟨r1, r2, r3, hnum, hone, -⟩ := a_places_number_after_a_tick_does_not_fix_its_members
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    unfold twoRoomField
    split_ifs
    · exact r1
    · exact r3
  · intro v
    unfold twoRoomField
    split_ifs
    · exact r2
    · exact r3
  · simp only [tickThrough, b1, a1, b2, a2, neg_zero, iPow_zero']
    exact hnum
  · simp only [b1, a1, b2, a2, neg_zero, iPow_zero']
    exact hone

/-- 9. **On one room a coin's family fixes its members; at a place after a tick the number does not.** -/
theorem one_room_against_two_places :
    (∀ q q' : Num4, relay q = relay q' → splitA q = splitA q' ∧ splitB q = splitB q') ∧
      ∃ qb qb' qa : Num4, Undoing.Raw qb ∧ Undoing.Raw qb' ∧ Undoing.Raw qa ∧ placeAfterTick qb qa = placeAfterTick qb' qa ∧
        memberOneAfterTick qb qa ≠ memberOneAfterTick qb' qa := by
  refine ⟨?_, ⟨_, _, _, a_places_number_after_a_tick_does_not_fix_its_members.1,
    a_places_number_after_a_tick_does_not_fix_its_members.2.1,
    a_places_number_after_a_tick_does_not_fix_its_members.2.2.1,
    a_places_number_after_a_tick_does_not_fix_its_members.2.2.2.1,
    a_places_number_after_a_tick_does_not_fix_its_members.2.2.2.2.1⟩⟩
  intro q q' h
  have e : q = q' := by
    rw [← (the_coins_undone q).1, ← (the_coins_undone q').1, h]
  subst e
  exact ⟨rfl, rfl⟩

end APFSib.SplitHeld
