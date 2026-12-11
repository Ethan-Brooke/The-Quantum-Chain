/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_the_other_side_shut_after_a_gain_is_what_is_held_wholly_on_the_heading_gained
title: At the place with three marks, the other side of a mark cannot be gained exactly when what is held is wholly on this heading; so any making after which the other side cannot be gained leaves what is held wholly on the heading gained, and the other way round; and that does not fix what is left on the heading gained
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Thm_APFPaper6_a_mark_and_a_making_at_a_place and Def_APFPaper6_MarkAndMaking (pass 86). The
 author's ruling of 2026-11-18 17:48 HST (what is held fixes which sides can be gained, and never which
 of two; the pull-back seat's record). The author, 2026-11-20 13:10 HST: "Both of your sentences are
 approved, let’s try to derive them and type the lead next"; the second of the two sentences is "What a
 making does: it gains a side, keeps its record, and leaves what is held wholly on that heading."
consumes_inputs: none. SUPPLIED DATA: the place with three marks of pass 86. Its class of what can
 follow is used; its own making is used only in the fourth theorem.
statement: (a_side_is_shut_iff_the_number_is_wholly_on_the_other_heading) a side of a mark is shut in
 a number exactly when the number is its own part on the other heading.
 (the_other_side_cannot_be_gained_iff_what_is_held_is_wholly_on_this_heading) at any raw state, the
 gain of the other side cannot follow exactly when what is held is wholly on this heading.
 (a_making_shuts_the_other_side_iff_it_leaves_what_is_held_wholly_on_the_heading_gained) for any map m
 taken as a making: after m the other side cannot be gained, from every state where the side is open,
 exactly when m leaves what is held wholly on the heading gained from every such state.
 (the_worlds_making_leaves_what_is_held_wholly_on_the_heading_gained) the world's own making does.
 CONTROL (a_making_that_leaves_twice_the_part_shuts_the_other_side_too): a state with twice the part on
 the heading gained also has the other side shut.
reading: the third clause of the approved sentence says the same as "straight after a side is gained,
 the other side of that mark cannot be gained", given that which sides can be gained is fixed by what is
 held in the way pass 86 types the ruling of 2026-11-18. Which of the two is the more basic is the
 author's to say.
not_claimed: that straight after a gain the other side cannot be gained. NOT DERIVED from the inputs.
 That a making gains a side: that is what a making is. That it keeps its record: not typed here; B06 as
 installed says to draw a distinction is to keep its record, and that a process that keeps no record
 changes nothing that is recorded. That a making leaves the part on the heading gained as it was: the
 world's own making does, SUPPLIED, and the control shows the sentence does not ask it. Anything away
 from one place: on the grid the parts left matter, and nothing here speaks of that.
-/
import Theorems.Thm_APFPaper6_a_mark_and_a_making_at_a_place

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3
namespace APFPaper6.MarkWorld

/-- A side is shut exactly when the number is wholly on the other heading. -/
theorem a_side_is_shut_iff_the_number_is_wholly_on_the_other_heading (s : Bool) (q : Num4) :
    ¬ SideOpen (!s) q ↔ q = partOn s q := by
  cases s
  · simp only [Bool.not_false, SideOpen, partOn, not_or, not_not]
    constructor
    · rintro ⟨h1, h2⟩
      exact Num4.ext h1 h2 rfl rfl
    · intro h
      exact ⟨congrArg Num4.r h, congrArg Num4.x h⟩
  · simp only [Bool.not_true, SideOpen, partOn, not_or, not_not]
    constructor
    · rintro ⟨h1, h2⟩
      exact Num4.ext rfl rfl h1 h2
    · intro h
      exact ⟨congrArg Num4.y h, congrArg Num4.z h⟩

/-- At any raw state: the other side cannot be gained exactly when what is held is wholly on this
heading. Said of the world's own class, with nothing about how the state came to be. -/
theorem the_other_side_cannot_be_gained_iff_what_is_held_is_wholly_on_this_heading (g : Fin 3)
    (s : Bool) (y : St) : ¬ InClass g y (gain g (!s)) ↔ y.2 = partOn s y.2 := by
  rw [a_side_can_be_gained_iff]
  exact a_side_is_shut_iff_the_number_is_wholly_on_the_other_heading s y.2

/-- So for any way at all of making a side: if the other side cannot be gained straight after, what
the making leaves is wholly on the heading gained; and the other way round. -/
theorem a_making_shuts_the_other_side_iff_it_leaves_what_is_held_wholly_on_the_heading_gained
    (g : Fin 3) (m : Bool → St → St) :
    (∀ (s : Bool) (x : St), SideOpen s x.2 → ¬ InClass g (m s x) (gain g (!s))) ↔
      (∀ (s : Bool) (x : St), SideOpen s x.2 → (m s x).2 = partOn s (m s x).2) := by
  constructor
  · intro h s x hx
    exact (the_other_side_cannot_be_gained_iff_what_is_held_is_wholly_on_this_heading g s (m s x)).1
      (h s x hx)
  · intro h s x hx
    exact (the_other_side_cannot_be_gained_iff_what_is_held_is_wholly_on_this_heading g s (m s x)).2
      (h s x hx)

/-- The world's own making is one such. -/
theorem the_worlds_making_leaves_what_is_held_wholly_on_the_heading_gained (g : Fin 3) (s : Bool)
    (x : St) : (made g s x).2 = partOn s (made g s x).2 := by
  cases s <;> rfl

/-- It is not the only one. A making that leaves twice the part on the heading gained also shuts the
other side. So the sentence does not fix what is left on the heading gained. -/
theorem a_making_that_leaves_twice_the_part_shuts_the_other_side_too (g : Fin 3) (s : Bool)
    (x : St) :
    ¬ InClass g (x.1, (⟨2 * (partOn s x.2).r, 2 * (partOn s x.2).x, 2 * (partOn s x.2).y,
      2 * (partOn s x.2).z⟩ : Num4)) (gain g (!s)) := by
  rw [the_other_side_cannot_be_gained_iff_what_is_held_is_wholly_on_this_heading]
  cases s <;> simp [partOn]

end APFPaper6.MarkWorld
