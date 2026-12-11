/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_on_the_supplied_grid_the_plain_tick_named_place_by_place_is_a_tick_through_links_and_along_one_axis_every_link_is_such_a_naming
title: On the supplied grid, the plain tick named place by place is a tick through links, and along one axis
 every link is such a naming
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 15:21 Pacific: "proceeed - lets do both of them\",
 to this seat's Next line: the link between places, look for what on file could force it. A direction; not
 a ruling. Looked at first: the builder's record of the ruling of 21 November 06:10 HST (what is recorded is
 the way round of one hold against another); row 371, statement 6 (the places are the grid); the builder's
 files of 27 and 28 November on the quarter-turn one world (a way turned place by place with its links
 carries every word; no turn changes a loop count; a loop of any count but nought is seen by what can
 follow) and on the tube form; this seat's files on loop counts and the complex unit. On file and used: this
 seat's file of 27 November on ticks through links, statements 3 and 4, with its definitions.
status: PROVED, of the definitions on file. SUPPLIED: the tick, and the tick through links, are the supplied
 grid's. Nothing here derives a link with a loop count. No definition is added.
statement: in words. A naming of the places gives each place a count of quarter turns.
 1. The grid's plain tick, with each place named by its own count, is the tick through links that are the
    differences of the counts at the two ends of each step.
 2. Along one axis every link is the difference of a count at each place.
 3. So along one axis the tick through any links is the grid's plain tick in some naming of the places.
note: What it shows. A link as such is not an addition to the plain grid: in every naming of the places but
 one, the plain tick already runs through links (statement 1). And along one axis nothing more can be had:
 every link there is a naming (statements 2 and 3). So a link can be a fact only where two axes close a
 loop. That last step is on file, in the builder's quarter-turn one world: no turn changes a loop count, and
 a loop of any count but nought is seen by what can follow. WHAT IT DOES NOT SHOW. That any loop count is
 other than nought: nothing found forces one; the tube form supplies it. That links whose loop counts are
 all nought are namings when there is more than one axis: not typed here. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.TheLinkAsANaming

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld APFSib.Links

/-- **1. The grid's plain tick, with each place named by its own count, is the tick through links that are
the differences of the counts at the two ends of each step.** -/
theorem the_grids_tick_with_each_place_named_by_its_own_count_is_the_tick_through_the_differences_of_the_counts
    (k : Fin 3) (g : V3 → ZMod 4) (ψ : V3 → Num4) :
    tickThrough k (turnLinks k g (fun _ => 0)) (turnAtEach g ψ) = turnAtEach g (tickField k ψ) := by
  rw [the_tick_through_turned_links_carries_a_quarter_turn_made_place_by_place,
    at_even_links_the_tick_through_links_is_the_grids_tick]

/-- **2. Along one axis every link is the difference of a count at each place.** -/
theorem along_one_axis_every_link_is_the_difference_of_a_count_at_each_place
    (k : Fin 3) (lnk : V3 → ZMod 4) : ∃ g : V3 → ZMod 4, turnLinks k g (fun _ => 0) = lnk := by
  have anti : ∀ a : ℤ → ZMod 4, ∃ s : ℤ → ZMod 4, ∀ n : ℤ, s (n + 1) - s n = a n := by
    intro a
    refine ⟨fun n => @Int.rec (fun _ => ZMod 4) (fun m => ∑ i ∈ Finset.range m, a (Int.ofNat i))
      (fun m => -∑ j ∈ Finset.range (m + 1), a (Int.negSucc j)) n, ?_⟩
    intro n
    cases n with
    | ofNat m =>
      show (∑ i ∈ Finset.range (m + 1), a (Int.ofNat i)) - (∑ i ∈ Finset.range m, a (Int.ofNat i)) =
        a (Int.ofNat m)
      rw [Finset.sum_range_succ]
      ring
    | negSucc m =>
      cases m with
      | zero =>
        show (∑ i ∈ Finset.range 0, a (Int.ofNat i)) -
          (-∑ j ∈ Finset.range (0 + 1), a (Int.negSucc j)) = a (Int.negSucc 0)
        simp
      | succ m =>
        show (-∑ j ∈ Finset.range (m + 1), a (Int.negSucc j)) -
          (-∑ j ∈ Finset.range (m + 1 + 1), a (Int.negSucc j)) = a (Int.negSucc (m + 1))
        rw [Finset.sum_range_succ (fun j => a (Int.negSucc j)) (m + 1)]
        ring
  rcases k with ⟨_ | _ | _ | n, hk⟩
  · choose S hS using fun yz : ℤ × ℤ => anti (fun i => lnk ⟨i, yz.1, yz.2⟩)
    refine ⟨fun p => S (p.y, p.z) p.x, ?_⟩
    funext p
    show 0 + S (p.y, p.z) (p.x + 1) - S (p.y, p.z) p.x = lnk p
    rw [zero_add]
    exact hS (p.y, p.z) p.x
  · choose S hS using fun xz : ℤ × ℤ => anti (fun i => lnk ⟨xz.1, i, xz.2⟩)
    refine ⟨fun p => S (p.x, p.z) p.y, ?_⟩
    funext p
    show 0 + S (p.x, p.z) (p.y + 1) - S (p.x, p.z) p.y = lnk p
    rw [zero_add]
    exact hS (p.x, p.z) p.y
  · choose S hS using fun xy : ℤ × ℤ => anti (fun i => lnk ⟨xy.1, xy.2, i⟩)
    refine ⟨fun p => S (p.x, p.y) p.z, ?_⟩
    funext p
    show 0 + S (p.x, p.y) (p.z + 1) - S (p.x, p.y) p.z = lnk p
    rw [zero_add]
    exact hS (p.x, p.y) p.z
  · omega

/-- **3. So along one axis the tick through any links is the grid's plain tick in some naming of the
places.** -/
theorem so_along_one_axis_the_tick_through_any_links_is_the_grids_tick_in_some_naming_of_the_places
    (k : Fin 3) (lnk : V3 → ZMod 4) :
    ∃ g : V3 → ZMod 4, ∀ ψ : V3 → Num4,
      tickThrough k lnk (turnAtEach g ψ) = turnAtEach g (tickField k ψ) := by
  obtain ⟨g, hg⟩ := along_one_axis_every_link_is_the_difference_of_a_count_at_each_place k lnk
  refine ⟨g, fun ψ => ?_⟩
  rw [← hg]
  exact the_grids_tick_with_each_place_named_by_its_own_count_is_the_tick_through_the_differences_of_the_counts
    k g ψ

end APFSib.TheLinkAsANaming
