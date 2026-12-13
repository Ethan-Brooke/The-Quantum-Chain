/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_G_prime_the_occupants_in_step_pair_holds_its_context_and_every_grid_fragment_keeps_every_place_the_number_of_a_family_of_held_rings_exactly_the_parity_of_each_heading
title: G′. The occupant's in-step pair holds its context, and every grid fragment keeps every place the number of a
 family of held rings, which is exactly each heading's parity
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 09:37: "Do it", of G′ (MSG sib 447; Seeker 162). Draft v3's bridge G′;
 record 107. Used: the one world (APFOne.Agree, APFOne.uTurn; statement 7 of the one world's theorem file keeps
 Agree through the coupled step); the master's ends on n rings (a_context_of_held_rings_knocked_holds_its_ways_knocked,
 a_knocked_tallys_number_is_i_times); the master's grid world (APFPaper6.MarkGrid); this packet's sixteenth file
 (placeNum, numN_re, numN_im, one_context_reads_as_a_place) and its G′ definitions. Basis line: built against master
 bbc14e6, BASIS 58; bears on record 107 and call 8; no counted end imports it.
status: THEOREMS. Not a ruling.
statement: in words.
 A. At the occupant, in the one world.
  1. (the_two_modulators_number_is_their_contexts) What the two modulators read as, as a place's number, is the
     number of the occupant's context of the two rings they read.
  2. (in_step_is_the_pair_holding_the_occupants_context) The one world's "in step" at a pair of places is exactly:
     the first way's number there is the number of the family holding the occupant's one context.
  3. (the_coupled_steps_turn_is_i_on_both_rings) The coupled step's turn of that number is i on both rings.
  4. (the_coupled_step_carries_the_occupants_context_to_its_rings_knocked,
     in_step_the_coupled_steps_turn_puts_the_knocked_context_there) With both rings held, that turn is the number
     of the same context with every ring knocked; so after the coupled step the pair holds the knocked context.
 B. Which numbers a place can hold as a family of held rings.
  5. (heldWay_held, heldWay_marks) Each of the four ways has a held ring.
  6. (a_family_of_held_rings_counted_by_way) Any counts of the ways are the tally of an actual family of held rings,
     each on its heading.
  7. (a_context_is_its_two_rings_on_their_headings) A context of two rings is the family of its two rings on their
     headings.
  8. (a_place_holds_a_family_of_held_rings_exactly_when_each_headings_parts_are_of_one_parity) A place's number is
     the number of a family of held rings exactly when each heading's two parts are of one parity.
 C. The grid keeps it.
  9. (relay_keeps_parts_paired, tickField_keeps_parts_paired, partOn_keeps_parts_paired, onlyAt_keeps_parts_paired,
     every_fragment_keeps_every_place_paired) Every fragment of the grid world keeps every place's parts paired.
 10. (g_prime_every_fragment_keeps_every_place_a_family_of_held_rings) So if every place holds the number of a
     family of held rings, after any fragment every place does again.
note: What it shows. The original occupant's link to the field (the one world's in-step pair) is record 107 at that
 pair, for the occupant's one context, and the coupled step keeps it as the common knock. The field never leaves the
 numbers families of held rings can have, under any fragment. Not by this file: which family a reached place holds
 (the number fixes it only up to oriented multiplicity, as the master's tally theorems say); that a physical step on
 the field is the occupant's moves done to that family (F1, F2); and the tied grid's joint field over pairs of places,
 on which "in step" is said, as against the grid world's field, on which the fragments act here. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_GPrimeTheOccupantsContextInTheOneWorldAHeldRingForEachWayAFamilyOfHeldRingsCountedByWayAndEachHeadingsPartsOfOneParity
import Definitions.Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld
import Theorems.Thm_APFSib_rings_as_fields_a_held_ring_is_a_Gaussian_number_two_are_a_grid_place_a_family_is_the_field_there_by_its_oriented_multiplicity_holds_move_rings_and_the_turn_mixes_them
import Theorems.Thm_APFOccupant_the_ends_at_a_place_and_at_the_field_hold_for_contexts_of_any_number_of_held_rings_so_no_end_needs_two

set_option autoImplicit false

namespace APFSib.MobiusOccupant.Bridge

open APFPaper6 APFPaper6.TurnRule3 APFOccupant.AnyRings APFSib.MobiusOccupant.RingsAsFields APFMark.Inside

/-- A.1 What the two modulators read as is the number of the occupant's context of their two rings. -/
theorem the_two_modulators_number_is_their_contexts (z : APFMark.Listed.St (1, 17)) :
    numOfTwo (firstOf z) (secondOf z) = placeNum (numN (waysN (ctxOfMods z))) := by
  rw [one_context_reads_as_a_place]
  rfl

theorem tallyN_single (c : CtxN 2) : tallyN [c] = waysN c := by
  simp [tallyN]

/-- A.2 In step at a pair is the pair holding the family of the occupant's one context. -/
theorem in_step_is_the_pair_holding_the_occupants_context (a : APFOne.GCtx) (p0 q0 : V3)
    (x : APFOne.St (a, twoModulators)) :
    APFOne.Agree a p0 q0 x ↔ (x.1.2 p0 q0).1 = placeNum (numN (tallyN [ctxOfMods x.2])) := by
  rw [tallyN_single]
  have e := the_two_modulators_number_is_their_contexts x.2
  unfold APFOne.Agree
  rw [e]

/-- A.3 The coupled step's turn of a place's number is i on both rings. -/
theorem the_coupled_steps_turn_is_i_on_both_rings (w : Fin 2 → GaussianInt) :
    turnInPlace APFOne.uTurn (placeNum w) = placeNum (fun k => quarter * w k) := by
  apply Num4.ext <;>
    simp [turnInPlace, APFOne.uTurn, qmul, placeNum, quarter, Zsqrtd.re_mul, Zsqrtd.im_mul]

/-- A.4 With both rings held, the coupled step's turn is the number of the context with every ring knocked. -/
theorem the_coupled_step_carries_the_occupants_context_to_its_rings_knocked (c : CtxN 2)
    (hc : ∀ k, APFPaper5.K1.SideAndRing.held (c k)) :
    turnInPlace APFOne.uTurn (placeNum (numN (tallyN [c]))) = placeNum (numN (tallyN [knockCtx c])) := by
  rw [the_coupled_steps_turn_is_i_on_both_rings, tallyN_single, tallyN_single,
    a_context_of_held_rings_knocked_holds_its_ways_knocked c hc, a_knocked_tallys_number_is_i_times]
  rfl

/-- A.4 In step, the coupled step's turn puts the occupant's knocked context at the pair. -/
theorem in_step_the_coupled_steps_turn_puts_the_knocked_context_there (a : APFOne.GCtx) (p0 q0 : V3)
    (x : APFOne.St (a, twoModulators)) (hA : APFOne.Agree a p0 q0 x)
    (hc : ∀ k, APFPaper5.K1.SideAndRing.held (ctxOfMods x.2 k)) :
    turnInPlace APFOne.uTurn (x.1.2 p0 q0).1 = placeNum (numN (tallyN [knockCtx (ctxOfMods x.2)])) := by
  rw [(in_step_is_the_pair_holding_the_occupants_context a p0 q0 x).1 hA]
  exact the_coupled_step_carries_the_occupants_context_to_its_rings_knocked _ hc

/-- B.5 Each way has a held ring. -/
theorem heldWay_held (a b : Bool) : APFPaper5.K1.SideAndRing.held (heldWay a b) := by
  unfold APFPaper5.K1.SideAndRing.held
  cases a <;> cases b <;> decide

/-- B.5 The held ring of a way has the way's outputs at marks 3 and 7. -/
theorem heldWay_marks (a b : Bool) : (heldWay a b).2 3 = a ∧ (heldWay a b).2 7 = b := by
  cases a <;> cases b <;> decide

theorem memberWays_heldWay (k : Fin 2) (a b : Bool) (v : WayN 2) :
    memberWays (k, heldWay a b) v = if v = (k, a, b) then 1 else 0 := by
  obtain ⟨h3, h7⟩ := heldWay_marks a b
  simp only [memberWays, h3, h7]

theorem ringsTally_append (l l' : List (Fin 2 × APFPaper5.K1.SideAndRing.St)) :
    ringsTally (l ++ l') = ringsTally l + ringsTally l' := by
  simp only [ringsTally, List.map_append, List.sum_append]

theorem ringsTally_flatMap {α : Type} (l : List α) (f : α → List (Fin 2 × APFPaper5.K1.SideAndRing.St)) :
    ringsTally (l.flatMap f) = (l.map fun a => ringsTally (f a)).sum := by
  induction l with
  | nil => simp [ringsTally]
  | cons a l ih => rw [List.flatMap_cons, ringsTally_append, ih, List.map_cons, List.sum_cons]

/-- B.6 Any counts of the ways are the tally of an actual family of held rings, each on its heading. -/
theorem a_family_of_held_rings_counted_by_way (t : WayN 2 → ℤ) (ht : ∀ v, 0 ≤ t v) :
    (∀ m ∈ ringsOfCounts t, APFPaper5.K1.SideAndRing.held m.2) ∧ ringsTally (ringsOfCounts t) = t := by
  constructor
  · intro m hm
    simp only [ringsOfCounts, List.mem_flatMap, List.mem_replicate] at hm
    obtain ⟨v, _, _, rfl⟩ := hm
    exact heldWay_held _ _
  · funext v
    rw [ringsOfCounts, ringsTally_flatMap, Finset.sum_map_toList, Finset.sum_apply]
    simp only [ringsTally, List.map_replicate, List.sum_replicate, Pi.smul_apply, memberWays_heldWay,
      Prod.mk.eta, smul_ite, smul_zero, nsmul_eq_mul, mul_one]
    rw [Finset.sum_ite_eq]
    simp [Int.toNat_of_nonneg (ht v)]

/-- B.7 A context of two rings is the family of its two rings on their headings. -/
theorem a_context_is_its_two_rings_on_their_headings (c : CtxN 2) :
    ringsTally [(0, c 0), (1, c 1)] = waysN c := by
  funext v
  obtain ⟨k, a, b⟩ := v
  simp only [ringsTally, memberWays, waysN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Pi.add_apply, Prod.mk.injEq, add_zero]
  fin_cases k
  · by_cases h3 : (c 0).2 3 = a <;> by_cases h7 : (c 0).2 7 = b <;> simp_all [eq_comm]
  · by_cases h3 : (c 1).2 3 = a <;> by_cases h7 : (c 1).2 7 = b <;> simp_all [eq_comm]

/-- Every tally's number has each heading's parts of one parity. -/
theorem numN_parts_paired (t : WayN 2 → ℤ) : PartsPaired (placeNum (numN t)) := by
  have h0r := numN_re t 0
  have h0i := numN_im t 0
  have h1r := numN_re t 1
  have h1i := numN_im t 1
  simp only [PartsPaired, placeNum]
  rw [h0r, h0i, h1r, h1i]
  constructor <;> omega

theorem countsFor_nonneg (q : Num4) (v : WayN 2) : 0 ≤ countsFor q v := by
  obtain ⟨k, a, b⟩ := v
  cases a <;> cases b <;> exact le_max_right _ _

theorem the_counts_put_the_number_back (q : Num4) (hq : PartsPaired q) :
    placeNum (numN (countsFor q)) = q := by
  obtain ⟨h0, h1⟩ := hq
  apply Num4.ext
  · show (numN (countsFor q) 0).re = q.r
    rw [numN_re]
    simp only [countsFor, ringsOf, Matrix.cons_val_zero]
    omega
  · show (numN (countsFor q) 0).im = q.x
    rw [numN_im]
    simp only [countsFor, ringsOf, Matrix.cons_val_zero]
    omega
  · show (numN (countsFor q) 1).re = q.y
    rw [numN_re]
    simp only [countsFor, ringsOf, Matrix.cons_val_one, Matrix.cons_val_zero]
    omega
  · show (numN (countsFor q) 1).im = q.z
    rw [numN_im]
    simp only [countsFor, ringsOf, Matrix.cons_val_one, Matrix.cons_val_zero]
    omega

/-- B.8 A place's number is the number of a family of held rings exactly when each heading's parts are of one
parity. -/
theorem a_place_holds_a_family_of_held_rings_exactly_when_each_headings_parts_are_of_one_parity (q : Num4) :
    (∃ fam : List (Fin 2 × APFPaper5.K1.SideAndRing.St), (∀ m ∈ fam, APFPaper5.K1.SideAndRing.held m.2) ∧
      placeNum (numN (ringsTally fam)) = q) ↔ PartsPaired q := by
  constructor
  · rintro ⟨fam, _, rfl⟩
    exact numN_parts_paired _
  · intro hq
    obtain ⟨hh, ht⟩ := a_family_of_held_rings_counted_by_way (countsFor q) (countsFor_nonneg q)
    exact ⟨ringsOfCounts (countsFor q), hh, by rw [ht]; exact the_counts_put_the_number_back q hq⟩

/-- C.9 The rule's turn onto the next axis keeps each heading's parts paired. -/
theorem relay_keeps_parts_paired (q : Num4) (h : PartsPaired q) : PartsPaired (MarkWorld.relay q) := by
  obtain ⟨h0, h1⟩ := h
  simp only [PartsPaired, MarkWorld.relay]
  constructor <;> omega

/-- C.9 A tick of the whole field keeps every place paired. -/
theorem tickField_keeps_parts_paired (k : Fin 3) (ψ : V3 → Num4) (h : ∀ p, PartsPaired (ψ p)) (p : V3) :
    PartsPaired (MarkGrid.tickField k ψ p) := by
  have hb := relay_keeps_parts_paired _ (h (MarkGrid.behind k p))
  have ha := relay_keeps_parts_paired _ (h (MarkGrid.ahead k p))
  unfold PartsPaired at hb ha ⊢
  exact ⟨hb.1, ha.2⟩

/-- C.9 Keeping one heading's part keeps it paired. -/
theorem partOn_keeps_parts_paired (s : Bool) (q : Num4) (h : PartsPaired q) :
    PartsPaired (MarkWorld.partOn s q) := by
  obtain ⟨h0, h1⟩ := h
  cases s <;> simp only [PartsPaired, MarkWorld.partOn] <;> constructor <;> omega

/-- C.9 Keeping one place's number keeps every place paired. -/
theorem onlyAt_keeps_parts_paired (c : V3) (q : Num4) (h : PartsPaired q) (p : V3) :
    PartsPaired (MarkGrid.onlyAt c q p) := by
  unfold MarkGrid.onlyAt
  split_ifs
  · exact h
  · simp [PartsPaired]

/-- C.9 Every fragment of the grid world keeps every place's parts paired. -/
theorem every_fragment_keeps_every_place_paired {g h : Fin 3} (f : MarkGrid.Fr g h) (x : MarkGrid.St)
    (hx : ∀ p, PartsPaired (x.2 p)) (p : V3) : PartsPaired ((MarkGrid.act f x).2 p) := by
  cases f with
  | rd => exact hx p
  | mk c _ s => exact onlyAt_keeps_parts_paired c _ (partOn_keeps_parts_paired s _ (hx c)) p
  | tick => exact tickField_keeps_parts_paired (g + 1) x.2 hx p

/-- C.10 G′ on the field: if every place holds the number of a family of held rings, after any fragment every
place does again. -/
theorem g_prime_every_fragment_keeps_every_place_a_family_of_held_rings {g h : Fin 3} (f : MarkGrid.Fr g h)
    (x : MarkGrid.St)
    (hx : ∀ p, ∃ fam : List (Fin 2 × APFPaper5.K1.SideAndRing.St),
      (∀ m ∈ fam, APFPaper5.K1.SideAndRing.held m.2) ∧ placeNum (numN (ringsTally fam)) = x.2 p) (p : V3) :
    ∃ fam : List (Fin 2 × APFPaper5.K1.SideAndRing.St),
      (∀ m ∈ fam, APFPaper5.K1.SideAndRing.held m.2) ∧ placeNum (numN (ringsTally fam)) = (MarkGrid.act f x).2 p :=
  (a_place_holds_a_family_of_held_rings_exactly_when_each_headings_parts_are_of_one_parity _).2
    (every_fragment_keeps_every_place_paired f x
      (fun p => (a_place_holds_a_family_of_held_rings_exactly_when_each_headings_parts_are_of_one_parity _).1 (hx p))
      p)

end APFSib.MobiusOccupant.Bridge
