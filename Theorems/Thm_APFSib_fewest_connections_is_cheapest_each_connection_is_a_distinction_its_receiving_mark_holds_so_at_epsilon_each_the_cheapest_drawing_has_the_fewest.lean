/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_fewest_connections_is_cheapest_each_connection_is_a_distinction_its_receiving_mark_holds_so_at_epsilon_each_the_cheapest_drawing_has_the_fewest
title: Fewest connections is cheapest. Each connection is a distinction its receiving mark holds, so at epsilon each
 the cheapest drawing has the fewest
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 09:54 and 10:05 ("derive it"). Records 106 and 215.
status: theorems on this packet's supplied definitions only. Research under record 196; no count change.
statement: in words.
 1. The cross is marked exactly when nothing it reads is marked.
 2. Each connection is told apart: a mark tells apart every node it reads.
 3. Only connections are told apart: a mark tells apart no node it does not read.
 4. So the distinctions a drawing holds are exactly its connections.
 5. A drawing is read off what its marks tell apart: two drawings whose marks have the same next values at every
    state are the same drawing.
 6. At epsilon a held distinction, a drawing costs epsilon times its connections.
 7. With epsilon positive, one drawing costs no more than another exactly when it has no more connections.
 8. So, in any class of drawings, the cheapest are exactly those with the fewest connections.
 9. Drawings with equally many connections cost the same: a tie in connections is a tie in price.
note: What it shows. Record 215's fewest connections is A2's cheapest, priced as record 106 prices held ways. The
 bridge, that each connection is a distinction its receiving mark holds, is derived here from the cross alone
 (theorems 2 to 4), with "a mark holds a distinction" read as "its next value tells the two sides apart" (B02's
 separator). It explains why a connection is counted once per receiving mark: the receiving mark is the one that
 holds it. What it does not show: that the occupant's actual run uses each connection; a derivation of E4 from raw
 form (record 215's class is built from E4's own vectors); a break of the 16 to 16 tie with the relabelled rival
 (theorem 9 carries it over).
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ADrawingOfCrossesItsConnectionsWhatItsMarksTellApartAndItsPrice

set_option autoImplicit false

namespace APFSib.CheapestDrawing

variable {n : ℕ}

/-- 1. The cross is marked exactly when nothing it reads is marked. -/
theorem the_cross_is_marked_exactly_when_nothing_it_reads_is_marked (W : Drawing n) (g : Fin n) (s : State n) :
    next W g s = true ↔ ∀ i ∈ W g, s i = false := by
  simp [next, cross]

/-- 2. Each connection is told apart. -/
theorem each_connection_is_told_apart (W : Drawing n) (g : Fin n) (i : Node n) (h : i ∈ W g) :
    TellsApart W g i := by
  refine ⟨fun _ => false, fun heq => ?_⟩
  have h1 : next W g (fun _ => false) = true :=
    (the_cross_is_marked_exactly_when_nothing_it_reads_is_marked W g _).mpr (fun _ _ => rfl)
  have h2 : next W g (Function.update (fun _ => false) i (!((fun _ : Node n => false) i))) ≠ true := by
    rw [Ne, the_cross_is_marked_exactly_when_nothing_it_reads_is_marked]
    intro hall
    have hi := hall i h
    simp at hi
  exact h2 (heq.symm.trans h1)

/-- 3. Only connections are told apart. -/
theorem only_connections_are_told_apart (W : Drawing n) (g : Fin n) (i : Node n) (h : i ∉ W g) :
    ¬ TellsApart W g i := by
  rintro ⟨s, hs⟩
  apply hs
  have key : ∀ j ∈ W g, Function.update s i (!s i) j = s j := by
    intro j hj
    have hne : j ≠ i := fun e => h (e ▸ hj)
    simp [hne]
  rw [Bool.eq_iff_iff, the_cross_is_marked_exactly_when_nothing_it_reads_is_marked,
    the_cross_is_marked_exactly_when_nothing_it_reads_is_marked]
  constructor
  · intro H j hj
    rw [key j hj]
    exact H j hj
  · intro H j hj
    rw [← key j hj]
    exact H j hj

/-- 4. The distinctions a drawing holds are exactly its connections. -/
theorem what_a_drawing_holds_is_its_connections (W : Drawing n) : held W = connections W := by
  ext ⟨g, i⟩
  simp only [held, connections, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ht
    by_contra hn
    exact only_connections_are_told_apart W g i hn ht
  · exact each_connection_is_told_apart W g i

/-- 5. A drawing is read off what its marks tell apart. -/
theorem a_drawing_is_read_off_what_its_marks_tell_apart (W W' : Drawing n)
    (h : ∀ g s, next W g s = next W' g s) : W = W' := by
  funext g
  ext i
  have hiff : TellsApart W g i ↔ TellsApart W' g i := by
    simp only [TellsApart, h]
  constructor
  · intro hi
    by_contra hn
    exact only_connections_are_told_apart W' g i hn (hiff.mp (each_connection_is_told_apart W g i hi))
  · intro hi
    by_contra hn
    exact only_connections_are_told_apart W g i hn (hiff.mpr (each_connection_is_told_apart W' g i hi))

/-- 6. At epsilon a held distinction, a drawing costs epsilon times its connections. -/
theorem a_drawing_costs_epsilon_times_its_connections (ε : ℝ) (W : Drawing n) :
    price ε W = ε * ((connections W).card : ℝ) := by
  rw [price, what_a_drawing_holds_is_its_connections]

/-- 7. With epsilon positive, cheaper exactly when fewer connections. -/
theorem no_dearer_exactly_when_no_more_connections (ε : ℝ) (hε : 0 < ε) (W W' : Drawing n) :
    price ε W ≤ price ε W' ↔ (connections W).card ≤ (connections W').card := by
  rw [a_drawing_costs_epsilon_times_its_connections, a_drawing_costs_epsilon_times_its_connections]
  constructor
  · intro hle
    exact_mod_cast le_of_mul_le_mul_left hle hε
  · intro hle
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) hε.le

/-- 8. The cheapest drawings of a class are exactly those with the fewest connections. -/
theorem the_cheapest_drawings_are_those_with_the_fewest_connections (ε : ℝ) (hε : 0 < ε)
    (K : Set (Drawing n)) (W : Drawing n) : Cheapest ε K W ↔ Fewest K W := by
  constructor
  · rintro ⟨hW, hmin⟩
    exact ⟨hW, fun W' hW' => (no_dearer_exactly_when_no_more_connections ε hε W W').mp (hmin W' hW')⟩
  · rintro ⟨hW, hmin⟩
    exact ⟨hW, fun W' hW' => (no_dearer_exactly_when_no_more_connections ε hε W W').mpr (hmin W' hW')⟩

/-- 9. A tie in connections is a tie in price. -/
theorem a_tie_in_connections_is_a_tie_in_price (ε : ℝ) (W W' : Drawing n)
    (h : (connections W).card = (connections W').card) : price ε W = price ε W' := by
  rw [a_drawing_costs_epsilon_times_its_connections, a_drawing_costs_epsilon_times_its_connections, h]

end APFSib.CheapestDrawing
