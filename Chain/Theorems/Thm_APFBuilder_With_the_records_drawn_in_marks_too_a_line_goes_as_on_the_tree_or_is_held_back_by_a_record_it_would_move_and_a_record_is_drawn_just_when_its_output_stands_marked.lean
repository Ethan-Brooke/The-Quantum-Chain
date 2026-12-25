/-
name: APFBuilder_With_the_records_drawn_in_marks_too_a_line_goes_as_on_the_tree_or_is_held_back_by_a_record_it_would_move_and_a_record_is_drawn_just_when_its_output_stands_marked
title: With the records drawn in marks too a line goes as on the tree or is held back by a record it would move and a record is drawn just when its output stands marked
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, session EthanBrooke-01WrrBvu, 24 December 2026, on the author's word of 13:24 ("Let's get b06 first"), with the strict rule taken from Auditor 330, passed by Auditor 332 and landed on record 284. The form of rings and movers is Sib's (rows 5625 and 5626). No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Beside the rings and the movers stands a place for the record of each output of the data, where a mark re-enters its own cross. Each line of a ring or a mover comes through two marks more, and passes only while no record stands that it would move. Any line may be crossed at any time. Four stages, each let settle.
 Proved here: quiet_goes_on, quiet_rest, it_reads_what_stands, quiet_comes_to_rest, rest_is_still, the_line_draws, a_still_place, own_still1, own_still2, own_still3, own_back, lift_still1, lift_still2, lift_still3, lift_back, stages_of_a_ring, stages_of_a_mover, every_crossing_has_its_stages, dataOf_eq, book_rest, gates_at_rest, held_reads, once, steady, a_stage, places_go_alone, it_comes_to_rest, a_page_at_rest_is_settled, a_settled_page_is_told, book_at_rest, through_at_rest, through_free, through_held, a_line_of_a_ring_or_a_mover, the_line_draws', a_records_line, what_comes_through.
note: It carries the drawn example of record 284, whose scope stands word for word in the note of the file that has its ends. One drawn example, and nothing of the world: B06 stays installed as it is. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_ThePageWithRingsAndMoversAndRecordsAllDrawnInMarksAndLinesThatARecordHoldsBack

set_option autoImplicit false

namespace APFBuilder.TheBookDrawn

open APFSib.TheMoverDrawn APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

open APFSib.HeldRingWorld hiding step

theorem quiet_goes_on {κ : Bool} (b : Bool) (v w : Seen) {x : Cell} (h : Quiet κ x) : Quiet κ (cellStep b false v w x) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [cellStep, cross, h1, h2, h3, h4]

theorem quiet_rest (b κ : Bool) (p q : Out) : Quiet κ (cellRest b κ p q) := ⟨rfl, rfl, rfl, rfl⟩

theorem it_reads_what_stands : ∀ (c0 c1 c2 c3 nt κ b : Bool) (p q : Out),
    (cellStep b false (ringRest p).seen (ringRest q).seen)^[4] ⟨c0, c1, c2, c3, nt, true, false, !κ, κ⟩ = cellRest b κ p q := by decide +kernel

theorem quiet_comes_to_rest {κ : Bool} (b : Bool) (p q : Out) {x : Cell} (h : Quiet κ x) :
    (cellStep b false (ringRest p).seen (ringRest q).seen)^[4] x = cellRest b κ p q := by
  obtain ⟨c0, c1, c2, c3, nt, nd, g, nk, k⟩ := x
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  exact it_reads_what_stands ..

theorem rest_is_still : ∀ (b κ : Bool) (p q : Out), cellStep b false (ringRest p).seen (ringRest q).seen (cellRest b κ p q) = cellRest b κ p q := by decide +kernel

/-- **the line crossed, and crossed back:** the record is drawn if the output stands marked, and a record that stood goes on standing -/
theorem the_line_draws : ∀ (b κ : Bool) (p q : Out),
    (cellStep b false (ringRest p).seen (ringRest q).seen)^[16] ((cellStep b true (ringRest p).seen (ringRest q).seen)^[12] (cellRest b κ p q)) =
      cellRest b (κ || seenAs b p q) p q := by decide +kernel

theorem a_still_place (b : Bool) (p q : Out) (x : Cell) (h : cellStep b false (ringRest p).seen (ringRest q).seen x = x) : x = cellRest b x.k p q := by
  have e : ∀ t, (cellStep b false (ringRest p).seen (ringRest q).seen)^[t] x = x := fun t => Function.iterate_fixed h t
  have nd : x.nd = true := by rw [← h]; rfl
  have k : x.k = !x.nk := by conv_lhs => rw [← h]
                             simp [cellStep, cross]
  have g : x.g = false := by rw [← h]; simp [cellStep, cross, nd]
  exact (e 4).symm.trans (quiet_comes_to_rest b p q ⟨nd, g, by rw [k, Bool.not_not], rfl⟩)

theorem own_still1 : ∀ p : Out, pair true false (ringShut p, liftRest p) = (ringShut p, liftRest p) := by decide +kernel

theorem own_still2 : ∀ p : Out, pair true true (ringPassed p, liftRest (on p)) = (ringPassed p, liftRest (on p)) := by decide +kernel

theorem own_still3 : ∀ p : Out, pair true false (ringStopped p, liftRest (on p)) = (ringStopped p, liftRest (on p)) := by decide +kernel

/-- shut, and opened again without a pass: the ring is as it was -/
theorem own_back : ∀ p : Out, ∀ t < 12, ((pair false false)^[t] (ringShut p, liftRest p)).2.brings = .none ∧
    (pair false false)^[12] (ringShut p, liftRest p) = (ringRest p, liftRest p) := by decide +kernel

theorem lift_still1 : ∀ p q : Out, liftStep true false blind (liftShut q) = liftShut q ∧ ringStep false false (liftShut q).brings (ringRest p) = ringRest p := by decide +kernel

theorem lift_still2 : ∀ q : Out, liftStep true true blind (liftPassed q) = liftPassed q ∧ ringStep false false (liftPassed q).brings (ringRest q) = ringRest q := by decide +kernel

theorem lift_still3 : ∀ p q : Out, liftStep true false blind (liftStopped q) = liftStopped q ∧ ringStep false false (liftStopped q).brings (ringRest p) = ringRest p := by decide +kernel

theorem lift_back : ∀ q : Out, ∀ t < 12, ((liftStep false false (ringRest q).seen)^[t] (liftShut q)).brings = .none ∧
    (liftStep false false (ringRest q).seen)^[12] (liftShut q) = liftRest q := by decide +kernel

variable {N m : ℕ} (τ : Fin m → Equiv.Perm (Fin N))

theorem stages_of_a_ring (r₀ : Fin N) (p : Fin N → Out) :
    StagesOf τ (.inl r₀) p (ownStage τ r₀ p (ringShut (p r₀)) (liftRest (p r₀))) (ownStage τ r₀ p (ringPassed (p r₀)) (liftRest (on (p r₀))))
      (ownStage τ r₀ p (ringStopped (p r₀)) (liftRest (on (p r₀)))) := by
  obtain ⟨start, e1, e2, e3, e4⟩ := own_stages τ r₀ p
  have b : ∀ q : Out, ∀ t < 1, ∀ (sh pa : Bool) (c : Ring), ((pair sh pa)^[t] (c, liftRest q)).2.brings = .none := fun q t ht sh pa c => by
    obtain rfl : t = 0 := by omega
    exact (still q).2.2
  have f1 := own_phase τ 1 (shutAt (.inl r₀)) r₀ true false p (ringShut (p r₀)) (liftRest (p r₀)) (fun k => by simp [shutAt]) (fun k => by simp [shutAt]) fun t ht => b _ t ht _ _ _
  have f2 := own_phase τ 1 (passAt (.inl r₀)) r₀ true true p (ringPassed (p r₀)) (liftRest (on (p r₀))) (fun k => by simp [passAt]) (fun k => by simp [passAt]) fun t ht => b _ t ht _ _ _
  have f3 := own_phase τ 1 (shutAt (.inl r₀)) r₀ true false p (ringStopped (p r₀)) (liftRest (on (p r₀))) (fun k => by simp [shutAt]) (fun k => by simp [shutAt]) fun t ht => b _ t ht _ _ _
  have f5 := own_phase τ 12 quiet r₀ false false p (ringShut (p r₀)) (liftRest (p r₀)) (fun k => by simp [quiet]) (fun k => by simp [quiet]) fun t ht => (own_back _ t ht).1
  simp only [Function.iterate_one, own_still1] at f1
  simp only [Function.iterate_one, own_still2] at f2
  simp only [Function.iterate_one, own_still3] at f3
  rw [(own_back _ 0 (by decide)).2] at f5
  refine ⟨⟨by rw [start]; exact e1, f1⟩, ⟨e2, f2⟩, ⟨e3, f3⟩, ?_, ?_⟩
  · have := an_own_step_is_one_knock τ r₀ p
    rw [step, start, e1, e2, e3] at this
    exact this
  · rw [start]; exact f5

theorem stages_of_a_mover (j₀ : Fin m) (p : Fin N → Out) :
    StagesOf τ (.inr j₀) p (fun r => (ringRest (p r), fun j => if j = j₀ then liftShut (p (τ j₀ r)) else liftRest (p (τ j r))))
      (moverStage τ j₀ (p ∘ τ j₀) liftPassed) (moverStage τ j₀ (p ∘ τ j₀) liftStopped) := by
  obtain ⟨start, e1, e2, e3, e4⟩ := mover_stages τ j₀ p
  have f1 := mover_phase τ 1 (shutAt (.inr j₀)) j₀ true false (fun _ r => liftShut (p (τ j₀ r))) (fun _ r => ringRest (p r)) (fun _ r => liftRest (p r))
    (fun k => by simp [shutAt]) (fun k => by simp [shutAt]) (fun _ _ _ => (still _).2.2) (fun _ _ _ => (lift_still1 _ _).2)
    (fun _ _ _ => (shut_reads_nothing _ _ blind _).trans (lift_still1 (false, false) _).1) (fun _ _ _ => (still _).2.1)
  have f2 := mover_phase τ 1 (passAt (.inr j₀)) j₀ true true (fun _ r => liftPassed (p (τ j₀ r))) (fun _ r => ringRest (p (τ j₀ r))) (fun _ r => liftRest (p (τ j₀ r)))
    (fun k => by simp [passAt]) (fun k => by simp [passAt]) (fun _ _ _ => (still _).2.2) (fun _ _ _ => (lift_still2 _).2)
    (fun _ _ _ => (shut_reads_nothing _ _ blind _).trans (lift_still2 _).1) (fun _ _ _ => (still _).2.1)
  have f3 := mover_phase τ 1 (shutAt (.inr j₀)) j₀ true false (fun _ r => liftStopped (p (τ j₀ r))) (fun _ r => ringRest (p (τ j₀ r))) (fun _ r => liftRest (p (τ j₀ r)))
    (fun k => by simp [shutAt]) (fun k => by simp [shutAt]) (fun _ _ _ => (still _).2.2) (fun _ _ _ => (lift_still3 _ _).2)
    (fun _ _ _ => (shut_reads_nothing _ _ blind _).trans (lift_still3 (false, false) _).1) (fun _ _ _ => (still _).2.1)
  have f5 := mover_phase τ 12 quiet j₀ false false (fun t r => (liftStep false false (ringRest (p (τ j₀ r))).seen)^[t] (liftShut (p (τ j₀ r)))) (fun _ r => ringRest (p r))
    (fun _ r => liftRest (p r)) (fun k => by simp [quiet]) (fun k => by simp [quiet]) (fun _ _ _ => (still _).2.2)
    (fun t ht r => by rw [(lift_back _ t ht).1]; exact (still _).1) (fun t _ r => (Function.iterate_succ_apply' _ t _).symm) (fun _ _ _ => (still _).2.1)
  simp only [(lift_back _ 0 (by decide)).2, Function.iterate_zero, id] at f5
  refine ⟨⟨by rw [start]; exact e1, f1⟩, ⟨e2, f2⟩, ⟨e3, f3⟩, ?_, ?_⟩
  · have := a_movers_step_moves_the_rings τ j₀ p
    rw [step, start, e1, e2, e3] at this
    exact this
  · rw [start]; exact f5

theorem every_crossing_has_its_stages (ℓ : Name N m) (p : Fin N → Out) : ∃ S1 S2 S3, StagesOf τ ℓ p S1 S2 S3 := by
  cases ℓ with
  | inl r => exact ⟨_, _, _, stages_of_a_ring τ r p⟩
  | inr j => exact ⟨_, _, _, stages_of_a_mover τ j p⟩

variable {n : ℕ}

theorem dataOf_eq (p : Fin (n + 1) → Out) (o : Rd n) : dataOf p o = seenAs o.2 (p o.1.succ) (p 0) := by
  obtain ⟨r, b⟩ := o; cases b <;> simp [dataOf, readAgainst, seenAs, asOuts]

theorem book_rest (p : Fin (n + 1) → Out) (B : Finset (Rd n)) : book (pageRest p B) = B := by ext o; simp [book, pageRest, cellRest]

theorem gates_at_rest (B : Finset (Rd n)) : gatesAt atRest B = fun _ : Name (n + 1) 2 => (⟨true, false⟩ : Gate) := rfl

theorem held_reads {B : Finset (Rd n)} {c : Rd n → Cell} (h : BookIs B c) (ℓ : Name (n + 1) 2) : decide (∃ o, Touches ℓ o ∧ (c o).k = true) = held B ℓ := by
  rw [held, decide_eq_decide]
  exact exists_congr fun o => and_congr_right fun _ => by rw [(h o).2.2.2, decide_eq_true_iff]

/-- one redrawing: the form is redrawn under what came through before, and the marks of the lines follow -/
theorem once (shut pass : Name (n + 1) 2 → Bool) {B : Finset (Rd n)} {z : Page n} (h : BookIs B z.places) :
    (redrawPage shut pass noLine z).form = redraw (twoMovers n) ⟨shut, fun ℓ => (z.gates ℓ).f⟩ z.form ∧
      (∀ ℓ, (redrawPage shut pass noLine z).gates ℓ = ⟨!pass ℓ, !(z.gates ℓ).e && !held B ℓ⟩) ∧ BookIs B (redrawPage shut pass noLine z).places := by
  refine ⟨rfl, fun ℓ => ?_, fun o => quiet_goes_on _ _ _ (h o)⟩
  show (⟨cross [pass ℓ], cross [(z.gates ℓ).e, decide (∃ o, Touches ℓ o ∧ (z.places o).k = true)]⟩ : Gate) = _
  rw [held_reads h]; simp [cross]

/-- with the marks of the lines settled, the form goes on under what comes through -/
theorem steady (shut pass : Name (n + 1) 2 → Bool) {B : Finset (Rd n)} (k : ℕ) : ∀ {z : Page n}, BookIs B z.places → z.gates = gatesAt pass B →
    ((redrawPage shut pass noLine)^[k] z).form = (redraw (twoMovers n) ⟨shut, through pass B⟩)^[k] z.form ∧
      ((redrawPage shut pass noLine)^[k] z).gates = gatesAt pass B ∧ BookIs B ((redrawPage shut pass noLine)^[k] z).places := by
  induction k with
  | zero => exact fun h g => ⟨rfl, g, h⟩
  | succ k ih =>
    intro z h g
    obtain ⟨a, b, c⟩ := ih h g
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨a', b', c'⟩ := once shut pass c
    refine ⟨?_, ?_, c'⟩
    · rw [a', a, b]; rfl
    · funext ℓ; rw [b', b]; simp [gatesAt, through]

/-- **one stage:** for two redrawings the form still has what came through before, and then what comes through now -/
theorem a_stage (shut pass pass' : Name (n + 1) 2 → Bool) {B : Finset (Rd n)} {z : Page n} (h : BookIs B z.places) (g : z.gates = gatesAt pass' B) :
    (settlePage shut pass noLine z).form =
        (redraw (twoMovers n) ⟨shut, through pass B⟩)^[14] ((redraw (twoMovers n) ⟨shut, through pass' B⟩)^[2] z.form) ∧
      (settlePage shut pass noLine z).gates = gatesAt pass B ∧ BookIs B (settlePage shut pass noLine z).places := by
  obtain ⟨a1, b1, c1⟩ := once shut pass h
  obtain ⟨a2, b2, c2⟩ := once shut pass c1
  have g2 : (redrawPage shut pass noLine (redrawPage shut pass noLine z)).gates = gatesAt pass B := by
    funext ℓ; rw [b2, b1]; simp [gatesAt, through]
  obtain ⟨a3, b3, c3⟩ := steady shut pass 14 c2 g2
  have e : settlePage shut pass noLine z = (redrawPage shut pass noLine)^[14] (redrawPage shut pass noLine (redrawPage shut pass noLine z)) := rfl
  refine ⟨?_, by rw [e]; exact b3, by rw [e]; exact c3⟩
  rw [e, a3, a2, a1]
  have l : (fun ℓ => ((redrawPage shut pass noLine z).gates ℓ).f) = through pass' B := by funext ℓ; rw [b1, g]; simp [gatesAt, through]
  rw [l, g]; rfl

theorem places_go_alone (d : Rd n → Bool) (p : Fin (n + 1) → Out) (k : ℕ) (c : Rd n → Cell) :
    (redrawPage atRest atRest d)^[k] ⟨rest (twoMovers n) p, fun _ => ⟨true, false⟩, c⟩ =
      ⟨rest (twoMovers n) p, fun _ => ⟨true, false⟩, fun o => (cellStep o.2 (d o) (ringRest (p o.1.succ)).seen (ringRest (p 0)).seen)^[k] (c o)⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    refine Page.ext (a_rest_is_settled (twoMovers n) p) (funext fun ℓ => ?_) (funext fun o => ?_)
    · simp [redrawPage, cross, atRest]
    · exact (Function.iterate_succ_apply' (cellStep o.2 (d o) (ringRest (p o.1.succ)).seen (ringRest (p 0)).seen) k (c o)).symm

/-- **with every line at rest the page comes to rest,** and each place reads what stands -/
theorem it_comes_to_rest {z : Page n} {p : Fin (n + 1) → Out} {B : Finset (Rd n)} (h : BookIs B z.places) (g : z.gates = gatesAt atRest B)
    (r : settle (twoMovers n) quiet z.form = rest (twoMovers n) p) : settlePage atRest atRest noLine z = pageRest p B := by
  obtain ⟨a, b, c⟩ := steady atRest atRest 12 h g
  have e : settlePage atRest atRest noLine z = (redrawPage atRest atRest noLine)^[4] ((redrawPage atRest atRest noLine)^[12] z) := rfl
  have f : (redrawPage atRest atRest noLine)^[12] z = ⟨rest (twoMovers n) p, fun _ => ⟨true, false⟩, ((redrawPage atRest atRest noLine)^[12] z).places⟩ :=
    Page.ext (a.trans r) b rfl
  rw [e, f, places_go_alone]
  exact Page.ext rfl rfl (funext fun o => quiet_comes_to_rest _ _ _ (c o))

theorem a_page_at_rest_is_settled (p : Fin (n + 1) → Out) (B : Finset (Rd n)) : SettledPage (pageRest p B) :=
  (places_go_alone noLine p 1 _).trans (Page.ext rfl rfl (funext fun _ => rest_is_still ..))

/-- **A settled page is told by its outputs and its book, mark for mark.** -/
theorem a_settled_page_is_told (z : Page n) : SettledPage z ↔ z = pageRest (outOf z.form) (book z) := by
  constructor
  · intro h
    have e : ∀ ℓ, (z.gates ℓ).e = true := fun ℓ => by rw [← h]; simp [redrawPage, cross, atRest]
    have f : ∀ ℓ, (z.gates ℓ).f = false := fun ℓ => by rw [← h]; simp [redrawPage, cross, e]
    have h1 : z.form = rest (twoMovers n) (outOf z.form) := by
      refine (settled_is_told_by_the_outputs _ _).1 ?_
      have := congrArg Page.form h
      simp only [redrawPage, f] at this
      exact this
    refine Page.ext h1 (funext fun ℓ => ?_) (funext fun o => ?_)
    · show z.gates ℓ = ⟨true, false⟩
      rw [← e ℓ, ← f ℓ]
    · have c : cellStep o.2 false (z.form o.1.succ).1.seen (z.form 0).1.seen (z.places o) = z.places o := congrFun (congrArg Page.places h) o
      rw [h1] at c
      have := a_still_place o.2 (outOf z.form o.1.succ) (outOf z.form 0) (z.places o) c
      rw [this]
      show _ = cellRest o.2 (decide (o ∈ book z)) _ _
      congr 1
      show (z.places o).k = _
      rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp [book]
  · intro h; rw [h]; exact a_page_at_rest_is_settled _ _

theorem book_at_rest (p : Fin (n + 1) → Out) (B : Finset (Rd n)) : BookIs B (pageRest p B).places := fun _ => quiet_rest ..

theorem through_at_rest (B : Finset (Rd n)) : through atRest B = atRest := by funext ℓ; simp [through, atRest]

theorem through_free {B : Finset (Rd n)} {ℓ : Name (n + 1) 2} (h : held B ℓ = false) : through (only ℓ) B = only ℓ := by
  funext k; by_cases e : k = ℓ
  · subst e; simp [through, h]
  · simp [through, only, e]

theorem through_held {B : Finset (Rd n)} {ℓ : Name (n + 1) 2} (h : held B ℓ = true) : through (only ℓ) B = atRest := by
  funext k; by_cases e : k = ℓ
  · subst e; simp [through, h, atRest]
  · simp [through, only, e, atRest]

/-- **1. To cross a line of a ring or of a mover.** If no record that it would move stands, the rings go as they go on the tree. If one does, the page is left as it was. Either way
no record is drawn and none is taken away -/
theorem a_line_of_a_ring_or_a_mover (ℓ : Name (n + 1) 2) (p : Fin (n + 1) → Out) (B : Finset (Rd n)) :
    crossLine (.inl ℓ) (pageRest p B) = pageRest (if held B ℓ = true then p else doesTo (twoMovers n) ℓ p) B := by
  obtain ⟨S1, S2, S3, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, a4, a5⟩ := every_crossing_has_its_stages (twoMovers n) ℓ p
  have it : ∀ {f : Form (n + 1) 2 → Form (n + 1) 2} {S : Form (n + 1) 2} (k : ℕ), f S = S → f^[k] S = S := fun k h => Function.iterate_fixed h k
  obtain ⟨f1, g1, h1⟩ := a_stage (only ℓ) atRest atRest (book_at_rest p B) (gates_at_rest B).symm
  have s1 : (settlePage (only ℓ) atRest noLine (pageRest p B)).form = S1 := by
    rw [f1, through_at_rest, ← Function.iterate_add_apply]
    show (redraw (twoMovers n) (shutAt ℓ))^[4 + 12] (rest (twoMovers n) p) = S1
    rw [Function.iterate_add_apply]
    exact (congrArg _ a1).trans (it 4 b1)
  obtain ⟨f2, g2, h2⟩ := a_stage (only ℓ) (only ℓ) atRest h1 g1
  obtain ⟨f3, g3, h3⟩ := a_stage (only ℓ) atRest (only ℓ) h2 g2
  show settlePage atRest atRest noLine _ = _
  rw [s1, through_at_rest] at f2
  have keep1 : (redraw (twoMovers n) ⟨only ℓ, atRest⟩)^[2] S1 = S1 := it 2 b1
  rw [keep1] at f2
  cases hh : held B ℓ with
  | false =>
    rw [through_free hh] at f2 f3
    have s2 : (settlePage (only ℓ) (only ℓ) noLine (settlePage (only ℓ) atRest noLine (pageRest p B))).form = S2 := by
      rw [f2]
      show (redraw (twoMovers n) (passAt ℓ))^[2 + 12] S1 = S2
      rw [Function.iterate_add_apply]
      exact (congrArg _ a2).trans (it 2 b2)
    rw [s2, through_at_rest] at f3
    have keep2 : (redraw (twoMovers n) ⟨only ℓ, only ℓ⟩)^[2] S2 = S2 := it 2 b2
    rw [keep2] at f3
    have s3 : (settlePage (only ℓ) atRest noLine (settlePage (only ℓ) (only ℓ) noLine (settlePage (only ℓ) atRest noLine (pageRest p B)))).form = S3 := by
      rw [f3]
      show (redraw (twoMovers n) (shutAt ℓ))^[2 + 12] S2 = S3
      rw [Function.iterate_add_apply]
      exact (congrArg _ a3).trans (it 2 b3)
    exact it_comes_to_rest h3 g3 (by rw [s3]; exact a4)
  | true =>
    rw [through_held hh] at f2 f3
    have s2 : (settlePage (only ℓ) (only ℓ) noLine (settlePage (only ℓ) atRest noLine (pageRest p B))).form = S1 := f2.trans (it 14 b1)
    rw [s2, through_at_rest, keep1] at f3
    have s3 := f3.trans (it (f := redraw (twoMovers n) ⟨only ℓ, atRest⟩) 14 b1)
    exact it_comes_to_rest h3 g3 (by rw [s3]; exact a5)

theorem the_line_draws' : ∀ (b κ : Bool) (p q : Out),
    (cellStep b false (ringRest p).seen (ringRest q).seen)^[16] ((cellStep b true (ringRest p).seen (ringRest q).seen)^[16] (cellRest b κ p q)) =
      cellRest b (κ || seenAs b p q) p q := by decide +kernel

/-- **2. To cross a record's line draws that record, just when its output stands marked.** The rings, the movers and every other record are left as they were. -/
theorem a_records_line (o : Rd n) (p : Fin (n + 1) → Out) (B : Finset (Rd n)) : crossLine (.inr o) (pageRest p B) = pageRest p (written o p B) := by
  show (redrawPage atRest atRest noLine)^[16] ((redrawPage atRest atRest fun o' => decide (o' = o))^[16] ⟨_, _, _⟩) = _
  rw [places_go_alone, places_go_alone]
  refine Page.ext rfl rfl (funext fun o' => ?_)
  show (cellStep o'.2 false _ _)^[16] _ = cellRest _ _ _ _
  by_cases e : o' = o
  · subst e
    simp only [decide_true]
    rw [the_line_draws', ← dataOf_eq]
    congr 1
    rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, written]
    split_ifs with h <;> simp [h]
  · simp only [e, decide_false]
    rw [Function.iterate_fixed (rest_is_still _ _ _ _), Function.iterate_fixed (rest_is_still _ _ _ _)]
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, written]
    split_ifs <;> simp [e]

/-- **a line that comes through moves no recorded output** -/
theorem what_comes_through {B : Finset (Rd n)} {ℓ : Name (n + 1) 2} (h : held B ℓ = false) (p : Fin (n + 1) → Out) {o : Rd n} (ho : o ∈ B) :
    dataOf (doesTo (twoMovers n) ℓ p) o = dataOf p o := by
  have t : ¬ Touches ℓ o := fun t => by simp only [held, decide_eq_false_iff_not] at h; exact h ⟨o, t, ho⟩
  cases ℓ with
  | inr j => exact absurd trivial t
  | inl r =>
    simp only [Touches, not_or] at t
    rw [dataOf_eq, dataOf_eq]
    show seenAs _ (Function.update p r _ _) (Function.update p r _ _) = _
    rw [Function.update_of_ne (Ne.symm t.2), Function.update_of_ne (Ne.symm t.1)]

end APFBuilder.TheBookDrawn
