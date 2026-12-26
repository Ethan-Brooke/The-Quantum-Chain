/-
name: APFSib_No_shared_clock_is_needed_to_settle_a_stage_and_the_page_with_its_records_ends_where_it_ends_on_the_tree_whatever_the_order_of_redrawing_in_each_stage
title: No shared clock is needed to settle a stage and the page with its records ends where it ends on the tree whatever the order of redrawing in each stage
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The page of rows 5676 to 5683, at any number of rings. Each stage comes to rest, and where it comes to rest does not hang on the order. So a run of lines ends where the page of the tree ends, mark for mark, records and all. Every such order can be had, and redrawing all marks together is one of them.
 Proved here: Goes.ring, Goes.mover, Goes.gate, Goes.place, Goes.ringGate, Goes.moverGate, book_stands, reads_book, gate_still, gate_held, gate_comes, page_comes, quiet_ring, own_stage, mover_stage, only_self, only_other, gates_other, book_at, ring_seen, ring_shut_still, lift_shut_still, own1, own2, own3, own_kept, own4, own_form_at_rest, blind_when_shut, mover1, mover2, mover3, mover_kept, mover4, moved_form_at_rest, form_stands, record1, record2, page_told, all_together, stands_pageOf, every_order_is_one, stays_there, ComesTo.settles, four_stages, the_order_makes_no_difference, settled_goes_on, no_clock_is_needed.
note: Sib 706, passed by Auditor 342 and 350. The limits are hers. The page is begun at rest. The list of lines is fixed and in order, and so are the stages and what each is given. In each stage every mark must be offered again after every time, and all the marks redrawn at a moment read the same page. What is not needed is a shared clock inside a stage. A mark that reads late, or another order of stages, is outside this. A research companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world. Record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ThePageWithItsRecordsWorkedByStagesWithTheMarksOfEachRedrawnInAnyOrderAndNoneLeftOutForEver
import Theorems.Thm_APFSib_A_records_place_comes_to_one_rest_in_every_order_of_its_nine_marks_when_its_line_is_crossed_back

set_option autoImplicit false

namespace APFSib.AnyOrder

open Filter APFSib.TheMoverDrawn APFBuilder.TheBookDrawn APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

open APFSib.HeldRingWorld hiding step

variable {n : ℕ}

section parts

variable {shut pass : Name (n + 1) 2 → Bool} {d : Rd n → Bool} {y : ℕ → Page n} (h : Goes shut pass d y)

include h

theorem Goes.ring (r : Fin (n + 1)) : Turns ringMarks (fun t => ((y t).form r).1) fun t => ringStep (shut (.inl r)) ((y t).gates (.inl r)).f (broughtTo (y t) r) ((y t).form r).1 :=
  h.part (fun i => .inl (r, i)) (fun _ _ => rfl) fun _ _ => rfl

theorem Goes.mover (r : Fin (n + 1)) (j : Fin 2) :
    Turns liftMarks (fun t => ((y t).form r).2 j) fun t => liftStep (shut (.inr j)) ((y t).gates (.inr j)).f ((y t).form (twoMovers n j r)).1.seen (((y t).form r).2 j) :=
  h.part (fun i => .inr (.inl ((r, j), i))) (fun _ _ => rfl) fun _ _ => rfl

theorem Goes.gate (ℓ : Name (n + 1) 2) : Turns gateMarks (fun t => (y t).gates ℓ) fun t => ⟨cross [pass ℓ], cross [((y t).gates ℓ).e, decide (∃ o, Touches ℓ o ∧ ((y t).places o).k = true)]⟩ :=
  h.part (fun i => .inr (.inr (.inl (ℓ, i)))) (fun _ _ => rfl) fun _ _ => rfl

theorem Goes.place (o : Rd n) : Turns cellMarks (fun t => (y t).places o) fun t => cellStep o.2 (d o) ((y t).form o.1.succ).1.seen ((y t).form 0).1.seen ((y t).places o) :=
  h.part (fun i => .inr (.inr (.inr (o, i)))) (fun _ _ => rfl) fun _ _ => rfl

theorem Goes.ringGate (r : Fin (n + 1)) : Turns (both ringMarks gateMarks) (fun t => (((y t).form r).1, (y t).gates (.inl r)))
    fun t => (ringStep (shut (.inl r)) ((y t).gates (.inl r)).f (broughtTo (y t) r) ((y t).form r).1, ⟨cross [pass (.inl r)], cross [((y t).gates (.inl r)).e, decide (∃ o, Touches (.inl r) o ∧ ((y t).places o).k = true)]⟩) :=
  h.part (Sum.elim (fun i => .inl (r, i)) fun i => .inr (.inr (.inl (.inl r, i)))) (fun _ k => by cases k <;> rfl) fun _ k => by cases k <;> rfl

theorem Goes.moverGate (r : Fin (n + 1)) (j : Fin 2) : Turns (both liftMarks gateMarks) (fun t => (((y t).form r).2 j, (y t).gates (.inr j)))
    fun t => (liftStep (shut (.inr j)) ((y t).gates (.inr j)).f ((y t).form (twoMovers n j r)).1.seen (((y t).form r).2 j), ⟨cross [pass (.inr j)], cross [((y t).gates (.inr j)).e, decide (∃ o, Touches (.inr j) o ∧ ((y t).places o).k = true)]⟩) :=
  h.part (Sum.elim (fun i => .inr (.inl ((r, j), i))) fun i => .inr (.inr (.inl (.inr j, i)))) (fun _ k => by cases k <;> rfl) fun _ k => by cases k <;> rfl

end parts

section form

variable {shut pass : Name (n + 1) 2 → Bool} {y : ℕ → Page n} {B : Finset (Rd n)}

/-- no record's line is crossed, so the book stands as it did -/
theorem book_stands (h : Goes shut pass noLine y) (b0 : BookIs B (y 0).places) : ∀ t, BookIs B (y t).places := fun t o => place_quiet _ _ (h.place o) (b0 o) t

theorem reads_book (h : Goes shut pass noLine y) (b0 : BookIs B (y 0).places) (ℓ : Name (n + 1) 2) (t : ℕ) : decide (∃ o, Touches ℓ o ∧ ((y t).places o).k = true) = held B ℓ := held_reads (book_stands h b0 t) ℓ

/-- a line that is not crossed is not let by -/
theorem gate_still (h : Goes shut pass noLine y) (ℓ : Name (n + 1) 2) (hp : pass ℓ = false) (g0 : (y 0).gates ℓ = ⟨true, false⟩) : ∀ t, (y t).gates ℓ = ⟨true, false⟩ :=
  (h.gate ℓ).still gate_told _ g0 fun t e => by simp only [e, hp]; simp [cross]

/-- a line that a record holds is not let by -/
theorem gate_held (h : Goes shut pass noLine y) (b0 : BookIs B (y 0).places) (ℓ : Name (n + 1) 2) (hh : held B ℓ = true) (g0 : ((y 0).gates ℓ).f = false) : ∀ t, ((y t).gates ℓ).f = false :=
  (h.gate ℓ).stays 1 false g0 fun t _ => by
    show cross [((y t).gates ℓ).e, decide (∃ o, Touches ℓ o ∧ ((y t).places o).k = true)] = false
    rw [reads_book h b0, hh]; exact under_one (by simp)

theorem gate_comes (h : Goes shut pass noLine y) (b0 : BookIs B (y 0).places) (ℓ : Name (n + 1) 2) : ∀ᶠ t in atTop, (y t).gates ℓ = gatesAt pass B ℓ := by
  have e : ∀ᶠ t in atTop, ((y t).gates ℓ).e = !pass ℓ := (h.gate ℓ).comes 0 _ (.of_forall fun t => by show cross [pass ℓ] = _; cases pass ℓ <;> rfl)
  have f : ∀ᶠ t in atTop, ((y t).gates ℓ).f = (pass ℓ && !held B ℓ) := (h.gate ℓ).comes 1 _ (e.mono fun t a => by
    show cross [((y t).gates ℓ).e, decide (∃ o, Touches ℓ o ∧ ((y t).places o).k = true)] = _
    rw [reads_book h b0, a]; cases pass ℓ <;> cases held B ℓ <;> rfl)
  exact (e.and f).mono fun t a => by
    show (y t).gates ℓ = ⟨!pass ℓ, pass ℓ && !held B ℓ⟩
    rcases hg : (y t).gates ℓ with ⟨e', f'⟩
    rw [hg] at a; exact congrArg₂ Gate.mk a.1 a.2

theorem page_comes (h : Goes shut pass noLine y) (b0 : BookIs B (y 0).places) (F : Form (n + 1) 2) (p : Fin (n + 1) → Out) (hR : ∀ r, ∀ᶠ t in atTop, ((y t).form r).1 = (F r).1)
    (hL : ∀ r j, ∀ᶠ t in atTop, ((y t).form r).2 j = (F r).2 j) (hs : ∀ r, (F r).1.seen = (ringRest (p r)).seen) : ∀ᶠ t in atTop, y t = pageAt F (gatesAt pass B) p B := by
  have s : ∀ r, ∀ᶠ t in atTop, ((y t).form r).1.seen = (ringRest (p r)).seen := fun r => (hR r).mono fun t e => by rw [e, hs]
  have c : ∀ o : Rd n, ∀ᶠ t in atTop, (y t).places o = cellRest o.2 (decide (o ∈ B)) (p o.1.succ) (p 0) := fun o => place_reads _ _ (h.place o) _ _ (b0 o) (s _) (s _)
  have g := eventually_all.2 fun ℓ => gate_comes h b0 ℓ
  filter_upwards [eventually_all.2 hR, eventually_all.2 fun r => eventually_all.2 (hL r), g, eventually_all.2 c] with t e1 e2 e3 e4
  exact Page.ext (funext fun r => Prod.ext (e1 r) (funext (e2 r))) (funext e3) (funext e4)

theorem quiet_ring (h : Goes shut pass noLine y) (r : Fin (n + 1)) (hs : shut (.inl r) = false) (hf : ∀ t, ((y t).gates (.inl r)).f = false) (none : ∀ t, broughtTo (y t) r = .none) (p : Out)
    (h0 : ((y 0).form r).1 = ringRest p) : ∀ t, ((y t).form r).1 = ringRest p := (h.ring r).still ring_told _ h0 fun t e => by simp only [hs, hf t, none t, e]; exact (APFSib.TheMoverDrawn.still p).1

theorem own_stage (h : Goes shut pass noLine y) (b0 : BookIs B (y 0).places) (r₀ : Fin (n + 1)) (hk : ∀ k, k ≠ .inl r₀ → shut k = false ∧ pass k = false ∧ (y 0).gates k = ⟨true, false⟩)
    (p p' : Fin (n + 1) → Out) (pp : ∀ r, r ≠ r₀ → p' r = p r) (c c' : Ring) (f0 : (y 0).form = ownForm r₀ p c) (cs : c'.seen = (ringRest (p' r₀)).seen)
    (key : (∀ t, broughtTo (y t) r₀ = .none) → ∀ᶠ t in atTop, ((y t).form r₀).1 = c') : ∀ᶠ t in atTop, y t = pageAt (ownForm r₀ p' c') (gatesAt pass B) p' B := by
  have gf : ∀ k, k ≠ .inl r₀ → ∀ t, ((y t).gates k).f = false := fun k e t => by rw [gate_still h k (hk k e).2.1 (hk k e).2.2 t]
  have mv : ∀ r j, Turns liftMarks (fun t => ((y t).form r).2 j) fun t => liftStep false false ((y t).form (twoMovers n j r)).1.seen (((y t).form r).2 j) := fun r j => by
    have := h.mover r j; simp only [(hk (.inr j) (by simp)).1, gf (.inr j) (by simp)] at this; exact this
  have l0 : ∀ r j, ((y 0).form r).2 j = liftRest (p (twoMovers n j r)) := fun r j => by rw [f0]; rfl
  have none : ∀ r t, broughtTo (y t) r = .none := fun r t => together_none fun j => (mover_quiet (mv r j) (by simp only [l0]; rfl) (by simp only [l0]; rfl) t).2
  have hR : ∀ r, ∀ᶠ t in atTop, ((y t).form r).1 = (ownForm r₀ p' c' r).1 := fun r => by
    by_cases e : r = r₀
    · subst e; simpa [ownForm] using key (none r)
    · refine .of_forall fun t => ?_
      rw [quiet_ring h r (hk _ (by simpa using e)).1 (gf _ (by simpa using e)) (none r) (p r) (by rw [f0]; simp [ownForm, e]) t]
      simp [ownForm, e, pp r e]
  have hs : ∀ r, (ownForm r₀ p' c' r).1.seen = (ringRest (p' r)).seen := fun r => by
    by_cases e : r = r₀
    · subst e; simpa [ownForm] using cs
    · simp [ownForm, e]
  exact page_comes h b0 _ p' hR (fun r j => mover_follows (mv r j) _ (by simp only [l0]; rfl) (by simp only [l0]; rfl) ((hR _).mono fun t e => by rw [e, hs])) hs

theorem mover_stage (h : Goes shut pass noLine y) (b0 : BookIs B (y 0).places) (j₀ : Fin 2) (hk : ∀ k, k ≠ .inr j₀ → shut k = false ∧ pass k = false ∧ (y 0).gates k = ⟨true, false⟩)
    (p p' : Fin (n + 1) → Out) (A A' : Fin (n + 1) → Lift) (f0 : (y 0).form = movedForm j₀ p A)
    (key : (∀ r t, broughtTo (y t) r = (((y t).form r).2 j₀).brings) → (∀ r t, ((y t).gates (.inl r)).f = false) →
      (∀ r, ∀ᶠ t in atTop, ((y t).form r).2 j₀ = A' r) ∧ ∀ r, ∀ᶠ t in atTop, ((y t).form r).1 = ringRest (p' r)) : ∀ᶠ t in atTop, y t = pageAt (movedForm j₀ p' A') (gatesAt pass B) p' B := by
  have gf : ∀ k, k ≠ .inr j₀ → ∀ t, ((y t).gates k).f = false := fun k e t => by rw [gate_still h k (hk k e).2.1 (hk k e).2.2 t]
  have mv : ∀ r j, j ≠ j₀ → Turns liftMarks (fun t => ((y t).form r).2 j) fun t => liftStep false false ((y t).form (twoMovers n j r)).1.seen (((y t).form r).2 j) := fun r j e => by
    have := h.mover r j; simp only [(hk (.inr j) (by simpa using e)).1, gf (.inr j) (by simpa using e)] at this; exact this
  have l0 : ∀ r j, j ≠ j₀ → ((y 0).form r).2 j = liftRest (p (twoMovers n j r)) := fun r j e => by rw [f0]; simp [movedForm, e]
  have one : ∀ r t, broughtTo (y t) r = (((y t).form r).2 j₀).brings := fun r t => together_one j₀ fun j e => (mover_quiet (mv r j e) (by simp only [l0 r j e]; rfl) (by simp only [l0 r j e]; rfl) t).2
  obtain ⟨kL, kR⟩ := key one fun r => gf _ (by simp)
  refine page_comes h b0 (movedForm j₀ p' A') p' kR (fun r j => ?_) fun _ => rfl
  by_cases e : j = j₀
  · subst e; simpa [movedForm] using kL r
  · simp only [movedForm, e, if_false]
    exact mover_follows (mv r j e) _ (by simp only [l0 r j e]; rfl) (by simp only [l0 r j e]; rfl) ((kR _).mono fun t e => by rw [e])

end form

theorem only_self (ℓ : Name (n + 1) 2) : only ℓ ℓ = true := by simp [only]

theorem only_other {ℓ k : Name (n + 1) 2} (e : k ≠ ℓ) : only ℓ k = false := by simp [only, e]

theorem gates_other (B : Finset (Rd n)) {ℓ k : Name (n + 1) 2} (e : k ≠ ℓ) : gatesAt (only ℓ) B k = ⟨true, false⟩ := by simp [gatesAt, through, only_other e]

theorem book_at (F : Form (n + 1) 2) (g : Name (n + 1) 2 → Gate) (p : Fin (n + 1) → Out) (B : Finset (Rd n)) : BookIs B (pageAt F g p B).places := fun _ => quiet_rest ..

theorem ring_seen : ∀ p : Out, (ringShut p).seen = (ringRest p).seen ∧ (ringPassed p).seen = (ringRest (on p)).seen ∧ (ringStopped p).seen = (ringRest (on p)).seen := by decide +kernel

theorem ring_shut_still : ∀ p : Out, ringStep true false .none (ringShut p) = ringShut p := by decide +kernel

theorem lift_shut_still : ∀ q : Out, liftStep true false blind (liftShut q) = liftShut q ∧ (liftShut q).np = true ∧ (liftShut q).brings = .none ∧ (liftStopped q).np = true ∧ (liftStopped q).brings = .none := by decide +kernel

section own

variable (r₀ : Fin (n + 1)) (p : Fin (n + 1) → Out) (B : Finset (Rd n))

theorem own1 : ComesTo (only (.inl r₀)) atRest noLine (pageAt (ownForm r₀ p (ringRest (p r₀))) (gatesAt atRest B) p B) (pageAt (ownForm r₀ p (ringShut (p r₀))) (gatesAt atRest B) p B) := fun y h h0 => by
  refine own_stage h (by rw [h0]; exact book_at _ _ _ _) r₀ (fun k e => ⟨only_other e, rfl, by rw [h0]; rfl⟩) p p (fun _ _ => rfl) (ringRest (p r₀)) _ (by rw [h0]; rfl) (ring_seen _).1 fun none => ?_
  have gf := gate_still h (.inl r₀) rfl (by rw [h0]; rfl)
  exact (settles (h.ring r₀) l17 ring_told (ringStep true false .none) ringOf ring_back (fun t => by simp only [only_self, gf t, none t]) 6 (ringRest (p r₀)) (ringShut (p r₀)) (by simp only [h0]; simp [pageAt, ownForm]) (own_shut _)).2

theorem own2 (hh : held B (.inl r₀) = false) : ComesTo (only (.inl r₀)) (only (.inl r₀)) noLine (pageAt (ownForm r₀ p (ringShut (p r₀))) (gatesAt atRest B) p B)
    (pageAt (ownForm r₀ (knocked r₀ p) (ringPassed (p r₀))) (gatesAt (only (.inl r₀)) B) (knocked r₀ p) B) := fun y h h0 => by
  have b0 : BookIs B (y 0).places := by rw [h0]; exact book_at _ _ _ _
  refine own_stage h b0 r₀ (fun k e => ⟨only_other e, only_other e, by rw [h0]; rfl⟩) p _ (fun r e => Function.update_of_ne e _ _) (ringShut (p r₀)) _ (by rw [h0]; rfl) (by rw [knocked, Function.update_self]; exact (ring_seen _).2.1) fun none => ?_
  have := (settles (h.ringGate r₀) l17g (both_told ring_told gate_told) (ownWith true) ringGateOf ring_gate_back (fun t => by simp only [only_self, none t, reads_book h b0, hh]; rfl) 14 (ringShut (p r₀), ⟨true, false⟩) (ringPassed (p r₀), ⟨false, true⟩)
    (by simp only [h0]; simp [pageAt, ownForm, gatesAt, through, atRest]) (own_pass _)).2
  exact this.mono fun t e => congrArg Prod.fst e

theorem own3 (hh : held B (.inl r₀) = false) (p' : Fin (n + 1) → Out) (q : Out) (hq : p' r₀ = on q) : ComesTo (only (.inl r₀)) atRest noLine (pageAt (ownForm r₀ p' (ringPassed q)) (gatesAt (only (.inl r₀)) B) p' B)
    (pageAt (ownForm r₀ p' (ringStopped q)) (gatesAt atRest B) p' B) := fun y h h0 => by
  have b0 : BookIs B (y 0).places := by rw [h0]; exact book_at _ _ _ _
  refine own_stage h b0 r₀ (fun k e => ⟨only_other e, rfl, by rw [h0]; exact gates_other B e⟩) p' p' (fun _ _ => rfl) (ringPassed q) _ (by rw [h0]; rfl) (by rw [hq]; exact (ring_seen _).2.2) fun none => ?_
  have := (settles (h.ringGate r₀) l17g (both_told ring_told gate_told) (ownWith false) ringGateOf ring_gate_back (fun t => by simp only [only_self, none t, reads_book h b0, hh]; rfl) 10 (ringPassed q, ⟨false, true⟩) (ringStopped q, ⟨true, false⟩)
    (by simp only [h0]; simp [pageAt, ownForm, gatesAt, through, only_self, hh]) (own_stop _)).2
  exact this.mono fun t e => congrArg Prod.fst e

/-- a record stands in the way: the ring stays as it is, shut -/
theorem own_kept (hh : held B (.inl r₀) = true) (pass pass' : Name (n + 1) 2 → Bool) (hp : ∀ k, k ≠ .inl r₀ → pass k = false ∧ pass' k = false) :
    ComesTo (only (.inl r₀)) pass noLine (pageAt (ownForm r₀ p (ringShut (p r₀))) (gatesAt pass' B) p B) (pageAt (ownForm r₀ p (ringShut (p r₀))) (gatesAt pass B) p B) := fun y h h0 => by
  have b0 : BookIs B (y 0).places := by rw [h0]; exact book_at _ _ _ _
  refine own_stage h b0 r₀ (fun k e => ⟨only_other e, (hp k e).1, by rw [h0]; simp [pageAt, gatesAt, through, (hp k e).2]⟩) p p (fun _ _ => rfl) (ringShut (p r₀)) _ (by rw [h0]; rfl) (ring_seen _).1 fun none => ?_
  have gf := gate_held h b0 (.inl r₀) hh (by rw [h0]; simp [pageAt, gatesAt, through, hh])
  exact .of_forall ((h.ring r₀).still ring_told _ (by simp only [h0]; simp [pageAt, ownForm]) fun t e => by simp only [only_self, gf t, none t, e]; exact ring_shut_still _)

theorem own4 (c : Ring) (p' : Fin (n + 1) → Out)
    (ok : Checked (fun x => l17.map (ringMarks (ringStep false false .none (ringOf x)))) 6 (l17.map (ringMarks c)) (l17.map (ringMarks (ringRest (p' r₀)))) = true) :
    ComesTo atRest atRest noLine (pageAt (ownForm r₀ p' c) (gatesAt atRest B) p' B) (pageAt (ownForm r₀ p' (ringRest (p' r₀))) (gatesAt atRest B) p' B) := fun y h h0 => by
  refine own_stage h (by rw [h0]; exact book_at _ _ _ _) r₀ (fun k e => ⟨rfl, rfl, by rw [h0]; rfl⟩) p' p' (fun _ _ => rfl) c _ (by rw [h0]; rfl) rfl fun none => ?_
  have gf := gate_still h (.inl r₀) rfl (by rw [h0]; rfl)
  exact (settles (h.ring r₀) l17 ring_told (ringStep false false .none) ringOf ring_back (fun t => by simp only [atRest, gf t, none t]) 6 c _ (by simp only [h0]; simp [pageAt, ownForm]) ok).2

theorem own_form_at_rest : pageAt (ownForm r₀ p (ringRest (p r₀))) (gatesAt atRest B) p B = pageRest p B := by
  refine Page.ext (funext fun r => Prod.ext ?_ rfl) rfl rfl
  show (if r = r₀ then ringRest (p r₀) else ringRest (p r)) = ringRest (p r)
  split
  · next e => rw [e]
  · rfl

end own

section mover

variable (j₀ : Fin 2) (p : Fin (n + 1) → Out) (B : Finset (Rd n))

theorem blind_when_shut (v : Seen) (l : Lift) (ps : Bool) : liftStep true ps v l = liftStep true ps blind l := rfl

theorem mover1 : ComesTo (only (.inr j₀)) atRest noLine (pageAt (movedForm j₀ p fun r => liftRest (p (twoMovers n j₀ r))) (gatesAt atRest B) p B)
    (pageAt (movedForm j₀ p fun r => liftShut (p (twoMovers n j₀ r))) (gatesAt atRest B) p B) := fun y h h0 => by
  refine mover_stage h (by rw [h0]; exact book_at _ _ _ _) j₀ (fun k e => ⟨only_other e, rfl, by rw [h0]; rfl⟩) p p _ _ (by rw [h0]; rfl) fun one rf => ?_
  have gf := gate_still h (.inr j₀) rfl (by rw [h0]; rfl)
  have st : ∀ r, ((y 0).form r).2 j₀ = liftRest (p (twoMovers n j₀ r)) := fun r => by rw [h0]; simp [pageAt, movedForm]
  have mv : ∀ r, Turns liftMarks (fun t => ((y t).form r).2 j₀) fun t => liftStep true false ((y t).form (twoMovers n j₀ r)).1.seen (((y t).form r).2 j₀) := fun r => by
    have := h.mover r j₀; simp only [only_self, gf] at this; exact this
  refine ⟨fun r => (settles (mv r) l19 lift_told (liftStep true false blind) liftOf lift_back' (fun t => rfl) 6 _ _ (st r) (mover_shut _)).2, fun r => .of_forall ?_⟩
  exact quiet_ring h r (only_other (by simp)) (rf r) (fun t => (one r t).trans (mover_quiet (mv r) (by simp only [st]; rfl) (by simp only [st]; rfl) t).2) (p r) (by rw [h0]; rfl)

theorem mover2 (hh : held B (.inr j₀) = false) : ComesTo (only (.inr j₀)) (only (.inr j₀)) noLine (pageAt (movedForm j₀ p fun r => liftShut (p (twoMovers n j₀ r))) (gatesAt atRest B) p B)
    (pageAt (movedForm j₀ (moved j₀ p) fun r => liftPassed (moved j₀ p r)) (gatesAt (only (.inr j₀)) B) (moved j₀ p) B) := fun y h h0 => by
  have b0 : BookIs B (y 0).places := by rw [h0]; exact book_at _ _ _ _
  refine mover_stage h b0 j₀ (fun k e => ⟨only_other e, only_other e, by rw [h0]; rfl⟩) p _ _ _ (by rw [h0]; rfl) fun one rf => ?_
  have L : ∀ r, ∀ᶠ t in atTop, ((y t).form r).2 j₀ = liftPassed (moved j₀ p r) := fun r => by
    have := (settles (h.moverGate r j₀) l19g (both_told lift_told gate_told) (moverWith true) liftGateOf lift_gate_back (fun t => by simp only [only_self, reads_book h b0, hh]; rfl) 10 (liftShut (moved j₀ p r), ⟨true, false⟩) (liftPassed (moved j₀ p r), ⟨false, true⟩)
      (by simp only [h0]; simp [pageAt, movedForm, gatesAt, through, atRest]) (mover_pass _)).2
    exact this.mono fun t e => congrArg Prod.fst e
  refine ⟨L, fun r => ?_⟩
  have rg := h.ring r
  simp only [only_other (show (.inl r : Name (n + 1) 2) ≠ .inr j₀ by simp), rf r, one r] at rg
  exact ring_is_set rg _ ((L r).mono fun t e => by rw [e])

theorem mover3 (hh : held B (.inr j₀) = false) (p' : Fin (n + 1) → Out) : ComesTo (only (.inr j₀)) atRest noLine (pageAt (movedForm j₀ p' fun r => liftPassed (p' r)) (gatesAt (only (.inr j₀)) B) p' B)
    (pageAt (movedForm j₀ p' fun r => liftStopped (p' r)) (gatesAt atRest B) p' B) := fun y h h0 => by
  have b0 : BookIs B (y 0).places := by rw [h0]; exact book_at _ _ _ _
  refine mover_stage h b0 j₀ (fun k e => ⟨only_other e, rfl, by rw [h0]; exact gates_other B e⟩) p' p' _ _ (by rw [h0]; rfl) fun one rf => ?_
  have S := fun r => settles (h.moverGate r j₀) l19g (both_told lift_told gate_told) (moverWith false) liftGateOf lift_gate_back (fun t => by simp only [only_self, reads_book h b0, hh]; rfl) 10 (liftPassed (p' r), ⟨false, true⟩) (liftStopped (p' r), ⟨true, false⟩)
      (by simp only [h0]; simp [pageAt, movedForm, gatesAt, through, only_self, hh]) (mover_stop _)
  refine ⟨fun r => (S r).2.mono fun t e => congrArg Prod.fst e, fun r => .of_forall ?_⟩
  refine (h.ring r).still ring_told _ (by rw [h0]; rfl) fun t e => ?_
  have soft := List.all_eq_true.1 (mover_stop_soft (p' r)) _ ((S r).1 t)
  simp only [lift_gate_back, decide_eq_true_eq] at soft
  simp only [only_other (show (.inl r : Name (n + 1) 2) ≠ .inr j₀ by simp), rf r, one r, e]; exact soft

theorem mover_kept (hh : held B (.inr j₀) = true) (pass pass' : Name (n + 1) 2 → Bool) (hp : ∀ k, k ≠ .inr j₀ → pass k = false ∧ pass' k = false) (A : Fin (n + 1) → Out) :
    ComesTo (only (.inr j₀)) pass noLine (pageAt (movedForm j₀ p fun r => liftShut (A r)) (gatesAt pass' B) p B) (pageAt (movedForm j₀ p fun r => liftShut (A r)) (gatesAt pass B) p B) := fun y h h0 => by
  have b0 : BookIs B (y 0).places := by rw [h0]; exact book_at _ _ _ _
  refine mover_stage h b0 j₀ (fun k e => ⟨only_other e, (hp k e).1, by rw [h0]; simp [pageAt, gatesAt, through, (hp k e).2]⟩) p p _ _ (by rw [h0]; rfl) fun one rf => ?_
  have gf := gate_held h b0 (.inr j₀) hh (by rw [h0]; simp [pageAt, gatesAt, through, hh])
  have L : ∀ r t, ((y t).form r).2 j₀ = liftShut (A r) := fun r => (h.mover r j₀).still lift_told _ (by rw [h0]; simp [pageAt, movedForm]) fun t e => by simp only [only_self, gf t, e]; exact (lift_shut_still _).1
  exact ⟨fun r => .of_forall (L r), fun r => .of_forall (quiet_ring h r (only_other (by simp)) (rf r) (fun t => by rw [one, L]; exact (lift_shut_still _).2.2.1) (p r) (by rw [h0]; rfl))⟩

theorem mover4 (A : Fin (n + 1) → Lift) (hA : ∀ r, (A r).np = true ∧ (A r).brings = .none) :
    ComesTo atRest atRest noLine (pageAt (movedForm j₀ p A) (gatesAt atRest B) p B) (pageAt (movedForm j₀ p fun r => liftRest (p (twoMovers n j₀ r))) (gatesAt atRest B) p B) := fun y h h0 => by
  refine mover_stage h (by rw [h0]; exact book_at _ _ _ _) j₀ (fun k e => ⟨rfl, rfl, by rw [h0]; rfl⟩) p p _ _ (by rw [h0]; rfl) fun one rf => ?_
  have gf := gate_still h (.inr j₀) rfl (by rw [h0]; rfl)
  have st : ∀ r, ((y 0).form r).2 j₀ = A r := fun r => by rw [h0]; simp [pageAt, movedForm]
  have mv : ∀ r, Turns liftMarks (fun t => ((y t).form r).2 j₀) fun t => liftStep false false ((y t).form (twoMovers n j₀ r)).1.seen (((y t).form r).2 j₀) := fun r => by
    have := h.mover r j₀; simp only [atRest, gf] at this; exact this
  have R : ∀ r t, ((y t).form r).1 = ringRest (p r) := fun r => quiet_ring h r rfl (rf r) (fun t => (one r t).trans (mover_quiet (mv r) (by simp only [st]; exact (hA r).1) (by simp only [st]; exact (hA r).2) t).2) (p r) (by rw [h0]; rfl)
  exact ⟨fun r => mover_follows (mv r) _ (by simp only [st]; exact (hA r).1) (by simp only [st]; exact (hA r).2) (.of_forall fun t => by rw [R]), fun r => .of_forall (R r)⟩

theorem moved_form_at_rest : pageAt (movedForm j₀ p fun r => liftRest (p (twoMovers n j₀ r))) (gatesAt atRest B) p B = pageRest p B := by
  refine Page.ext (funext fun r => Prod.ext rfl (funext fun j => ?_)) rfl rfl
  show (if j = j₀ then liftRest (p (twoMovers n j₀ r)) else liftRest (p (twoMovers n j r))) = liftRest (p (twoMovers n j r))
  split
  · next e => rw [e]
  · rfl

end mover

/-- with every line of the rings and the movers at rest, the rings, the movers and the lines stand, whatever is done at the places -/
theorem form_stands {d : Rd n → Bool} {y : ℕ → Page n} (h : Goes atRest atRest d y) (p : Fin (n + 1) → Out) (f0 : (y 0).form = rest (twoMovers n) p) (g0 : (y 0).gates = fun _ => ⟨true, false⟩) :
    ∀ t, (y t).form = rest (twoMovers n) p ∧ (y t).gates = fun _ => ⟨true, false⟩ := by
  have g : ∀ ℓ t, (y t).gates ℓ = ⟨true, false⟩ := fun ℓ => (h.gate ℓ).still gate_told _ (by rw [g0]) fun t e => by simp only [e]; simp [cross, atRest]
  have mv : ∀ r j, Turns liftMarks (fun t => ((y t).form r).2 j) fun t => liftStep false false ((y t).form (twoMovers n j r)).1.seen (((y t).form r).2 j) := fun r j => by
    have := h.mover r j; simp only [atRest, g] at this; exact this
  have none : ∀ r t, broughtTo (y t) r = .none := fun r t => together_none fun j => (mover_quiet (mv r j) (by simp only [f0]; rfl) (by simp only [f0]; rfl) t).2
  have R : ∀ r t, ((y t).form r).1 = ringRest (p r) := fun r => (h.ring r).still ring_told _ (by rw [f0]; rfl) fun t e => by simp only [atRest, g, none r t, e]; exact (APFSib.TheMoverDrawn.still _).1
  have L : ∀ r j t, ((y t).form r).2 j = liftRest (p (twoMovers n j r)) := fun r j => (mv r j).still lift_told _ (by rw [f0]; rfl) fun t e => by simp only [R, e]; exact (APFSib.TheMoverDrawn.still _).2.1
  exact fun t => ⟨funext fun r => Prod.ext (R r t) (funext fun j => L r j t), funext fun ℓ => g ℓ t⟩

theorem record1 (o : Rd n) (p : Fin (n + 1) → Out) (B : Finset (Rd n)) : ComesTo atRest atRest (fun o' => decide (o' = o)) (pageRest p B) (pageCrossed o p B) := fun y h h0 => by
  have F := form_stands h p (by rw [h0]; rfl) (by rw [h0]; rfl)
  have c : ∀ o', ∀ᶠ t in atTop, (y t).places o' = (pageCrossed o p B).places o' := fun o' => by
    have pl := h.place o'
    have e1 : ∀ t, ((y t).form o'.1.succ).1.seen = (ringRest (p o'.1.succ)).seen := fun t => by rw [(F t).1]; rfl
    have e2 : ∀ t, ((y t).form 0).1.seen = (ringRest (p 0)).seen := fun t => by rw [(F t).1]; rfl
    simp only [e1, e2] at pl
    by_cases e : o' = o
    · simp only [e, decide_true, if_true, pageCrossed] at pl ⊢
      exact (settles pl l9 cell_told (cellStep o.2 true (ringRest (p o.1.succ)).seen (ringRest (p 0)).seen) cellOf cell_back (fun _ => rfl) 6 _ _ (by simp only [h0]; rfl) (place_cross ..)).2
    · simp only [e, decide_false, if_false, pageCrossed] at pl ⊢
      exact .of_forall (pl.still cell_told _ (by simp only [h0]; rfl) fun t e => by simp only [e]; exact rest_is_still ..)
  exact (eventually_all.2 c).mono fun t e => Page.ext (F t).1 (F t).2 (funext e)

theorem record2 (o : Rd n) (p : Fin (n + 1) → Out) (B : Finset (Rd n)) : ComesTo atRest atRest noLine (pageCrossed o p B) (pageRest p (written o p B)) := fun y h h0 => by
  have F := form_stands h p (by rw [h0]; rfl) (by rw [h0]; rfl)
  have c : ∀ o', ∀ᶠ t in atTop, (y t).places o' = (pageRest p (written o p B)).places o' := fun o' => by
    have pl := h.place o'
    have e1 : ∀ t, ((y t).form o'.1.succ).1.seen = (ringRest (p o'.1.succ)).seen := fun t => by rw [(F t).1]; rfl
    have e2 : ∀ t, ((y t).form 0).1.seen = (ringRest (p 0)).seen := fun t => by rw [(F t).1]; rfl
    simp only [e1, e2, noLine] at pl
    by_cases e : o' = o
    · subst e
      have k : decide (o' ∈ written o' p B) = (decide (o' ∈ B) || seenAs o'.2 (p o'.1.succ) (p 0)) := by
        rw [← dataOf_eq, Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, written]
        split_ifs with h <;> simp [h]
      show ∀ᶠ t in atTop, (y t).places o' = cellRest o'.2 (decide (o' ∈ written o' p B)) (p o'.1.succ) (p 0)
      rw [k]
      exact (settles pl l9 cell_told (cellStep o'.2 false (ringRest (p o'.1.succ)).seen (ringRest (p 0)).seen) cellOf cell_back (fun _ => rfl) 6 _ _ (by simp only [h0]; simp [pageCrossed]) (place_uncross ..)).2
    · have k : decide (o' ∈ written o p B) = decide (o' ∈ B) := by rw [decide_eq_decide, written]; split_ifs <;> simp [e]
      show ∀ᶠ t in atTop, (y t).places o' = cellRest o'.2 (decide (o' ∈ written o p B)) (p o'.1.succ) (p 0)
      rw [k]
      exact .of_forall (pl.still cell_told _ (by simp only [h0]; simp [pageCrossed, e]) fun t e => by simp only [e]; exact rest_is_still ..)
  exact (eventually_all.2 c).mono fun t e => Page.ext (F t).1 (F t).2 (funext e)

theorem page_told (z z' : Page n) (e : ∀ μ, stands μ z = stands μ z') : z = z' :=
  Page.ext (funext fun r => Prod.ext (ring_told _ _ fun i => e (.inl (r, i))) (funext fun j => lift_told _ _ fun i => e (.inr (.inl ((r, j), i))))) (funext fun ℓ => gate_told _ _ fun i => e (.inr (.inr (.inl (ℓ, i)))))
    (funext fun o => cell_told _ _ fun i => e (.inr (.inr (.inr (o, i)))))

/-- redrawing all the marks together, as the page has it, is one of the orders -/
theorem all_together (shut pass : Name (n + 1) 2 → Bool) (d : Rd n → Bool) (z : Page n) : Goes shut pass d fun t => (redrawPage shut pass d)^[t] z :=
  ⟨fun _ _ => true, fun _ T => ⟨T, le_rfl, rfl⟩, fun t μ => by simp only [if_true, Function.iterate_succ_apply']⟩

theorem stands_pageOf (f : Mark n → Bool) (μ : Mark n) : stands μ (pageOf f) = f μ := by
  rcases μ with ⟨r, i⟩ | ⟨⟨r, j⟩, i⟩ | ⟨ℓ, i⟩ | ⟨o, i⟩
  · exact all17 (P := fun i => stands (.inl (r, i)) (pageOf f) = f (.inl (r, i))) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl i
  · exact all19 (P := fun i => stands (.inr (.inl ((r, j), i))) (pageOf f) = f (.inr (.inl ((r, j), i)))) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl i
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl

/-- **every order can be had:** say which marks are redrawn at each moment, and there is just one way the page goes -/
theorem every_order_is_one (shut pass : Name (n + 1) 2 → Bool) (d : Rd n → Bool) (u : Mark n → ℕ → Bool) (z : Page n) :
    ∃! y : ℕ → Page n, y 0 = z ∧ ∀ t μ, stands μ (y (t + 1)) = if u μ t = true then stands μ (redrawPage shut pass d (y t)) else stands μ (y t) := by
  let next : ℕ → Page n → Page n := fun t x => pageOf fun μ => if u μ t = true then stands μ (redrawPage shut pass d x) else stands μ x
  refine ⟨fun t => Nat.rec z (fun t x => next t x) t, ⟨rfl, fun t μ => stands_pageOf _ μ⟩, fun y ⟨y0, ys⟩ => funext fun t => ?_⟩
  induction t with
  | zero => exact y0
  | succ t ih =>
    refine page_told _ _ fun μ => ?_
    rw [ys, ih]
    show _ = stands μ (next t _)
    generalize (Nat.rec z (fun t x => next t x) t : Page n) = x
    exact (stands_pageOf (fun μ => if u μ t = true then stands μ (redrawPage shut pass d x) else stands μ x) μ).symm

/-- where nothing would change, the page stays, whatever the order -/
theorem stays_there {shut pass : Name (n + 1) 2 → Bool} {d : Rd n → Bool} {y : ℕ → Page n} (h : Goes shut pass d y) {T : ℕ} {z : Page n} (e : y T = z) (f : redrawPage shut pass d z = z) : ∀ t ≥ T, y t = z := fun t ht => by
  obtain ⟨u, -, s⟩ := h
  induction t, ht using Nat.le_induction with
  | base => exact e
  | succ t _ ih => exact page_told _ _ fun μ => by have := s t μ; simp only at this; rw [this, ih, f, ite_self]

theorem ComesTo.settles {shut pass : Name (n + 1) 2 → Bool} {d : Rd n → Bool} {z z₁ : Page n} (c : ComesTo shut pass d z z₁) (z' : Page n) : Settles shut pass d z z' ↔ z' = z₁ := by
  constructor
  · rintro ⟨y, T, h, y0, yT, f⟩
    obtain ⟨T', hT⟩ := eventually_atTop.1 (c y h y0)
    exact (stays_there h yT f _ (le_max_left T T')).symm.trans (hT _ (le_max_right T T'))
  · rintro rfl
    have h := all_together shut pass d z
    obtain ⟨T, hT⟩ := eventually_atTop.1 (c _ h rfl)
    refine ⟨_, T, h, rfl, hT T le_rfl, ?_⟩
    have a := hT T le_rfl; have b := hT (T + 1) (by omega)
    simp only [Function.iterate_succ_apply'] at a b
    rw [a] at b; exact b

/-- **the four stages of a line of a ring or of a mover, and where each comes to stand,** whatever the order -/
theorem four_stages (ℓ : Name (n + 1) 2) (p : Fin (n + 1) → Out) (B : Finset (Rd n)) : ∃ z₁ z₂ z₃, ComesTo (only ℓ) atRest noLine (pageRest p B) z₁ ∧ ComesTo (only ℓ) (only ℓ) noLine z₁ z₂ ∧
    ComesTo (only ℓ) atRest noLine z₂ z₃ ∧ ComesTo atRest atRest noLine z₃ (crossLine (.inl ℓ) (pageRest p B)) := by
  rw [a_line_of_a_ring_or_a_mover]
  cases ℓ with
  | inl r =>
    have s1 := own1 r p B; rw [own_form_at_rest] at s1
    cases hh : held B (.inl r) with
    | true =>
      have s4 := own4 r B (ringShut (p r)) p (own_open' _); rw [own_form_at_rest] at s4
      exact ⟨_, _, _, s1, own_kept r p B hh (only (.inl r)) atRest fun k e => ⟨only_other e, rfl⟩, own_kept r p B hh atRest (only (.inl r)) fun k e => ⟨rfl, only_other e⟩, by simpa using s4⟩
    | false =>
      have s4 := own4 r B (ringStopped (p r)) (knocked r p) (by rw [knocked, Function.update_self]; exact own_open _); rw [own_form_at_rest] at s4
      exact ⟨_, _, _, s1, own2 r p B hh, own3 r B hh (knocked r p) (p r) (Function.update_self ..), by rw [if_neg (by simp)]; exact s4⟩
  | inr j =>
    have s1 := mover1 j p B; rw [moved_form_at_rest] at s1
    cases hh : held B (.inr j) with
    | true =>
      have s4 := mover4 j p B (fun r => liftShut (p (twoMovers n j r))) fun r => ⟨(lift_shut_still _).2.1, (lift_shut_still _).2.2.1⟩; rw [moved_form_at_rest] at s4
      exact ⟨_, _, _, s1, mover_kept j p B hh (only (.inr j)) atRest (fun k e => ⟨only_other e, rfl⟩) _, mover_kept j p B hh atRest (only (.inr j)) (fun k e => ⟨rfl, only_other e⟩) _, by simpa using s4⟩
    | false =>
      have s4 := mover4 j (moved j p) B (fun r => liftStopped (moved j p r)) fun r => ⟨(lift_shut_still _).2.2.2.1, (lift_shut_still _).2.2.2.2⟩; rw [moved_form_at_rest] at s4
      exact ⟨_, _, _, s1, mover2 j p B hh, mover3 j B hh (moved j p), by rw [if_neg (by simp)]; exact s4⟩

/-- **The order makes no difference to a line crossed** -/
theorem the_order_makes_no_difference (ℓ : PName n) (z : Page n) (hz : SettledPage z) (z' : Page n) : CrossedSomehow ℓ z z' ↔ z' = crossLine ℓ z := by
  rw [(a_settled_page_is_told z).1 hz]
  cases ℓ with
  | inl ℓ =>
    obtain ⟨z₁, z₂, z₃, c1, c2, c3, c4⟩ := four_stages ℓ (outOf z.form) (book z)
    constructor
    · rintro ⟨w₁, w₂, w₃, h1, h2, h3, h4⟩
      obtain rfl := (c1.settles _).1 h1; obtain rfl := (c2.settles _).1 h2; obtain rfl := (c3.settles _).1 h3
      exact (c4.settles _).1 h4
    · rintro rfl; exact ⟨_, _, _, (c1.settles _).2 rfl, (c2.settles _).2 rfl, (c3.settles _).2 rfl, (c4.settles _).2 rfl⟩
  | inr o =>
    rw [a_records_line]
    have c1 := record1 o (outOf z.form) (book z); have c2 := record2 o (outOf z.form) (book z)
    constructor
    · rintro ⟨w₁, h1, h2⟩
      obtain rfl := (c1.settles _).1 h1; exact (c2.settles _).1 h2
    · rintro rfl; exact ⟨_, (c1.settles _).2 rfl, (c2.settles _).2 rfl⟩

theorem settled_goes_on (ℓ : PName n) (z : Page n) (hz : SettledPage z) : SettledPage (crossLine ℓ z) := by
  rw [(a_settled_page_is_told z).1 hz]
  cases ℓ with
  | inl ℓ => rw [a_line_of_a_ring_or_a_mover]; exact a_page_at_rest_is_settled ..
  | inr o => rw [a_records_line]; exact a_page_at_rest_is_settled ..

/-- **And so with any run of lines, at every number of rings.** From a settled page, whatever the order in each stage, the page ends as it does when all marks are redrawn together. No clock is needed -/
theorem no_clock_is_needed (w : List (PName n)) : ∀ z : Page n, SettledPage z → ∀ z', RunSomehow w z z' ↔ z' = crossLines w z := by
  induction w with
  | nil => exact fun z _ z' => Iff.rfl
  | cons ℓ w ih =>
    intro z hz z'
    have g := settled_goes_on ℓ z hz
    constructor
    · rintro ⟨z₁, h1, h2⟩
      obtain rfl := (the_order_makes_no_difference ℓ z hz _).1 h1; exact (ih _ g _).1 h2
    · intro e; exact ⟨_, (the_order_makes_no_difference ℓ z hz _).2 rfl, (ih _ g _).2 e⟩

end APFSib.AnyOrder
