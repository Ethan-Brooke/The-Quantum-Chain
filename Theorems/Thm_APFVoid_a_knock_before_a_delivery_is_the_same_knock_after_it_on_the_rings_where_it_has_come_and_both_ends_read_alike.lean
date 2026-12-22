/-
name: APFVoid_a_knock_before_a_delivery_is_the_same_knock_after_it_on_the_rings_where_it_has_come_and_both_ends_read_alike
title: A knock before a delivery is the same knock after it on the rings where it has come, and both ends read alike
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, a knock carried through a delivery on held rings, Closet 7fda253ba, void/knock-through-delivery, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 On held rings made of anything, for any word of holds and draws.
 1. throughHold: a knock of a set of rings, then a hold, is the hold and then a knock of the rings that set has gone to.
 2. throughWord: so for a whole word. The outputs differ by the carried knock and the book is the same.
 3. staysValid: a room whose drawn readings are marked stays so along any run.
 4. runLate: if the word runs with the knock and without it, the carried knock can be done after it, and the two ends show the same.
note: Where a member's rings go is read from the word itself. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_AKnockOfASetOfRingsWhereAWordCarriesItAndARoomWhoseDrawnReadingsAreMarked
import Theorems.Thm_APFVoid_no_word_of_holds_and_draws_deletes_an_opposite_pair_held_on_open_rings_since_after_every_common_word_one_more_paid_draw_tells_the_pairs_apart
import Definitions.Def_APFVoid_TwoRoomsThatAgreeOnOneRingAndDifferOnAnotherAndTheTwoOppositePairsBesideOneMember

set_option autoImplicit false

namespace Astra.DeliveredKnock

open APFPaper1.Continuation APFSib.MobiusOccupant.ContextHoldReach

open APFBuilder.K1OnHeldRings APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

private theorem atRing {n : ℕ} (h : Hold n) (z : Outs n) (i : Fin n) :
    bits (h.act z) i = move (h.b i) (h.c i) (bits z (h.σ i)) := by
  cases b : h.b i <;> cases c : h.c i <;> simp [bits,Hold.act,mono,move,b,c]

private theorem commuteBits (b c t : Bool) (v : Bool × Bool) :
    move b c (move t t v) = move t t (move b c v) := by
  revert b c t v; decide

theorem throughHold {n : ℕ} (S : Fin n → Bool) (h : Hold n) (z : Outs n) :
    h.act ((knock S).act z) = (knock (fun i => S (h.σ i))).act (h.act z) := by
  have atEach (i : Fin n) : bits (h.act ((knock S).act z)) i =
      bits ((knock (fun j => S (h.σ j))).act (h.act z)) i := by
    simp only [atRing,knock,Equiv.Perm.one_apply]
    exact commuteBits _ _ _ _
  funext ⟨i,d⟩
  cases d
  · exact congrArg Prod.fst (atEach i)
  · exact congrArg Prod.snd (atEach i)

theorem throughWord (m : Made) {g h : ℕ} (w : Word Fr g h) (S : Fin (g+1) → Bool)
    {x y : StM m g} {a b : StM m h}
    (ex : Executes (stepM m) w x a) (ey : Executes (stepM m) w y b)
    (start : m.outs g y.1 = (knock S).act (m.outs g x.1)) (book : y.2 = x.2) :
    m.outs h b.1 = (knock (carried w S)).act (m.outs h a.1) ∧ b.2 = a.2 := by
  induction w with
  | nil => cases ex; cases ey; exact ⟨start,book⟩
  | cons f tail ih =>
    obtain ⟨x',hx,tx⟩ := ex
    obtain ⟨y',hy,ty⟩ := ey
    cases f with
    | hold t =>
      obtain ⟨rfl,_⟩ := hx
      obtain ⟨rfl,_⟩ := hy
      apply ih (fun j => S (t.σ j)) tx ty _ book
      simp only [m.acts,start,throughHold]
    | draw i =>
      obtain ⟨rfl,_⟩ := hx
      obtain ⟨rfl,_⟩ := hy
      exact ih S tx ty start (congrArg (insert i) book)

theorem staysValid (m : Made) {g h : ℕ} (w : Word Fr g h) {x : StM m g} {y : StM m h}
    (ex : Executes (stepM m) w x y) (v : valid m x) : valid m y := by
  induction w with
  | nil => cases ex; exact v
  | cons f tail ih =>
    obtain ⟨z,one,more⟩ := ex
    apply ih more
    cases f with
    | hold t =>
      obtain ⟨rfl,kept⟩ := one
      exact fun i hi => (kept i hi).trans (v i hi)
    | draw j =>
      obtain ⟨rfl,hit⟩ := one
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact hit
      · exact v i hi

/-- The delivered knock is itself admitted. It preserves the retained book and
    reproduces the early history's outputs on any realization of the rings. -/
theorem runLate (m : Made) {g h : ℕ} (w : Word Fr g h) (S : Fin (g+1) → Bool)
    {x y : StM m g} {a b : StM m h}
    (early : Executes (stepM m) (localStep S) x y)
    (base : Executes (stepM m) w x a) (acted : Executes (stepM m) w y b)
    (v : valid m x) :
    ∃ z, Executes (stepM m) (localStep (carried w S)) a z ∧ seen m z = seen m b := by
  have vy := staysValid m (localStep S) early v
  obtain ⟨mid,hs,tail⟩ := early
  obtain ⟨rfl,_⟩ := hs
  cases tail
  obtain ⟨out,book⟩ := throughWord m w S base acted (m.acts _ _ _) rfl
  have vb := staysValid m w acted vy
  have va := staysValid m w base v
  let k := knock (carried w S)
  let z : StM m h := (m.act h k a.1,a.2)
  have zb : m.outs h z.1 = m.outs h b.1 := (m.acts _ _ _).trans out.symm
  refine ⟨z,⟨z,⟨rfl,?_⟩,rfl⟩,Prod.ext zb book.symm⟩
  intro i hi
  rw [zb]
  exact (vb i (book ▸ hi)).trans (va i hi).symm

end Astra.DeliveredKnock
