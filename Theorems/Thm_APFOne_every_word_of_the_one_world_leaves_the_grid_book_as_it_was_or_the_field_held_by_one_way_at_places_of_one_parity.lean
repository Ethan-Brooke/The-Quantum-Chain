/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 344, 2026-12-02; not gated, not reviewed)
name: APFOne_every_word_of_the_one_world_leaves_the_grid_book_as_it_was_or_the_field_held_by_one_way_at_places_of_one_parity
title: Every word of the one world leaves the grid book as it was, or the field held by one way at places of
 one parity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-02 14:04 Pacific: "Proceed". The one world's fragments and what
 each makes of a state (APFOne.act, APFPaper6.TiedGrid.act): a reading leaves the state alone; a making by a
 way keeps the field at that way's one place (madeFirstF, madeSecondF); a making of the pair keeps it at one
 pair of places (madePairF); a tick moves every part one place along its axis (MarkGrid.tickField reads only
 the places behind and ahead); the coupled step turns each joint in place (turnField); a fragment of the marks
 leaves the grid alone. The definitions file of this pass.
status: PROVED, from the files named, with no hypothesis beyond the statements'.
statement: in words.
 1. (tickFirst_first, tickFirst_second, tickSecond_second, tickSecond_first) A tick of either way keeps a field
    held by either way at one parity so held; on its own way the parity turns over.
 2. (oneWay_turn) So does the coupled step's turn.
 3. (oneWay_madeF, oneWay_madePairF) Whatever the field before, what a making leaves is held by one way at one
    parity: by the making way, or, for the pair, by both.
 4. (frag_book_or_oneWay, frag_keeps_oneWay) Every fragment of the one world leaves the grid book as it was
    and keeps a field so held, or leaves the field so held.
 5. (word_keeps_oneWay) Along every word, a field so held stays so held.
 6. (word_book_or_oneWay) Along every word from x to y: y's grid book is x's, or y's field is held by one way
    at places of one parity.
note: What it shows. A making of the one world pins one way's place; every later tick moves that place one
 step, all its parts alike; nothing in the world brings back a field whose parts sit at places of both
 parities for both ways. So once a word has made a record, its field is held by one way at one parity for
 good. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_AFieldHeldByOneWayAtPlacesOfOneParity

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

namespace APFOne.OneParity

private theorem tickField_zero (k : Fin 3) (ψ : V3 → Num4) (p : V3)
    (hb : ψ (MarkGrid.behind k p) = ⟨0,0,0,0⟩) (ha : ψ (MarkGrid.ahead k p) = ⟨0,0,0,0⟩) :
    MarkGrid.tickField k ψ p = ⟨0,0,0,0⟩ := by
  simp [MarkGrid.tickField, hb, ha, MarkWorld.relay]

private theorem sum_behind (k : Fin 3) (p : V3) :
    (MarkGrid.behind k p).x + (MarkGrid.behind k p).y + (MarkGrid.behind k p).z = p.x + p.y + p.z - 1 := by
  fin_cases k <;> simp [MarkGrid.behind] <;> ring

private theorem sum_ahead (k : Fin 3) (p : V3) :
    (MarkGrid.ahead k p).x + (MarkGrid.ahead k p).y + (MarkGrid.ahead k p).z = p.x + p.y + p.z + 1 := by
  fin_cases k <;> simp [MarkGrid.ahead] <;> ring

private theorem swap_zero_iff (J : TwoWays.Joint2) : swapJ J = zeroJ ↔ J = zeroJ := by
  rcases J with ⟨⟨a,b,c,d⟩,⟨e,f,g,h⟩⟩
  simp [swapJ, zeroJ]
  constructor <;> intro hh <;> simp_all

private theorem tickFirst_src (k : Fin 3) (F : JField) (p q : V3) (h : tickFirst k F p q ≠ zeroJ) :
    F (MarkGrid.behind k p) q ≠ zeroJ ∨ F (MarkGrid.ahead k p) q ≠ zeroJ := by
  by_contra hh
  push Not at hh
  apply h
  obtain ⟨hb, ha⟩ := hh
  have hb' := (swap_zero_iff _).2 hb
  have ha' := (swap_zero_iff _).2 ha
  simp only [tickFirst]
  rw [swap_zero_iff]
  simp only [zeroJ, swapJ] at hb' ha' ⊢
  rw [Prod.mk.injEq] at hb' ha'
  rw [Prod.mk.injEq]
  exact ⟨tickField_zero _ _ _ hb'.1 ha'.1, tickField_zero _ _ _ hb'.2 ha'.2⟩


private theorem tickSecond_src (k : Fin 3) (F : JField) (p q : V3) (h : tickSecond k F p q ≠ zeroJ) :
    F p (MarkGrid.behind k q) ≠ zeroJ ∨ F p (MarkGrid.ahead k q) ≠ zeroJ := by
  by_contra hh
  push Not at hh
  apply h
  obtain ⟨hb, ha⟩ := hh
  simp only [zeroJ] at hb ha ⊢
  rw [Prod.mk.injEq] at hb ha
  simp only [tickSecond, Prod.mk.injEq]
  exact ⟨tickField_zero _ _ _ hb.1 ha.1, tickField_zero _ _ _ hb.2 ha.2⟩

private theorem turn_src (F : JField) (p q : V3) (h : APFOne.turnField F p q ≠ zeroJ) : F p q ≠ zeroJ := by
  intro hz
  apply h
  simp [APFOne.turnField, APFOne.turnJ, hz, zeroJ, turnInPlace, qmul]

private theorem even_shift (s b : ℤ) (h : Even (s + b)) (d : ℤ) (hd : d = 1 ∨ d = -1) : Even ((s + d) + (b + 1)) := by
  rcases hd with rfl | rfl
  · have : (s + 1) + (b + 1) = (s + b) + 2 := by ring
    rw [this]; exact h.add (by decide)
  · have : (s + -1) + (b + 1) = s + b := by ring
    rw [this]; exact h

theorem tickFirst_first (k : Fin 3) (F : JField) (hF : OneFirst F) : OneFirst (tickFirst k F) := by
  obtain ⟨b, hb⟩ := hF
  refine ⟨b + 1, fun p q h => ?_⟩
  rcases tickFirst_src k F p q h with h1 | h1
  · have e := hb _ _ h1; rw [sum_behind] at e
    have := even_shift _ _ e 1 (Or.inl rfl); simpa using this
  · have e := hb _ _ h1; rw [sum_ahead] at e
    have := even_shift _ _ e (-1) (Or.inr rfl); simpa using this

theorem tickFirst_second (k : Fin 3) (F : JField) (hF : OneSecond F) : OneSecond (tickFirst k F) := by
  obtain ⟨b, hb⟩ := hF
  refine ⟨b, fun p q h => ?_⟩
  rcases tickFirst_src k F p q h with h1 | h1
  · exact hb _ _ h1
  · exact hb _ _ h1

theorem tickSecond_second (k : Fin 3) (F : JField) (hF : OneSecond F) : OneSecond (tickSecond k F) := by
  obtain ⟨b, hb⟩ := hF
  refine ⟨b + 1, fun p q h => ?_⟩
  rcases tickSecond_src k F p q h with h1 | h1
  · have e := hb _ _ h1; rw [sum_behind] at e
    have := even_shift _ _ e 1 (Or.inl rfl); simpa using this
  · have e := hb _ _ h1; rw [sum_ahead] at e
    have := even_shift _ _ e (-1) (Or.inr rfl); simpa using this

theorem tickSecond_first (k : Fin 3) (F : JField) (hF : OneFirst F) : OneFirst (tickSecond k F) := by
  obtain ⟨b, hb⟩ := hF
  refine ⟨b, fun p q h => ?_⟩
  rcases tickSecond_src k F p q h with h1 | h1
  · exact hb _ _ h1
  · exact hb _ _ h1

theorem oneWay_tickFirst (k : Fin 3) (F : JField) (h : OneWay F) : OneWay (tickFirst k F) :=
  h.imp (tickFirst_first k F) (tickFirst_second k F)

theorem oneWay_tickSecond (k : Fin 3) (F : JField) (h : OneWay F) : OneWay (tickSecond k F) :=
  h.imp (tickSecond_first k F) (tickSecond_second k F)

theorem oneWay_turn (F : JField) (h : OneWay F) : OneWay (APFOne.turnField F) := by
  rcases h with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact Or.inl ⟨b, fun p q hh => hb p q (turn_src F p q hh)⟩
  · exact Or.inr ⟨b, fun p q hh => hb p q (turn_src F p q hh)⟩

private theorem even_double (s : ℤ) : Even (s + s) := ⟨s, rfl⟩

theorem oneWay_madeF (w : Bool) (p : V3) (s : Bool) (F : JField) : OneWay (madeF w p s F) := by
  cases w
  · refine Or.inr ⟨p.x + p.y + p.z, fun p' q h => ?_⟩
    simp only [madeF, madeSecondF] at h
    split_ifs at h with hq
    · subst hq; exact even_double _
    · exact absurd rfl h
  · refine Or.inl ⟨p.x + p.y + p.z, fun p' q h => ?_⟩
    simp only [madeF, madeFirstF] at h
    split_ifs at h with hp
    · subst hp; exact even_double _
    · exact absurd rfl h

theorem oneWay_madePairF (p : V3) (u : Bool) (F : JField) : OneWay (madePairF p u F) := by
  refine Or.inl ⟨p.x + p.y + p.z, fun p' q h => ?_⟩
  simp only [madePairF, onlyAtJ] at h
  split_ifs at h with hp
  · rw [hp.1]; exact even_double _
  · exact absurd rfl h

/-- Every fragment of the one world either leaves the grid book as it was or leaves a field held
by one way at places of one parity; and a field so held stays so. -/
theorem frag_book_or_oneWay {g h : APFOne.Ctx} (f : APFOne.Fr g h) (x : APFOne.St g) :
    ((APFOne.act f x).1.1 = x.1.1 ∧ (OneWay x.1.2 → OneWay (APFOne.act f x).1.2)) ∨
      OneWay (APFOne.act f x).1.2 := by
  cases f with
  | grid b f =>
    cases f with
    | rd w p s => exact Or.inl ⟨rfl, id⟩
    | rdPair p u => exact Or.inl ⟨rfl, id⟩
    | mk w p s => exact Or.inr (oneWay_madeF w p s _)
    | mkPair p u => exact Or.inr (oneWay_madePairF p u _)
    | tick1 => exact Or.inl ⟨rfl, oneWay_tickFirst _ _⟩
    | tick2 => exact Or.inl ⟨rfl, oneWay_tickSecond _ _⟩
  | marks a f => exact Or.inl ⟨rfl, id⟩
  | knockBoth a => exact Or.inl ⟨rfl, oneWay_turn _⟩

theorem frag_keeps_oneWay {g h : APFOne.Ctx} (f : APFOne.Fr g h) (x : APFOne.St g) (hx : OneWay x.1.2) :
    OneWay (APFOne.act f x).1.2 := by
  rcases frag_book_or_oneWay f x with ⟨_, k⟩ | k
  · exact k hx
  · exact k

theorem word_keeps_oneWay {g h : APFOne.Ctx} (w : Word APFOne.Fr g h) (x : APFOne.St g) (y : APFOne.St h)
    (go : Executes APFOne.step w x y) (hx : OneWay x.1.2) : OneWay y.1.2 := by
  induction w with
  | nil => cases go; exact hx
  | cons f tail ih =>
    obtain ⟨z, ⟨_, rfl⟩, rest⟩ := go
    exact ih _ _ rest (frag_keeps_oneWay f x hx)

/-- **Along a word: the grid book is as it was, or the field is held by one way at one parity.** -/
theorem word_book_or_oneWay {g h : APFOne.Ctx} (w : Word APFOne.Fr g h) (x : APFOne.St g) (y : APFOne.St h)
    (go : Executes APFOne.step w x y) : y.1.1 = x.1.1 ∨ OneWay y.1.2 := by
  induction w with
  | nil => cases go; exact Or.inl rfl
  | cons f tail ih =>
    obtain ⟨z, ⟨_, rfl⟩, rest⟩ := go
    rcases frag_book_or_oneWay f x with ⟨hb, _⟩ | k
    · rcases ih _ _ rest with e | o
      · exact Or.inl (e.trans hb)
      · exact Or.inr o
    · exact Or.inr (word_keeps_oneWay tail _ y rest k)

end APFOne.OneParity
