/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_the_price_ladder_a_difference_only_a_fresh_record_can_read_is_no_difference_at_a_filled_capacity_and_telling_it_apart_takes_one_more
title: The price ladder. A difference only a fresh record can read is no difference at a filled capacity, and
 telling it apart takes one more
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 08:37 and 08:57 (the thesis, in TeX). Seeker 271 (Closet df9a227).
status: theorems on supplied definitions: Word, WordFrom, Executes, Cont (APFPaper1.Continuation); the definition
 and theorem files of Closet 9063091 copied byte for byte; and this packet's SameProfile and toy world. Research
 under record 196; no count change.
statement: in words. In the master's setting of words, records counted one unit each:
 1. Take two histories that keep the same records, filling the capacity, and that no continuation keeping only
    records already kept can tell apart. Then no continuation at all tells them apart: they have one profile. A
    difference only a fresh record could read is no difference at a filled capacity.
 2. The ladder's upper rungs. At the capacity their records fill, such histories have one profile. With one unit
    more, a probe that keeps one fresh record, runs after the one and not after the other, tells them apart.
 3. The three rungs in a toy world. Two histories that merge keep three records and have one profile at
    capacity three. Carrying their difference past the merge takes a fourth record, which capacity three does
    not hold. Carried, the two end in different states and still have one profile at capacity four. A probe
    with a fifth record tells them apart at capacity five.
note: What it shows. The price of a distinction past a merge, in the general setting: one unit to carry it (that
 the carry keeps a fresh record is the world's, as on Seeker 271's trial), and one more to read it, because a
 reading that tells two ends apart keeps a record (B06). Below the second rung the carried difference is no
 difference: by B01 read through call 7, the two are one object at that capacity.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_OneProfileForTwoHistoriesAndAToyWorldWithAMergeACarryAndAProbe
import Theorems.Thm_APFSib_completeness_at_capacity_nothing_after_one_end_tells_two_histories_apart_and_at_a_filled_capacity_no_record_of_the_difference_can_be_kept

set_option autoImplicit false

namespace APFSib.PriceLadder

open APFPaper1.Continuation APFSib.CompletenessAtCapacity

variable {Context : Type} {Frag : Context → Context → Type} {Raw : Context → Type} {Rec : Context → Type}
  [∀ g, DecidableEq (Rec g)]

/-- 1. A difference only a fresh record can read is no difference at a filled capacity. -/
theorem a_difference_only_a_fresh_record_can_read_is_no_difference_at_a_filled_capacity
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → Finset (Rec g)) (cap : Context → NNReal)
    {g : Context} (x0 : Raw g) (a b : Word Frag g g)
    (hrec : resource g ⟨g, a⟩ = resource g ⟨g, b⟩)
    (happ : ∀ (w : Word Frag g g) (k : Context) (u : Word Frag g k),
      resource g ⟨k, w.append u⟩ = resource g ⟨g, w⟩ ∪ resource g ⟨k, u⟩)
    (hfull : Full g (resource g ⟨g, a⟩) (cap g))
    (hread : ∀ (k : Context) (u : Word Frag g k), resource g ⟨k, u⟩ ⊆ resource g ⟨g, a⟩ →
      ((∃ z, Executes step (a.append u) x0 z) ↔ (∃ z, Executes step (b.append u) x0 z))) :
    SameProfile step resource cap x0 a b := by
  intro k u
  by_cases hsub : resource g ⟨k, u⟩ ⊆ resource g ⟨g, a⟩
  · have ha : resource g ⟨k, a.append u⟩ = resource g ⟨g, a⟩ := by
      rw [happ a k u]
      exact Finset.union_eq_left.mpr hsub
    have hb : resource g ⟨k, b.append u⟩ = resource g ⟨g, a⟩ := by
      rw [happ b k u, ← hrec]
      exact Finset.union_eq_left.mpr hsub
    unfold Cont
    rw [ha, hb]
    constructor
    · rintro ⟨⟨y, hy⟩, hc⟩
      obtain ⟨z, hz⟩ := (hread k u hsub).mp ⟨y, hy⟩
      exact ⟨⟨z, hz⟩, hc⟩
    · rintro ⟨⟨y, hy⟩, hc⟩
      obtain ⟨z, hz⟩ := (hread k u hsub).mpr ⟨y, hy⟩
      exact ⟨⟨z, hz⟩, hc⟩
  · obtain ⟨r, hr, hfresh⟩ := Finset.not_subset.mp hsub
    have hna := at_a_filled_capacity_no_continuation_that_keeps_a_fresh_record_is_in_the_class step resource
      cap x0 a happ hfull k u r hr hfresh
    have hfullb : Full g (resource g ⟨g, b⟩) (cap g) := hrec ▸ hfull
    have hfreshb : r ∉ resource g ⟨g, b⟩ := hrec ▸ hfresh
    have hnb := at_a_filled_capacity_no_continuation_that_keeps_a_fresh_record_is_in_the_class step resource
      cap x0 b happ hfullb k u r hr hfreshb
    exact ⟨fun h => absurd h hna, fun h => absurd h hnb⟩

/-- 2. The upper rungs: one profile at the capacity the records fill; told apart with one unit more. -/
theorem one_profile_at_the_filled_capacity_and_told_apart_with_one_unit_more
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → Finset (Rec g)) (cap cap' : Context → NNReal)
    {g : Context} (x0 : Raw g) (a b : Word Frag g g)
    (hrec : resource g ⟨g, a⟩ = resource g ⟨g, b⟩)
    (happ : ∀ (w : Word Frag g g) (k : Context) (u : Word Frag g k),
      resource g ⟨k, w.append u⟩ = resource g ⟨g, w⟩ ∪ resource g ⟨k, u⟩)
    (hfull : Full g (resource g ⟨g, a⟩) (cap g))
    (hread : ∀ (k : Context) (u : Word Frag g k), resource g ⟨k, u⟩ ⊆ resource g ⟨g, a⟩ →
      ((∃ z, Executes step (a.append u) x0 z) ↔ (∃ z, Executes step (b.append u) x0 z)))
    (hcap' : cardCal g (resource g ⟨g, a⟩) + 1 ≤ cap' g)
    (p : Word Frag g g) (r : Rec g) (hp : resource g ⟨g, p⟩ = {r}) (hr : r ∉ resource g ⟨g, a⟩)
    (hpa : ∃ z, Executes step (a.append p) x0 z) (hpb : ¬ ∃ z, Executes step (b.append p) x0 z) :
    SameProfile step resource cap x0 a b ∧ ¬ SameProfile step resource cap' x0 a b := by
  refine ⟨a_difference_only_a_fresh_record_can_read_is_no_difference_at_a_filled_capacity step resource cap
    x0 a b hrec happ hfull hread, fun hsame => ?_⟩
  have hin : Cont step resource (fun g s => cardCal g s) cap' g x0 ⟨g, a.append p⟩ := by
    refine ⟨hpa, ?_⟩
    show cardCal g (resource g ⟨g, a.append p⟩) ≤ cap' g
    rw [happ a g p, hp, Finset.union_comm, ← Finset.insert_eq]
    exact (with_one_unit_to_spare_one_fresh_record_fits _ r hr _ hcap').1
  exact hpb ((hsame g p).mp hin).1

/-- What a word of the toy world keeps, after another word. -/
theorem ladderRes_append {g h k : Unit} (w : Word (fun (_ _ : Unit) => Fin 6) g h)
    (u : Word (fun (_ _ : Unit) => Fin 6) h k) : ladderRes (w.append u) = ladderRes w ∪ ladderRes u := by
  induction w with
  | nil => simp [Word.append, ladderRes]
  | cons f w ih => simp [Word.append, ladderRes, ih, Finset.union_assoc]

/-- From state 6 or state 7, a word keeping no fresh record runs from the one exactly when from the other. -/
theorem from_six_and_seven_no_word_without_the_probe_tells_apart {k : Unit}
    (u : Word (fun (_ _ : Unit) => Fin 6) () k) (hsub : ladderRes u ⊆ {0, 1, 2, 3}) :
    (∃ z, Executes ladderStep u (6 : Fin 8) z) ↔ (∃ z, Executes ladderStep u (7 : Fin 8) z) := by
  cases u with
  | nil => exact ⟨fun _ => ⟨7, rfl⟩, fun _ => ⟨6, rfl⟩⟩
  | cons f w =>
    constructor
    · rintro ⟨z, y, hstep, -⟩
      simp [ladderStep] at hstep
      obtain ⟨rfl, -⟩ := hstep
      simp only [ladderRes] at hsub
      have h4 : (4 : Fin 5) ∈ ladderKeep 5 ∪ ladderRes w := Finset.mem_union_left _ (by decide)
      exact absurd (hsub h4) (by decide)
    · rintro ⟨z, y, hstep, -⟩
      simp [ladderStep] at hstep

/-- 3. The three rungs in a toy world. -/
theorem in_a_toy_world_the_three_rungs :
    SameProfile ladderStep ladderResource (fun _ => 3) (0 : Fin 8) (ladderWord [0, 2]) (ladderWord [1, 2]) ∧
      ¬ Cont ladderStep ladderResource (fun g s => cardCal (Rec := fun _ : Unit => Fin 5) g s) (fun _ => 3) ()
        (0 : Fin 8) ⟨(), ladderWord [0, 3, 4]⟩ ∧
      (∀ y, Executes ladderStep (ladderWord [0, 3, 4]) (0 : Fin 8) y ↔ y = 6) ∧
      (∀ y, Executes ladderStep (ladderWord [1, 3, 4]) (0 : Fin 8) y ↔ y = 7) ∧
      SameProfile ladderStep ladderResource (fun _ => 4) (0 : Fin 8) (ladderWord [0, 3, 4])
        (ladderWord [1, 3, 4]) ∧
      ¬ SameProfile ladderStep ladderResource (fun _ => 5) (0 : Fin 8) (ladderWord [0, 3, 4])
        (ladderWord [1, 3, 4]) := by
  have happ : ∀ (w : Word (fun (_ _ : Unit) => Fin 6) () ()) (k : Unit) (u : Word (fun (_ _ : Unit) => Fin 6) () k),
      ladderResource () ⟨k, w.append u⟩ = ladderResource () ⟨(), w⟩ ∪ ladderResource () ⟨k, u⟩ := by
    intro w k u
    exact ladderRes_append w u
  have ha' : ∀ y, Executes ladderStep (ladderWord [0, 3, 4]) (0 : Fin 8) y ↔ y = 6 := by
    intro y
    simp [ladderWord, Executes, ladderStep]
  have hb' : ∀ y, Executes ladderStep (ladderWord [1, 3, 4]) (0 : Fin 8) y ↔ y = 7 := by
    intro y
    simp [ladderWord, Executes, ladderStep]
  have hres' : ladderResource () ⟨(), ladderWord [0, 3, 4]⟩ = {0, 1, 2, 3} := by decide
  have hrec' : ladderResource () ⟨(), ladderWord [0, 3, 4]⟩ = ladderResource () ⟨(), ladderWord [1, 3, 4]⟩ := by
    decide
  have hread' : ∀ (k : Unit) (u : Word (fun (_ _ : Unit) => Fin 6) () k),
      ladderResource () ⟨k, u⟩ ⊆ ladderResource () ⟨(), ladderWord [0, 3, 4]⟩ →
        ((∃ z, Executes ladderStep ((ladderWord [0, 3, 4]).append u) (0 : Fin 8) z) ↔
          (∃ z, Executes ladderStep ((ladderWord [1, 3, 4]).append u) (0 : Fin 8) z)) := by
    intro k u hsub
    rw [hres'] at hsub
    have key := from_six_and_seven_no_word_without_the_probe_tells_apart u hsub
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨y, hy, hu⟩ := (executes_append ladderStep _ u _ z).mp hz
      rw [ha'] at hy
      subst hy
      obtain ⟨z', hz'⟩ := key.mp ⟨z, hu⟩
      exact ⟨z', (executes_append ladderStep _ u _ z').mpr ⟨7, (hb' 7).mpr rfl, hz'⟩⟩
    · rintro ⟨z, hz⟩
      obtain ⟨y, hy, hu⟩ := (executes_append ladderStep _ u _ z).mp hz
      rw [hb'] at hy
      subst hy
      obtain ⟨z', hz'⟩ := key.mpr ⟨z, hu⟩
      exact ⟨z', (executes_append ladderStep _ u _ z').mpr ⟨6, (ha' 6).mpr rfl, hz'⟩⟩
  have hfull4 : Full (Rec := fun _ : Unit => Fin 5) () (ladderResource () ⟨(), ladderWord [0, 3, 4]⟩) 4 := by
    rw [hres']
    simp [Full, cardCal]
  refine ⟨?_, ?_, ha', hb', ?_, ?_⟩
  · -- rung 0: the merged pair
    intro k u
    have hend : SameEnd ladderStep (ladderWord [0, 2]) (ladderWord [1, 2]) (0 : Fin 8) := by
      intro y
      simp [ladderWord, Executes, ladderStep]
    have hrec : ladderResource () ⟨(), ladderWord [0, 2]⟩ = ladderResource () ⟨(), ladderWord [1, 2]⟩ := by
      decide
    exact (after_one_end_and_one_record_set_no_continuation_tells_two_histories_apart ladderStep
      ladderResource (fun _ => 3) (0 : Fin 8) (ladderWord [0, 2]) (ladderWord [1, 2]) hend hrec happ k u).2.2.1
  · -- carrying needs a fourth unit
    rintro ⟨-, hc⟩
    simp [cardCal, ladderResource, ladderRes, ladderWord, ladderKeep] at hc
    norm_num at hc
  · -- rung 1: carried, and one object at four
    exact a_difference_only_a_fresh_record_can_read_is_no_difference_at_a_filled_capacity ladderStep
      ladderResource (fun _ => 4) (0 : Fin 8) (ladderWord [0, 3, 4]) (ladderWord [1, 3, 4]) hrec' happ hfull4
      hread'
  · -- rung 2: told apart at five, by the probe
    have hcap : cardCal (Rec := fun _ : Unit => Fin 5) ()
        (ladderResource () ⟨(), ladderWord [0, 3, 4]⟩) + 1 ≤ (fun _ : Unit => (5 : NNReal)) () := by
      rw [hres']
      simp [cardCal]
      norm_num
    have hp : ladderResource () ⟨(), ladderWord [5]⟩ = {4} := by decide
    have hr : (4 : Fin 5) ∉ ladderResource () ⟨(), ladderWord [0, 3, 4]⟩ := by
      rw [hres']
      decide
    have hpa : ∃ z, Executes ladderStep ((ladderWord [0, 3, 4]).append (ladderWord [5])) (0 : Fin 8) z := by
      refine ⟨6, ?_⟩
      simp [ladderWord, Word.append, Executes, ladderStep]
    have hpb : ¬ ∃ z, Executes ladderStep ((ladderWord [1, 3, 4]).append (ladderWord [5])) (0 : Fin 8) z := by
      rintro ⟨z, hz⟩
      simp [ladderWord, Word.append, Executes, ladderStep] at hz
    exact (one_profile_at_the_filled_capacity_and_told_apart_with_one_unit_more ladderStep ladderResource
      (fun _ => 4) (fun _ => 5) (0 : Fin 8) (ladderWord [0, 3, 4]) (ladderWord [1, 3, 4]) hrec' happ hfull4
      hread' hcap (ladderWord [5]) 4 hp hr hpa hpb).2

end APFSib.PriceLadder
