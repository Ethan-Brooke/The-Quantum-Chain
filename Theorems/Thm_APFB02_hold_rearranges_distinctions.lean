/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFB02_hold_rearranges_distinctions
title: If nothing is drawn by a map of a region's states and B02's second sentence still holds after it, the map rearranges the region's distinctions, keeps the relation between every two records, and erases nothing
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
ruling: the author, 2026-11-14 11:33 HST, "They are correct", on NothingDrawn and StillHeldAfter as readings of a
 hold (RULING_hold_readings_2026-11-14). From that time both are ADOPTED READINGS. They remain hypotheses of
 the Lean theorems that use them, and FOUNDATION_INPUTS is unchanged. Where this header says they are put to
 the author, that was their standing before the ruling.
source: FOUNDATION_INPUTS.json revision 2026-11-14.1, declared input B02, second sentence
 (APFB02.EveryCombinationHeld). Paper 1 Supplement v9.28:2168-2180 (filters and coarse-grainings; the pull-back
 of a distinction). Def_APFB02_HoldOnDistinctions (NothingDrawn, StillHeldAfter). Def_APFB02_ToldApart (a named
 clause, not an input). The author's hold sentence of 2026-11-13 15:43 HST.
consumes_inputs: B02's second sentence, in two places, both as hypotheses: said of the region
 (EveryCombinationHeld, AllSidesHeld) and said of the states the map leads to (StillHeldAfter). The second use
 is a READING: that the region after the map is a context of B02 with the same distinctions. It is not derived.
named_hypotheses: NothingDrawn (this seat's typed reading of "aren't drawn"; put to the author);
 StillHeldAfter (the reading above; put to the author); ToldApart in hold_erases_nothing only (a named clause
 on the author's statement of 2026-11-14 03:12 HST).
statement: (source_injective_of_still_held) if each distinction read after the map is a distinction read
 before, on some side, and every combination of sides is still held after the map, then no two distinctions
 read after it are the same distinction read before. (rearranged_of_nothing_drawn) with finitely many
 distinctions the map therefore rearranges them: there is a one-to-one correspondence sigma of the distinctions
 and a choice f of sides with: d read after = sigma d read before, turned over where f says.
 (hold_keeps_every_relation) the overlap of the records of any two states is the same after the map as before.
 (hold_erases_nothing) if moreover distinctions respect continuation profiles and tell states apart, two states
 with the same profile after the map had the same profile before. (still_held_after_of_rearranged,
 still_held_after_of_onto) conversely a rearrangement, or any map onto the states, keeps B02's second sentence
 true after it. (nothing_drawn_of_keeps_relations, keeps_every_relation_iff) where every combination of sides
 of the whole region is held, a map keeps the relation between every two records exactly when nothing is drawn
 by it and B02's second sentence still holds after it.
reading: the hold sentence "a hold keeps the relation between any two records it moves" (III of pass 35) is not
 a separate sentence once B02 has its second sentence. It is equivalent to two conditions, each closer to
 things already said: nothing is drawn, and the input B02 is still true of the region afterwards. "Aren't
 erased" and "just rearranged" then follow; they are not assumed.
not_claimed: that an admitted hold draws nothing; that the region after a hold is a context of B02 with the
 same distinctions; either from the eight declared forms (see Thm_APFPaper5_Worlds_holds_on_four_states for
 worlds in which each fails). That anything moves. Anything continuous.
-/
import Definitions.Def_APFB02_HoldOnDistinctions
import Definitions.Def_APFB02_ToldApart
import Theorems.Thm_APFPaper5_K1_keeps_relations_iff_rearranged
import Mathlib.Data.Finset.Image

set_option autoImplicit false
namespace APFB02

open APFPaper5.K1

theorem source_injective_of_still_held {X D : Type*} (reads : D → X → Bool) (h : X → X)
    (sigma : D → D) (f : D → Bool)
    (hread : ∀ (d : D) (x : X), reads d (h x) = xor (f d) (reads (sigma d) x))
    (hafter : StillHeldAfter reads h) : Function.Injective sigma := by
  classical
  intro d d' hdd
  by_contra hne
  obtain ⟨x, hx⟩ := hafter {d, d'} (fun e => if e = d then !(xor (f d) (f d')) else false)
  have h1 : reads d (h x) = if d = d then !(xor (f d) (f d')) else false :=
    hx d (Finset.mem_insert_self d {d'})
  have h2 : reads d' (h x) = if d' = d then !(xor (f d) (f d')) else false :=
    hx d' (Finset.mem_insert_of_mem (Finset.mem_singleton_self d'))
  rw [if_pos rfl, hread, hdd] at h1
  rw [if_neg (fun e : d' = d => hne e.symm), hread] at h2
  have key : ∀ a b r : Bool, xor a r = !(xor a b) → xor b r = false → False := by decide
  exact key _ _ _ h1 h2

theorem rearranged_of_nothing_drawn {X D : Type*} [Finite D] (reads : D → X → Bool) (h : X → X)
    (hdrawn : NothingDrawn reads h) (hafter : StillHeldAfter reads h) :
    ∃ (sigma : D ≃ D) (f : D → Bool),
      ∀ (d : D) (x : X), reads d (h x) = xor (f d) (reads (sigma d) x) := by
  choose s f hread using hdrawn
  have hinj := source_injective_of_still_held reads h s f hread hafter
  have hbij : Function.Bijective s := ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  exact ⟨Equiv.ofBijective s hbij, f, hread⟩

theorem hold_keeps_every_relation {X D : Type*} [Fintype D] (reads : D → X → Bool) (h : X → X)
    (hdrawn : NothingDrawn reads h) (hafter : StillHeldAfter reads h) (x y : X) :
    overlapOn Finset.univ (fun d => reads d (h x)) (fun d => reads d (h y))
      = overlapOn Finset.univ (fun d => reads d x) (fun d => reads d y) := by
  obtain ⟨sigma, f, hread⟩ := rearranged_of_nothing_drawn reads h hdrawn hafter
  have hx : (fun d => reads d (h x)) = holdStep f sigma (fun d => reads d x) :=
    funext fun d => hread d x
  have hy : (fun d => reads d (h y)) = holdStep f sigma (fun d => reads d y) :=
    funext fun d => hread d y
  rw [hx, hy, holdStep_keeps_overlap]

theorem hold_erases_nothing {X Q D : Type*} [Finite D] (Cont : X → Q → Prop)
    (reads : D → X → Bool) (h : X → X)
    (hresp : ∀ (d : D) (x y : X), Cont x = Cont y → reads d x = reads d y)
    (htold : ToldApart Cont reads)
    (hdrawn : NothingDrawn reads h) (hafter : StillHeldAfter reads h) (x y : X)
    (hxy : Cont (h x) = Cont (h y)) : Cont x = Cont y := by
  obtain ⟨sigma, f, hread⟩ := rearranged_of_nothing_drawn reads h hdrawn hafter
  apply htold
  intro e
  have h1 := hresp (sigma.symm e) (h x) (h y) hxy
  rw [hread, hread, Equiv.apply_symm_apply] at h1
  have key : ∀ a p q : Bool, xor a p = xor a q → p = q := by decide
  exact key _ _ _ h1

theorem still_held_after_of_rearranged {X D : Type*} (reads : D → X → Bool) (h : X → X)
    (hcube : EveryCombinationHeld reads) (sigma : D ≃ D) (f : D → Bool)
    (hread : ∀ (d : D) (x : X), reads d (h x) = xor (f d) (reads (sigma d) x)) :
    StillHeldAfter reads h := by
  classical
  intro S v
  obtain ⟨x, hx⟩ := hcube (S.image sigma)
    (fun e => xor (f (sigma.symm e)) (v (sigma.symm e)))
  refine ⟨x, fun e he => ?_⟩
  have h1 : reads (sigma e) x = xor (f (sigma.symm (sigma e))) (v (sigma.symm (sigma e))) :=
    hx (sigma e) (Finset.mem_image_of_mem sigma he)
  rw [Equiv.symm_apply_apply] at h1
  show reads e (h x) = v e
  rw [hread, h1, bool_cancel]

theorem still_held_after_of_onto {X D : Type*} (reads : D → X → Bool) (h : X → X)
    (hcube : EveryCombinationHeld reads) (honto : Function.Surjective h) :
    StillHeldAfter reads h := by
  intro S v
  obtain ⟨y, hy⟩ := hcube S v
  obtain ⟨x, hx⟩ := honto y
  refine ⟨x, fun e he => ?_⟩
  show reads e (h x) = v e
  rw [hx]
  exact hy e he

theorem nothing_drawn_of_keeps_relations {X D : Type*} [Fintype D] (reads : D → X → Bool)
    (h : X → X) (hall : AllSidesHeld reads)
    (hkeep : ∀ x y : X,
      overlapOn Finset.univ (fun d => reads d (h x)) (fun d => reads d (h y))
        = overlapOn Finset.univ (fun d => reads d x) (fun d => reads d y)) :
    NothingDrawn reads h ∧ StillHeldAfter reads h := by
  classical
  choose st hst using hall
  have hrec : ∀ v : D → Bool, (fun d => reads d (st v)) = v := fun v => funext (hst v)
  obtain ⟨g, hg⟩ : ∃ g : (D → Bool) → D → Bool,
      ∀ v : D → Bool, g v = fun d => reads d (h (st v)) := ⟨_, fun _ => rfl⟩
  have hiso : ∀ v w : D → Bool,
      overlapOn Finset.univ (g v) (g w) = overlapOn Finset.univ v w := by
    intro v w
    rw [hg v, hg w, hkeep (st v) (st w), hrec v, hrec w]
  obtain ⟨sigma, f, hgs⟩ := rearrangement_of_keeps_overlaps g hiso
  have hstate : ∀ x : X,
      (fun d => reads d (h x)) = holdStep f sigma (fun d => reads d x) := by
    intro x
    have h1 := hkeep x (st (fun d => reads d x))
    rw [hrec (fun d => reads d x), overlap_of_same_alignment] at h1
    have h2 := eq_of_overlap_eq_card _ _ h1
    exact h2.trans ((hg (fun d => reads d x)).symm.trans (hgs (fun d => reads d x)))
  have hread : ∀ (d : D) (x : X), reads d (h x) = xor (f d) (reads (sigma d) x) :=
    fun d x => congrFun (hstate x) d
  refine ⟨fun d => ⟨sigma d, f d, fun x => hread d x⟩, ?_⟩
  exact still_held_after_of_rearranged reads h (fun _ v => ⟨st v, fun e _ => hst v e⟩) sigma f hread

theorem keeps_every_relation_iff {X D : Type*} [Fintype D] (reads : D → X → Bool) (h : X → X)
    (hall : AllSidesHeld reads) :
    (∀ x y : X,
      overlapOn Finset.univ (fun d => reads d (h x)) (fun d => reads d (h y))
        = overlapOn Finset.univ (fun d => reads d x) (fun d => reads d y)) ↔
      (NothingDrawn reads h ∧ StillHeldAfter reads h) :=
  ⟨nothing_drawn_of_keeps_relations reads h hall,
    fun hh x y => hold_keeps_every_relation reads h hh.1 hh.2 x y⟩

end APFB02
