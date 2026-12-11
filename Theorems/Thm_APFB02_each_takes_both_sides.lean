/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFB02_each_takes_both_sides
title: "Each distinction takes both sides, whatever sides the others are held on" is the same as "every combination of sides is held"; under it no distinction is settled by the others; it implies the conditional clause of pass 37; World T fails it and World C meets it with the eight
inputs_revision: 2026-11-14.1
revision_note: written before the install. APFB02.EveryCombinationHeld is now the finite-set form of B02's
 second sentence (FOUNDATION_INPUTS revision 2026-11-14.1). "The eight declared forms" in the world statements means the
 Lean forms as they stood at revision 2026-10-04.1.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's statement of 2026-11-14 02:51 HST ("There are no new distinctions - each one fired out of
 the big bang"). Def_APFB02_EachTakesBothSides. Def_APFPaper1_FamilyCost (supportNovel).
 Thm_APFPaper5_Worlds_tied_pair. Thm_APFPaper5_Worlds_free_pair.
consumes_inputs: none as hypotheses.
statement: (APFB02.everyCombinationHeld_of_eachTakesBothSides, APFB02.eachTakesBothSides_of_everyCombinationHeld)
 the two statements of the definition file are equivalent (the first direction needs at least one state).
 (APFB02.not_settled_by_the_others) under the clause, for a distinction d outside a family S there are two
 states that hold S alike and hold d on opposite sides.
 (APFB05.freeWhereNovel_mono) a clause of this shape for one notion of "over a family" gives it for any
 narrower notion. (APFPaper1.Source.not_mem_of_supportNovel) in the ledger, a distinction that is already in a
 served family is not support-novel over it. So the unconditional clause gives the conditional clause of
 pass 37 on every served family.
 (APFPaper5.Worlds.world_T_not_each_alone) World T fails the clause.
 (APFPaper5.Worlds.world_C_each_alone) World C, which meets the eight declared forms, meets the clause.
reading: with no condition the clause is the cube, said one distinction at a time. It can stand beside B02
 only when the domain holds the distinctions themselves and not readings made from them; under the clause no
 member of the domain is settled by other members.
not_claimed: that the clause is an input or should be; that it follows from the author's statement (it does
 not: World T does not say when its distinctions arose).
-/
import Definitions.Def_APFB02_EachTakesBothSides
import Theorems.Thm_APFPaper5_Worlds_free_pair

set_option autoImplicit false

theorem APFB05.freeWhereNovel_mono {X D : Type*} (novel novel' : Finset D → D → Prop)
    (reads : D → X → Bool) (h : ∀ (S : Finset D) (d : D), novel' S d → novel S d)
    (hfree : APFB05.FreeWhereNovel novel reads) : APFB05.FreeWhereNovel novel' reads :=
  fun S d hn x => hfree S d (h S d hn) x

theorem APFB02.everyCombinationHeld_of_eachTakesBothSides {X D : Type*} [DecidableEq D]
    [Nonempty X] (reads : D → X → Bool) (h : APFB02.EachTakesBothSides reads) :
    APFB02.EveryCombinationHeld reads := by
  intro S v
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨x, fun e he => absurd he (by simp)⟩
  | insert a S ha ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨⟨y, hy1, hy2⟩, ⟨z, hz1, hz2⟩⟩ := h S a ha x
    cases hv : v a
    · refine ⟨z, fun e he => ?_⟩
      rcases Finset.mem_insert.mp he with h' | h'
      · rw [h', hz2, hv]
      · rw [hz1 e h', hx e h']
    · refine ⟨y, fun e he => ?_⟩
      rcases Finset.mem_insert.mp he with h' | h'
      · rw [h', hy2, hv]
      · rw [hy1 e h', hx e h']

theorem APFB02.eachTakesBothSides_of_everyCombinationHeld {X D : Type*} [DecidableEq D]
    (reads : D → X → Bool) (h : APFB02.EveryCombinationHeld reads) :
    APFB02.EachTakesBothSides reads := by
  intro S d hd x
  obtain ⟨y, hy⟩ := h (insert d S) (fun e => if e = d then true else reads e x)
  obtain ⟨z, hz⟩ := h (insert d S) (fun e => if e = d then false else reads e x)
  refine ⟨⟨y, fun e he => ?_, ?_⟩, ⟨z, fun e he => ?_, ?_⟩⟩
  · have h1 : reads e y = if e = d then true else reads e x :=
      hy e (Finset.mem_insert_of_mem he)
    rw [if_neg (fun (h' : e = d) => hd (h' ▸ he))] at h1
    exact h1
  · have h1 : reads d y = if d = d then true else reads d x :=
      hy d (Finset.mem_insert_self d S)
    rw [if_pos rfl] at h1
    exact h1
  · have h1 : reads e z = if e = d then false else reads e x :=
      hz e (Finset.mem_insert_of_mem he)
    rw [if_neg (fun (h' : e = d) => hd (h' ▸ he))] at h1
    exact h1
  · have h1 : reads d z = if d = d then false else reads d x :=
      hz d (Finset.mem_insert_self d S)
    rw [if_pos rfl] at h1
    exact h1

theorem APFB02.not_settled_by_the_others {X D : Type*} (reads : D → X → Bool)
    (h : APFB02.EachTakesBothSides reads) (S : Finset D) (d : D) (hd : d ∉ S) (x : X) :
    ∃ y z : X, (∀ e ∈ S, reads e y = reads e z) ∧ reads d y ≠ reads d z := by
  obtain ⟨⟨y, hy1, hy2⟩, ⟨z, hz1, hz2⟩⟩ := h S d hd x
  refine ⟨y, z, fun e he => (hy1 e he).trans (hz1 e he).symm, ?_⟩
  rw [hy2, hz2]
  decide

theorem APFPaper1.Source.not_mem_of_supportNovel {D P R Record : Type*}
    (wholeResource : P → R) (calibration : R → NNReal) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (S : Finset D) (d : D)
    (hfeas : ∃ p : P, ∀ e ∈ S, ∃ sigma : Set Record,
      sigma ⊆ maintained p ∧ sufficient p sigma e ∧ usesToRealize p e sigma)
    (hnov : APFPaper1.Source.supportNovel wholeResource calibration maintained sufficient
      usesToRealize S d) : d ∉ S := by
  intro hmem
  obtain ⟨eta, heta, hn⟩ := hnov
  have hne : ({c : ℝ | ∃ p : P,
      (∀ e ∈ S, ∃ sigma : Set Record,
        sigma ⊆ maintained p ∧ sufficient p sigma e ∧ usesToRealize p e sigma) ∧
      ((calibration (wholeResource p) : NNReal) : ℝ) = c}).Nonempty := by
    obtain ⟨p, hp⟩ := hfeas
    exact ⟨_, p, hp, rfl⟩
  have hlt : sInf {c : ℝ | ∃ p : P,
      (∀ e ∈ S, ∃ sigma : Set Record,
        sigma ⊆ maintained p ∧ sufficient p sigma e ∧ usesToRealize p e sigma) ∧
      ((calibration (wholeResource p) : NNReal) : ℝ) = c} <
      APFPaper1.Source.familyCost wholeResource calibration maintained sufficient usesToRealize S
        + eta :=
    lt_add_of_pos_right _ heta
  obtain ⟨c, ⟨p, hp, rfl⟩, hc⟩ := exists_lt_of_csInf_lt hne hlt
  obtain ⟨sigma, h1, h2, _⟩ := hp d hmem
  exact hn p hp (le_of_lt hc) ⟨sigma, h1, h2⟩

namespace APFPaper5.Worlds

theorem world_T_not_each_alone :
    ¬ APFB02.EachTakesBothSides (fun (d : Dist3) (x : Fin 3) => d.val x) := by
  intro h
  have hne : (⟨dHigh, Or.inr rfl⟩ : Dist3) ∉ ({(⟨dLow, Or.inl rfl⟩ : Dist3)} : Finset Dist3) := by
    intro hm
    have e := Finset.mem_singleton.mp hm
    have e1 : dHigh 1 = dLow 1 := congrArg (fun d : Dist3 => d.val 1) e
    exact absurd e1 (by decide)
  obtain ⟨⟨y, hy1, hy2⟩, _⟩ := h _ _ hne (0 : Fin 3)
  refine world_T_tied ⟨y, ?_, hy2⟩
  exact (hy1 _ (Finset.mem_singleton_self _)).trans (by decide)

theorem world_C_each_alone :
    APFB02.EachTakesBothSides (fun (d : Dist4) (x : Fin 4) => d.val x) := by
  intro S d hd x
  have key : ∀ e ∈ S, e.val ≠ d.val := fun e he h => hd (by
    rw [← Subtype.ext h]
    exact he)
  obtain ⟨dv, hdv⟩ := d
  rcases hdv with rfl | rfl
  · have hS : ∀ e ∈ S, e.val = dB := by
      intro e he
      rcases e.2 with h | h
      · exact absurd h (key e he)
      · exact h
    refine ⟨⟨if dB x then (3 : Fin 4) else 1, fun e he => ?_, ?_⟩,
      ⟨if dB x then (2 : Fin 4) else 0, fun e he => ?_, ?_⟩⟩
    · show e.val (if dB x then (3 : Fin 4) else 1) = e.val x
      rw [hS e he]
      revert x
      decide
    · show dA (if dB x then (3 : Fin 4) else 1) = true
      revert x
      decide
    · show e.val (if dB x then (2 : Fin 4) else 0) = e.val x
      rw [hS e he]
      revert x
      decide
    · show dA (if dB x then (2 : Fin 4) else 0) = false
      revert x
      decide
  · have hS : ∀ e ∈ S, e.val = dA := by
      intro e he
      rcases e.2 with h | h
      · exact h
      · exact absurd h (key e he)
    refine ⟨⟨if dA x then (3 : Fin 4) else 2, fun e he => ?_, ?_⟩,
      ⟨if dA x then (1 : Fin 4) else 0, fun e he => ?_, ?_⟩⟩
    · show e.val (if dA x then (3 : Fin 4) else 2) = e.val x
      rw [hS e he]
      revert x
      decide
    · show dB (if dA x then (3 : Fin 4) else 2) = true
      revert x
      decide
    · show e.val (if dA x then (1 : Fin 4) else 0) = e.val x
      rw [hS e he]
      revert x
      decide
    · show dB (if dA x then (1 : Fin 4) else 0) = false
      revert x
      decide

end APFPaper5.Worlds
