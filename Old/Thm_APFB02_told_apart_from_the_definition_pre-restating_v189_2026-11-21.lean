/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFB02_told_apart_from_the_definition
title: The readings "can go on to do this" always tell states apart; "told apart" says exactly that the listed distinctions settle each of them, which is that the list is complete; and the count of distinctions that separate two states is then fixed by their continuation profiles and is zero only for the same profile
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-14 17:35 HST ("Told apart is in the def of continuation profile") and 17:36 HST
 ("I think numbers could come from that too"); RULING_told_apart_in_the_definition_2026-11-14. Paper 1
 Supplement v9.28:1224-1257, 1745-1750. FOUNDATION_INPUTS B01 (continuation identity) and B02, first
 sentence, whose first clause in declared form is the hypothesis hresp below. Thm_APFB02_told_apart (pass
 40: the equivalent form "every difference of profile is marked", and World N).
 Thm_APFPaper5_K1_list_reduced (pass 35: a quantity of a pair that ignores how the distinctions are
 arranged and named is a function of the number of oppositions).
consumes_inputs: none as a declared predicate. hresp is the first clause of B02's declared form (each listed
 distinction reads states of one continuation profile alike). htold is "told apart".
statement: (admits_iff, admits_respects_profiles) what the reading "can go on to do q" is, and that it
 separates only continuation profiles. (admissions_tell_apart) with no hypothesis, states that every such
 reading reads alike have the same continuation profile. (toldApart_iff_admissions_settled) "told apart"
 holds of a list of distinctions exactly when the list settles every such reading.
 (toldApart_iff_domainComplete) and exactly when the list is complete. (world_N_has_an_unlisted_separator,
 world_N_domain_not_complete) World N, which meets the eight declared forms, has a process whose
 availability its one listed distinction does not settle. (separations_fixed_by_profiles) under hresp the
 number of listed distinctions that read two states differently depends only on their two continuation
 profiles. (no_separation_iff_same_profile) under hresp and htold that number is zero exactly when the two
 profiles are the same.
reading: by the definition of a continuation profile, two different profiles differ in something one can go
 on to do and the other cannot, and that is itself a two-valued separator of profiles. So what "told
 apart" adds is only that the list of distinctions accounts for every such separator. The declared form of
 B02 takes the list as given and does not say it is complete; that is how World N meets it. And the first
 number between two physical objects, how many distinctions tell them apart, needs no clause of its own.
not_claimed: that the list is complete by definition (the author's to say); that "can go on to do q" has an
 enforcement protocol, which the Supplement's definition of a physical distinction asks for; that the
 number here is the pair number of the other Claude seat's ledger; anything about real-valued tested
 values.
-/
import Definitions.Def_APFB02_DomainComplete
import Theorems.Thm_APFB02_told_apart
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

namespace APFB02

theorem admits_iff {X Q : Type*} (Cont : X → Q → Prop) (q : Q) (x : X) :
    admits Cont q x = true ↔ Cont x q :=
  @decide_eq_true_iff (Cont x q) (Classical.propDecidable _)

theorem admits_respects_profiles {X Q : Type*} (Cont : X → Q → Prop) (q : Q) (x y : X)
    (h : Cont x = Cont y) : admits Cont q x = admits Cont q y := by
  unfold admits
  rw [h]

theorem admissions_tell_apart {X Q : Type*} (Cont : X → Q → Prop) :
    ToldApart Cont (admits Cont) := by
  intro x y h
  funext q
  apply propext
  have e := h q
  constructor
  · intro hx
    have h1 : admits Cont q x = true := (admits_iff Cont q x).mpr hx
    rw [e] at h1
    exact (admits_iff Cont q y).mp h1
  · intro hy
    have h1 : admits Cont q y = true := (admits_iff Cont q y).mpr hy
    rw [← e] at h1
    exact (admits_iff Cont q x).mp h1

theorem toldApart_iff_admissions_settled {X Q D : Type*} (Cont : X → Q → Prop)
    (reads : D → X → Bool) :
    ToldApart Cont reads ↔ ∀ q : Q, Settles reads (admits Cont q) := by
  constructor
  · intro h q x y hxy
    exact admits_respects_profiles Cont q x y (h x y hxy)
  · intro h x y hxy
    exact admissions_tell_apart Cont x y (fun q => h q x y hxy)

theorem toldApart_iff_domainComplete {X Q D : Type*} (Cont : X → Q → Prop)
    (reads : D → X → Bool) : ToldApart Cont reads ↔ DomainComplete Cont reads := by
  constructor
  · intro h r hr x y hxy
    exact hr x y (h x y hxy)
  · intro h
    exact (toldApart_iff_admissions_settled Cont reads).mpr
      (fun q => h (admits Cont q) (admits_respects_profiles Cont q))

theorem separations_fixed_by_profiles {X Q D : Type*} [Fintype D] (Cont : X → Q → Prop)
    (reads : D → X → Bool)
    (hresp : ∀ (d : D) (x y : X), Cont x = Cont y → reads d x = reads d y)
    (x x' y y' : X) (hx : Cont x = Cont x') (hy : Cont y = Cont y') :
    (Finset.univ.filter (fun d : D => reads d x ≠ reads d y)).card
      = (Finset.univ.filter (fun d : D => reads d x' ≠ reads d y')).card := by
  have e : Finset.univ.filter (fun d : D => reads d x ≠ reads d y)
      = Finset.univ.filter (fun d : D => reads d x' ≠ reads d y') :=
    Finset.filter_congr (fun d _ => by rw [hresp d x x' hx, hresp d y y' hy])
  rw [e]

theorem no_separation_iff_same_profile {X Q D : Type*} [Fintype D] (Cont : X → Q → Prop)
    (reads : D → X → Bool)
    (hresp : ∀ (d : D) (x y : X), Cont x = Cont y → reads d x = reads d y)
    (htold : ToldApart Cont reads) (x y : X) :
    (Finset.univ.filter (fun d : D => reads d x ≠ reads d y)).card = 0 ↔ Cont x = Cont y := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    exact htold x y (fun d => by
      by_contra hd
      exact h (Finset.mem_univ d) hd)
  · intro h d _ hd
    exact hd (hresp d x y h)

end APFB02

namespace APFPaper5.Worlds

theorem world_N_has_an_unlisted_separator :
    ∃ w : List Bool,
      ¬ APFB02.Settles (fun (d : DistN) (x : Fin 3) => d.val x) (APFB02.admits contT w) := by
  by_contra hno
  refine world_N_not_told_apart
    ((APFB02.toldApart_iff_admissions_settled contT _).mpr (fun q => ?_))
  by_contra hq
  exact hno ⟨q, hq⟩

theorem world_N_domain_not_complete :
    ¬ APFB02.DomainComplete contT (fun (d : DistN) (x : Fin 3) => d.val x) := fun h =>
  world_N_not_told_apart ((APFB02.toldApart_iff_domainComplete contT _).mpr h)

end APFPaper5.Worlds
