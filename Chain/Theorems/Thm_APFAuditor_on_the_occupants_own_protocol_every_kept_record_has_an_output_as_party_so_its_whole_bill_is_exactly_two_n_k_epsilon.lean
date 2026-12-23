/-
name: APFAuditor_on_the_occupants_own_protocol_every_kept_record_has_an_output_as_party_so_its_whole_bill_is_exactly_two_n_k_epsilon
title: On the occupant's own protocol every kept record has an output as party, so its whole bill is exactly two n k epsilon
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (273), Closet branch auditor/273-f70c4233, 21 December 2026; research, carried under record 196.
 No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Where every record kept is drawn for some tested family (B06, sentence 6), and nothing is kept for the empty family, every record
    kept has an output as party.
 2. So on the occupant's own alignment, its own protocol and its full family, with the holds keeping K1's table: the list is one for
    one with the 2 n outputs, the protocol keeps exactly 2 n k records, and its whole bill is 2 n k epsilon, which is inside the
    capacity. The same k gives K1's typed form at k epsilon.
note: Conditional, on sentences 1 to 9 of B06, B02 with every finite combination held, held rings, and the holds keeping the table. It does not say that k is one, that the capacity is used up, or that every occupant of B06 has such a context. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFAuditor_in_a_context_of_held_rings_where_every_combination_of_sides_is_held_the_outputs_read_against_one_ring_are_the_whole_list

set_option autoImplicit false

namespace APFAuditor.List273

open APFSib.K1Finish

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence

section Accounting

variable {n : ℕ} {Dn Pr R : Type*} [DecidableEq Dn] {M : Pr → Set R} {A : Pr → Set R → Dn → Prop}
  {V : Pr → Dn → Set R → Prop} {test : Dn → Prop}

/-- Every paid record has a party. Thin a family until the record drops out. -/
theorem covered {p q : Pr} (every : EveryRecordIsDrawn M A V test)
    (none : DrawsExactly M A V test q ∅)
    (out : Fin n × Bool → Dn) (onto : Function.Surjective out) (K : Finset R) (paid : (↑K : Set R) = M p)
    (a : ↥K) : ∃ i, partyMark (outKeeps M A V out K) i a = true := by
  have blank : a.val ∉ sourceNeeds M A V ∅ := by
    intro h
    obtain ⟨T,ne,tst,sv,_⟩ := every q a.val (h q none.1)
    obtain ⟨d,hd⟩ := ne
    exact Finset.notMem_empty d (none.2 d (tst d hd) (sv d hd))
  have hit : ∀ T : Finset (Fin n × Bool), a.val ∈ sourceNeeds M A V (T.image out) →
      ∃ i, partyMark (outKeeps M A V out K) i a = true := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro h; exact (blank (by simpa using h)).elim
    | @insert i T _ ih =>
      intro ht
      by_cases h : a.val ∈ sourceNeeds M A V (T.image out)
      · exact ih h
      · exact ⟨i, (party_iff _ _ _ _).2 ⟨T, ht, h⟩⟩
  apply hit Finset.univ
  have ha : a.val ∈ M p := by rw [← paid]; exact a.property
  obtain ⟨S,_,_,_,need⟩ := every p a.val ha
  intro r hr
  apply need r
  intro d _
  obtain ⟨i,rfl⟩ := onto d
  exact hr _ (Finset.mem_image_of_mem out (Finset.mem_univ i))

theorem exactCount {p q : Pr} (every : EveryRecordIsDrawn M A V test)
    (none : DrawsExactly M A V test q ∅)
    (out : Fin n × Bool → Dn) (onto : Function.Surjective out) (K : Finset R) (paid : (↑K : Set R) = M p)
    (eps : ℝ) (pos : 0 < eps) (own : ∀ i, ∃ a, partyMark (outKeeps M A V out K) i a = true)
    (hH : HoldsKeep (partyScore (fun _ : ↥K => eps) (outKeeps M A V out K))) :
    Function.Bijective out ∧ ∃ k : ℕ, 1 ≤ k ∧ K.card = 2 * n * k ∧
      ∀ e v : Fin n → ℂ, recordForm (fun _ : ↥K => eps) (partyMark (outKeeps M A V out K)) e v =
        eps * k * score e v := by
  classical
  let mark := partyMark (outKeeps M A V out K)
  obtain ⟨k,hk,disj,each,form⟩ := the_table_on_records_is_the_score_of_the_rings eps pos mark own hH
  refine ⟨⟨?_,onto⟩,k,hk,?_,form⟩
  · intro i j eq
    by_contra ne
    obtain ⟨a,ha⟩ := own i
    apply disj a i j ne ha
    obtain ⟨S,h1,h0⟩ := (party_iff _ _ _ _).1 ha
    rw [Finset.image_insert, eq, ← Finset.image_insert] at h1
    exact (party_iff _ _ _ _).2 ⟨S,h1,h0⟩
  · have all : (Finset.univ.biUnion fun i => Finset.univ.filter fun a => mark i a = true) = Finset.univ := by
      ext a
      obtain ⟨i,hi⟩ := covered every none out onto K paid a
      exact iff_of_true (Finset.mem_biUnion.2 ⟨i,Finset.mem_univ i,Finset.mem_filter.2 ⟨Finset.mem_univ _,hi⟩⟩)
        (Finset.mem_univ _)
    have h := Finset.card_biUnion (s := (Finset.univ : Finset (Fin n × Bool)))
      (t := fun o => Finset.univ.filter fun a => mark o a = true) (fun o _ o' _ hne =>
        Finset.disjoint_left.2 fun a h1 h2 => disj a o o' hne (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2)
    simp only [each, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      smul_eq_mul] at h
    rw [all, Finset.card_univ, Fintype.card_coe] at h
    exact h.trans (by ring)

end Accounting

section Form

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
  [∀ g, DecidableEq (Record g)]

theorem exactOnOriginal
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g) (calibration : (g : Context) → R g → NNReal)
    (C : Context → NNReal) (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) → Set {p // p ∈ protocols g})
    (actualJoint : Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      Task (Cont step resource calibration C g) (D g) → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
      Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
    (tested : (g : Context) → Task (Cont step resource calibration C g) (D g) → Prop) (epsilon : Context → ℝ)
    (h5 : Sentence5 step resource calibration C D protocols keptFrag sufficient usesToRealize)
    (h6 : Sentence6 step resource calibration C D protocols keptFrag sufficient usesToRealize tested)
    (h7 : Sentence7 resource calibration keptFrag epsilon)
    (h8 : Sentence8 step resource calibration C D protocols keptFrag sufficient usesToRealize tested)
    (o : Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)) (p : {p // p ∈ protocols o.1})
    (h14 : Sentences1To4 step resource calibration C D protocols J actualJoint o p)
    (h9 : Sentence9 step resource calibration C D protocols keptFrag sufficient usesToRealize tested o p)
    [DecidableEq (Task (Cont step resource calibration C o.1) (D o.1))] (n : ℕ) (rings : Raw o.1 → Outs (n + 1))
    (hr : IsHeldRings (Cont step resource calibration C o.1) (D o.1) rings)
    (out : Fin n × Bool → Task (Cont step resource calibration C o.1) (D o.1)) (s : Fin n × Bool → Bool)
    (listed : ∀ i x, rings x (0, false) = false → rings x (0, true) = false →
      (out i).1 (APFB01.physicalClass _ x) = xor (rings x (i.1.succ, i.2)) (s i))
    (tst : ∀ i, tested o.1 (out i)) (whole : IsEverything (tested o.1) o.2)
    (comb : APFB02.EveryCombinationHeld (fun (d : Task (Cont step resource calibration C o.1) (D o.1)) x => d.1 x))
    (B : Finset (Record o.1))
    (hB : ∀ T : Finset (Fin n × Bool), sourceNeeds (keptByProtocol protocols keptFrag o.1) (sufficient o.1)
      (usesToRealize o.1) (T.image out) ⊆ (↑B : Set (Record o.1)))
    (keeps : HoldsKeep (partyScore (fun _ : ↥B => epsilon o.1)
      (outKeeps (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) out B))) :

    Function.Bijective out ∧ (∀ d, tested o.1 d ∧ d ∈ o.2.carried) ∧
    Sentences1To4 step resource calibration C D protocols J actualJoint o p ∧
    Sentence9 step resource calibration C D protocols keptFrag sufficient usesToRealize tested o p ∧
    ∃ k : ℕ, 1 ≤ k ∧
      (keptByFragments keptFrag o.1 p.val.2).card = 2 * n * k ∧
      (calibration o.1 (resource o.1 p.val) : ℝ) = epsilon o.1 * ((2 * n * k : ℕ) : ℝ) ∧
      (calibration o.1 (resource o.1 p.val) : ℝ) ≤ C o.1 ∧
      let K := keptByFragments keptFrag o.1 p.val.2
      MeetsK1 (recordForm (fun _ : ↥K => epsilon o.1)
        (partyMark (outKeeps (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) out K)))
        (epsilon o.1 * k) := by
  have onto := exhausted hr out s listed comb
  obtain ⟨q₀, none⟩ := h8 o.1
  obtain ⟨pos, bill⟩ := h7 o.1
  have mem : ∀ i, out i ∈ o.2.carried := fun i => whole _ (tst i)
  have hK : ∀ T : Finset (Fin n × Bool), sourceNeeds (keptByProtocol protocols keptFrag o.1) (sufficient o.1)
      (usesToRealize o.1) (T.image out) ⊆ (↑(keptByFragments keptFrag o.1 p.val.2) : Set (Record o.1)) := fun T =>
    Auditor249.cover h9.1.1 out mem T
  have keepsK : HoldsKeep (partyScore (fun _ : ↥(keptByFragments keptFrag o.1 p.val.2) => epsilon o.1)
      (outKeeps (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) out
        (keptByFragments keptFrag o.1 p.val.2))) := by
    have e := funext fun i => funext fun j =>
      the_table_is_the_same_on_every_book_that_holds_the_needs (M := keptByProtocol protocols keptFrag o.1)
        (A := sufficient o.1) (V := usesToRealize o.1) out _ B hK hB (epsilon o.1) i j
    rw [e]; exact keeps
  have own : ∀ i, ∃ a, partyMark (outKeeps (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1)
      out (keptByFragments keptFrag o.1 p.val.2)) i a = true := fun i => by
    obtain ⟨a, h1, h0⟩ := each_output_needs_a_record_of_its_own (h5 o.1) none (out i) (tst i)
    refine ⟨⟨a, Finset.mem_coe.1 (hK {i} (by simpa using h1))⟩, (party_iff _ _ _ _).2 ⟨∅, by simpa using h1, by simpa using h0⟩⟩
  obtain ⟨bij,k,hk,size,form⟩ := exactCount (h6 o.1) none out onto
    (keptByFragments keptFrag o.1 p.val.2) (p := p) rfl (epsilon o.1) pos own keepsK
  have posk : 0 < epsilon o.1 * (k : ℝ) := mul_pos pos (by exact_mod_cast hk)
  obtain ⟨b1,b2,b3,b4⟩ := a_positive_multiple_of_the_score_meets_K1 _ _ posk form
  refine ⟨bij, whole_of_outputs out o.2 _ onto tst mem,h14,h9,k,hk,size,?_,?_,form,b1,b2,b3,b4,
    fun r θ hθ => the_boundary_role_exchange_is_the_identity r θ hθ⟩
  · rw [bill p.val, size]
  · obtain ⟨_,_,_,_,x,_,adm⟩ := h14
    exact_mod_cast adm

end Form

end APFAuditor.List273
