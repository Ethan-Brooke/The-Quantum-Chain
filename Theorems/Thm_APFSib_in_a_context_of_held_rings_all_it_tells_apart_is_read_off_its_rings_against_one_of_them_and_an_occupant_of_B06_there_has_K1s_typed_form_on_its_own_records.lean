/-
name: APFSib_in_a_context_of_held_rings_all_it_tells_apart_is_read_off_its_rings_against_one_of_them_and_an_occupant_of_B06_there_has_K1s_typed_form_on_its_own_records
title: In a context of held rings, all it tells apart is read off its rings against one of them, and an occupant of B06 there has K1's typed form on its own records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research (MSG Sib 656 and 657), 21 December 2026, 22:21 and 22:29 Pacific; research, carried under record 196.
 Definitions are placed apart from theorems. One bound name, a capital letter that the gate keeps apart, is written Un.
 No statement is changed otherwise.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Take a context of held rings where the state after the common knock is the same object. Everything it distinguishes is read off
    its rings against one of them. So a context that distinguishes anything holds at least two rings.
 2. No output by itself is a distinction. A listed output is that output read against ring 0.
 3. Whatever an alignment carries there, if it tells two states apart, is irreducibly joint as ruled (call 23). For a listed output
    two rings make the relation.
 4. K1's table is the same on any two books that hold every record the outputs' families need.
 5. Take an occupant of B06 there, by sentences 1 to 5 and 7 to 9, with the outputs listed, its family everything the context
    distinguishes, and the holds keeping the table. Then on its own protocol's records the table is epsilon k times the score of the
    numbers so read, and meets K1's typed hypotheses; and 2 n k epsilon is inside the capacity.
note: Conditional. Four readings of installed words are taken as hypotheses, and are before the Auditor: the outputs are on B02's list; the occupant's family is that whole list; the holds keep K1's table with signs, for one ring's knock and for the heading turn; an output may be listed by either side. A context with every one of its rings read is not covered (row 3772). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AContextOfHeldRingsWhatARecordAllowsAFamilyThatIsEverythingAndWhatK1AsksOfAScore

set_option autoImplicit false

namespace APFSib.K1Finish

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence

section Rings

variable {X Q : Type*}

variable {Cont : X → Q → Prop} {D : Set (APFB01.PhysicalState Cont → Bool)} {N n : ℕ}

/-- After any number of common knocks there is a state that is the same object. -/
theorem after_any_common_knocks {rings : X → Outs N} (h : IsHeldRings Cont D rings) (x : X) (m : ℕ) :
    ∃ y, rings y = cknock^[m] (rings x) ∧ APFB01.physicalClass Cont y = APFB01.physicalClass Cont x := by
  induction m with
  | zero => exact ⟨x, rfl, rfl⟩
  | succ m ih =>
      obtain ⟨y, h1, h2⟩ := ih
      obtain ⟨z, h3, h4⟩ := h.common y
      exact ⟨z, by rw [h3, h1, Function.iterate_succ_apply'], h4.trans h2⟩

/-- Reading against ring 0 is unchanged by any number of common knocks. -/
theorem reading_after_any_common_knocks (o : Outs (n + 1)) (m : ℕ) :
    readAgainst (cknock^[m] o) = readAgainst o := by
  induction m generalizing o with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply, ih, (read_against_one_more_ring_the_common_knock_changes_nothing o).1]

/-- **1. Everything a context of held rings distinguishes is a reading of its rings against one of them.** Two states
whose rings read alike against ring 0 are alike to every distinction of the context. -/
theorem every_distinction_is_read_off_the_rings_against_one {rings : X → Outs (n + 1)} (h : IsHeldRings Cont D rings)
    (x x' : X) (e : readAgainst (rings x) = readAgainst (rings x')) (t) (ht : t ∈ D) :
    t (APFB01.physicalClass Cont x) = t (APFB01.physicalClass Cont x') := by
  obtain ⟨m, a0, a1⟩ := some_common_knocks_bring_a_ring_to_its_first_state (rings x)
  obtain ⟨m', b0, b1⟩ := some_common_knocks_bring_a_ring_to_its_first_state (rings x')
  obtain ⟨y, hy, cy⟩ := after_any_common_knocks h x m
  obtain ⟨y', hy', cy'⟩ := after_any_common_knocks h x' m'
  have same : rings y = rings y' := by
    rw [hy, hy']
    funext p
    obtain ⟨r, b⟩ := p
    refine Fin.cases ?_ (fun r => ?_) r
    · cases b
      · rw [a0, b0]
      · rw [a1, b1]
    · have u := (read_against_one_more_ring_the_common_knock_changes_nothing (cknock^[m] (rings x))).2.2 a0 a1 (r, b)
      have v := (read_against_one_more_ring_the_common_knock_changes_nothing (cknock^[m'] (rings x'))).2.2 b0 b1 (r, b)
      rw [reading_after_any_common_knocks] at u v
      rw [← u, ← v, e]
  rw [← cy, ← cy']
  exact h.told y y' same t ht

/-- **2. So a context that distinguishes anything holds a spare ring.** Where some distinction tells two states apart,
the context has at least two rings: one to read and one to read it against. -/
theorem what_distinguishes_anything_has_two_rings {rings : X → Outs N} (h : IsHeldRings Cont D rings) (t) (ht : t ∈ D)
    (x x' : X) (ne : t (APFB01.physicalClass Cont x) ≠ t (APFB01.physicalClass Cont x')) : 2 ≤ N := by
  by_contra hN
  have : N = 0 ∨ N = 1 := by omega
  rcases this with rfl | rfl
  · exact ne (h.told x x' (funext fun p => p.1.elim0) t ht)
  · exact ne (every_distinction_is_read_off_the_rings_against_one (n := 0) h x x' (funext fun p => p.1.elim0) t ht)

/-- **3. A listed output, as a distinction, is that output read against ring 0.** A distinction that gives a ring's
output whenever ring 0 is at its first state gives it, at every state, as read against ring 0. It may be listed by
either of its two sides (`s`): which side is the marked one is a name. -/
theorem a_listed_output_is_the_output_read_against_one_ring {rings : X → Outs (n + 1)} (h : IsHeldRings Cont D rings)
    (t : APFB01.PhysicalState Cont → Bool) (p : Fin n × Bool) (s : Bool)
    (listed : ∀ x, rings x (0, false) = false → rings x (0, true) = false →
      t (APFB01.physicalClass Cont x) = xor (rings x (p.1.succ, p.2)) s) (x : X) :
    t (APFB01.physicalClass Cont x) = xor (readAgainst (rings x) p) s := by
  obtain ⟨m, a0, a1⟩ := some_common_knocks_bring_a_ring_to_its_first_state (rings x)
  obtain ⟨y, hy, cy⟩ := after_any_common_knocks h x m
  rw [← cy, listed y (by rw [hy]; exact a0) (by rw [hy]; exact a1), ← reading_after_any_common_knocks (rings x) m, ← hy]
  rw [(read_against_one_more_ring_the_common_knock_changes_nothing (rings y)).2.2
    (by rw [hy]; exact a0) (by rw [hy]; exact a1) p]

/-- **3b. No output by itself is a distinction of the context:** two common knocks turn it over and leave the object the
same. This is why an output has to be read against another ring. -/
theorem no_output_by_itself_is_a_distinction {rings : X → Outs N} (h : IsHeldRings Cont D rings) (x₀ : X)
    (p : Fin N × Bool) (t : APFB01.PhysicalState Cont → Bool) :
    ¬ ∀ x, t (APFB01.physicalClass Cont x) = rings x p := by
  intro e
  obtain ⟨y, hy, cy⟩ := after_any_common_knocks h x₀ 2
  have := (e y).symm.trans ((congrArg t cy).trans (e x₀))
  rw [hy] at this
  have flip := two_common_knocks_turn_every_output_over (rings x₀) p
  rw [show cknock^[2] (rings x₀) = cknock (cknock (rings x₀)) from rfl, flip] at this
  cases h' : rings x₀ p <;> rw [h'] at this <;> cases this

/-- **4. Whatever is drawn in a context of held rings is irreducibly joint, as ruled (call 23).** Every distinction an
alignment carries, if it tells two states apart, is a relation held among the rings' outputs while no output by itself
has a side. So which alignments are irreducibly joint is not a further choice there. -/
theorem whatever_is_drawn_is_irreducibly_joint {rings : X → Outs N} (h : IsHeldRings Cont D rings)
    (a : OriginalAlignment Cont D) (t : Task Cont D) (ht : t ∈ a.carried)
    (apart : ∃ x x', t.1 (APFB01.physicalClass Cont x) ≠ t.1 (APFB01.physicalClass Cont x')) :
    JointByTheTie (fun (p : Fin N × Bool) x => rings x p) (allowsMarked (Cont := Cont) (D := D)) a.carried Finset.univ
      (fun x => t.1 (APFB01.physicalClass Cont x)) := by
  obtain ⟨x₀, hx₀⟩ := Quot.exists_rep a.carrier
  have in₀ : x₀ ∈ allowed (allowsMarked (Cont := Cont) (D := D)) a.carried := fun s hs => by
    have := a.active s hs
    rw [← hx₀] at this
    exact this
  refine ⟨fun x y e => h.told x y (funext fun p => e p (Finset.mem_univ p)) t.1 t.2, apart,
    ⟨true, ⟨x₀, in₀⟩, fun x hx => hx t ht⟩, fun p _ => ?_⟩
  obtain ⟨y, hy, cy⟩ := after_any_common_knocks h x₀ 2
  have iny : y ∈ allowed (allowsMarked (Cont := Cont) (D := D)) a.carried := fun s hs => by
    have := in₀ s hs
    unfold allowsMarked at this ⊢
    rw [cy]; exact this
  have flip : rings y p = !rings x₀ p := by
    rw [hy]; exact two_common_knocks_turn_every_output_over (rings x₀) p
  cases e : rings x₀ p
  · exact ⟨⟨y, iny, by simp [flip, e]⟩, ⟨x₀, in₀, e⟩⟩
  · exact ⟨⟨x₀, in₀, e⟩, ⟨y, iny, by simp [flip, e]⟩⟩

/-- **5. For a listed output, two rings make the relation:** the group is the outputs of ring 0 and of the ring read. -/
theorem a_listed_output_is_a_relation_of_two_rings {rings : X → Outs (n + 1)} (h : IsHeldRings Cont D rings)
    (a : OriginalAlignment Cont D) (t : Task Cont D) (ht : t ∈ a.carried) (p : Fin n × Bool)
    (s : Bool) (reads : ∀ x, t.1 (APFB01.physicalClass Cont x) = xor (readAgainst (rings x) p) s)
    (apart : ∃ x x', t.1 (APFB01.physicalClass Cont x) ≠ t.1 (APFB01.physicalClass Cont x')) :
    JointByTheTie (fun (q : Fin (n + 1) × Bool) x => rings x q) (allowsMarked (Cont := Cont) (D := D)) a.carried
      {(0, false), (0, true), (p.1.succ, false), (p.1.succ, true)} (fun x => t.1 (APFB01.physicalClass Cont x)) := by
  obtain ⟨_, h2, h3, h4⟩ := whatever_is_drawn_is_irreducibly_joint h a t ht apart
  refine ⟨fun x y e => ?_, h2, h3, fun q _ => h4 q (Finset.mem_univ q)⟩
  have e1 := e (0, false) (by simp)
  have e2 := e (0, true) (by simp)
  have e3 := e (p.1.succ, false) (by simp)
  have e4 := e (p.1.succ, true) (by simp)
  simp only [reads, readAgainst]
  simp only at e1 e2 e3 e4
  rw [e1, e2, e3, e4]

end Rings

section Book

variable {n : ℕ} {Dn Pr R : Type*} [DecidableEq Dn] {M : Pr → Set R} {A : Pr → Set R → Dn → Prop}
  {V : Pr → Dn → Set R → Prop}

theorem party_iff (out : Fin n × Bool → Dn) (K : Finset R) (o : Fin n × Bool) (a : ↥K) :
    partyMark (outKeeps M A V out K) o a = true ↔
      ∃ S : Finset (Fin n × Bool), a.val ∈ sourceNeeds M A V ((insert o S).image out) ∧
        a.val ∉ sourceNeeds M A V (S.image out) := by
  have kp : ∀ T, outKeeps M A V out K T a = true ↔ a.val ∈ sourceNeeds M A V (T.image out) := fun T => by
    unfold outKeeps sourceKeeps
    exact @decide_eq_true_iff _ (Classical.propDecidable _)
  unfold partyMark
  rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
  unfold PartyTo
  simp only [← Bool.not_eq_true, kp]

/-- **6. The table is one table.** On any two books that hold every record the outputs' families need, K1's table is the
same: a record outside those needs has no output as party. So the table the holds keep and the table on the occupant's
own records are the same table. -/
theorem the_table_is_the_same_on_every_book_that_holds_the_needs (out : Fin n × Bool → Dn) (K B : Finset R)
    (hK : ∀ T : Finset (Fin n × Bool), sourceNeeds M A V (T.image out) ⊆ (↑K : Set R))
    (hB : ∀ T : Finset (Fin n × Bool), sourceNeeds M A V (T.image out) ⊆ (↑B : Set R)) (eps : ℝ)
    (o o' : Fin n × Bool) :
    partyScore (fun _ : ↥K => eps) (outKeeps M A V out K) o o' =
      partyScore (fun _ : ↥B => eps) (outKeeps M A V out B) o o' := by
  classical
  let P : Fin n × Bool → R → Prop := fun o a => ∃ S : Finset (Fin n × Bool),
    a ∈ sourceNeeds M A V ((insert o S).image out) ∧ a ∉ sourceNeeds M A V (S.image out)
  let f : R → ℝ := fun a => eps * (if P o a then 1 else 0) * (if P o' a then 1 else 0)
  have key : ∀ L : Finset R, partyScore (fun _ : ↥L => eps) (outKeeps M A V out L) o o' = ∑ a ∈ L, f a := by
    intro L
    rw [← Finset.sum_coe_sort]
    unfold partyScore atomTable
    refine Finset.sum_congr rfl fun a _ => ?_
    have i : ∀ q, ind (partyMark (outKeeps M A V out L) q a) = if P q a.val then (1 : ℝ) else 0 := fun q => by
      unfold ind
      by_cases h : P q a.val
      · rw [if_pos h, if_pos ((party_iff out L q a).2 h)]
      · rw [if_neg h, if_neg (fun h' => h ((party_iff out L q a).1 h'))]
    simp only [i, f, mul_assoc]
  have out0 : ∀ a, a ∉ K ∨ a ∉ B → f a = 0 := by
    intro a ha
    have : ¬ P o a := by
      rintro ⟨S, h1, _⟩
      rcases ha with ha | ha
      · exact ha (Finset.mem_coe.1 (hK _ h1))
      · exact ha (Finset.mem_coe.1 (hB _ h1))
    simp [f, this]
  rw [key, key, ← Finset.sum_subset (Finset.inter_subset_left : K ∩ B ⊆ K) (fun a _ ha =>
      out0 a (by rw [Finset.mem_inter, not_and_or] at ha; exact ha)),
    ← Finset.sum_subset (Finset.inter_subset_right : K ∩ B ⊆ B) (fun a _ ha =>
      out0 a (by rw [Finset.mem_inter, not_and_or] at ha; exact ha))]

/-- **7. What the reading costs.** Where the holds keep the table on `K`, `n` rings read against one more need at least
`2n` records, `k` for each output. -/
theorem n_rings_read_need_two_n_records (K : Finset R) (eps : ℝ) (heps : 0 < eps) (mark : Fin n × Bool → ↥K → Bool)
    (own : ∀ o, ∃ a, mark o a = true) (hH : HoldsKeep (atomTable (fun _ : ↥K => eps) mark)) :
    ∃ k : ℕ, 1 ≤ k ∧ 2 * n * k ≤ K.card ∧ ∀ e p : Fin n → ℂ, recordForm (fun _ : ↥K => eps) mark e p = eps * k * score e p := by
  classical
  obtain ⟨k, hk, disj, each, form⟩ := the_table_on_records_is_the_score_of_the_rings eps heps mark own hH
  refine ⟨k, hk, ?_, form⟩
  have h := Finset.card_biUnion (s := (Finset.univ : Finset (Fin n × Bool)))
    (t := fun o => Finset.univ.filter fun a => mark o a = true) (fun o _ o' _ hne =>
      Finset.disjoint_left.2 fun a h1 h2 => disj a o o' hne (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2)
  simp only [each, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    smul_eq_mul] at h
  have le := Finset.card_le_univ (Finset.univ.biUnion fun o => Finset.univ.filter fun a => mark o a = true)
  rw [h, Fintype.card_coe] at le
  calc 2 * n * k = n * 2 * k := by ring
    _ ≤ K.card := le

end Book

section Form

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
  [∀ g, DecidableEq (Record g)]

/-- **8. K1 on an occupant of B06.** Its occupant `o` has a whole protocol `p` of its original joint class that draws
its entire family, inside the budget (sentences 1 to 4 and 9). Let its context be held rings, `n` and one more; let the
outputs be listed, each by whichever of its sides (`s`); let its distinctions be everything its context distinguishes,
each output having a state on its other side (B02); and let the holds keep K1's table, in whatever book `B` the table is read. Then on
that one protocol's own records:
 the outputs are the readings against ring 0, and members of its family; each is irreducibly joint, a relation of two
 rings; the table is `epsilon k` times the occupant's score of the numbers so read, and meets K1's typed hypotheses; and
 `2 n k epsilon` is inside the capacity. -/
theorem K1_on_an_occupant_of_B06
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
    (unmarked : ∀ i, ∃ x, (out i).1 (APFB01.physicalClass _ x) = false)
    (B : Finset (Record o.1))
    (hB : ∀ T : Finset (Fin n × Bool), sourceNeeds (keptByProtocol protocols keptFrag o.1) (sufficient o.1)
      (usesToRealize o.1) (T.image out) ⊆ (↑B : Set (Record o.1)))
    (keeps : HoldsKeep (partyScore (fun _ : ↥B => epsilon o.1)
      (outKeeps (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) out B))) :
        (∀ i x, (out i).1 (APFB01.physicalClass _ x) = xor (readAgainst (rings x) i) (s i)) ∧
        (∀ i, out i ∈ o.2.carried) ∧
        (∀ i, JointByTheTie (fun (q : Fin (n + 1) × Bool) x => rings x q) allowsMarked o.2.carried
          {(0, false), (0, true), (i.1.succ, false), (i.1.succ, true)}
          (fun x => (out i).1 (APFB01.physicalClass _ x))) ∧
        ∃ k : ℕ, 1 ≤ k ∧ epsilon o.1 * (2 * n * k : ℕ) ≤ C o.1 ∧
          let K := keptByFragments keptFrag o.1 p.val.2
          let F := recordForm (fun _ : ↥K => epsilon o.1)
            (partyMark (outKeeps (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) out K))
          (∀ x y, F (phases fun i => xor ((out i).1 (APFB01.physicalClass _ x)) (s i))
              (phases fun i => xor ((out i).1 (APFB01.physicalClass _ y)) (s i)) =
            epsilon o.1 * k * score (phases (readAgainst (rings x))) (phases (readAgainst (rings y)))) ∧
          MeetsK1 F (epsilon o.1 * k) := by
  obtain ⟨q₀, none⟩ := h8 o.1
  obtain ⟨pos, bill⟩ := h7 o.1
  have mem : ∀ i, out i ∈ o.2.carried := fun i => whole _ (tst i)
  have rd : ∀ i x, (out i).1 (APFB01.physicalClass _ x) = xor (readAgainst (rings x) i) (s i) := fun i x =>
    a_listed_output_is_the_output_read_against_one_ring hr _ i (s i) (listed i) x
  have apart : ∀ i, ∃ x x', (out i).1 (APFB01.physicalClass _ x) ≠ (out i).1 (APFB01.physicalClass _ x') := fun i => by
    obtain ⟨x, hx⟩ := unmarked i
    obtain ⟨y, hy⟩ := Quot.exists_rep o.2.carrier
    refine ⟨y, x, ?_⟩
    have e : (out i).1 (APFB01.physicalClass _ y) = true := by
      have := o.2.active _ (mem i)
      rw [← hy] at this
      exact this
    rw [e, hx]; simp
  refine ⟨rd, mem, fun i => a_listed_output_is_a_relation_of_two_rings hr o.2 (out i) (mem i) i (s i) (rd i) (apart i), ?_⟩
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
  obtain ⟨k, hk, size, form⟩ := n_rings_read_need_two_n_records _ (epsilon o.1) pos _ own keepsK
  have posk : 0 < epsilon o.1 * (k : ℝ) := mul_pos pos (by exact_mod_cast hk)
  obtain ⟨b1, b2, b3, b4⟩ := a_positive_multiple_of_the_score_meets_K1 _ _ posk form
  refine ⟨k, hk, ?_, fun x y => ?_, form, b1, b2, b3, b4, fun r θ hθ => the_boundary_role_exchange_is_the_identity r θ hθ⟩
  · obtain ⟨_, _, _, _, x, _, adm⟩ := h14
    calc epsilon o.1 * ((2 * n * k : ℕ) : ℝ) ≤ epsilon o.1 * ((keptByFragments keptFrag o.1 p.val.2).card : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast size) pos.le
      _ = (calibration o.1 (resource o.1 p.val) : ℝ) := (bill p.val).symm
      _ ≤ C o.1 := by exact_mod_cast adm
  · have back : ∀ z, (fun i => xor ((out i).1 (APFB01.physicalClass _ z)) (s i)) = readAgainst (rings z) := fun z =>
      funext fun i => by rw [rd i z, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    rw [form, back, back]

/-- **9. K1 on the occupant B06 supplies:** 8, for the occupant that B06's first nine sentences say there is. -/
theorem K1_on_the_occupant_B06_supplies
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
    (h : Sentences1To9 step resource calibration C D protocols J actualJoint keptFrag sufficient usesToRealize tested
      epsilon) :
    ∃ o p, Sentences1To4 step resource calibration C D protocols J actualJoint o p ∧
      Sentence9 step resource calibration C D protocols keptFrag sufficient usesToRealize tested o p ∧
      ∀ [DecidableEq (Task (Cont step resource calibration C o.1) (D o.1))] (n : ℕ) (rings : Raw o.1 → Outs (n + 1))
    (_ : IsHeldRings (Cont step resource calibration C o.1) (D o.1) rings)
    (out : Fin n × Bool → Task (Cont step resource calibration C o.1) (D o.1)) (s : Fin n × Bool → Bool)
    (_ : ∀ i x, rings x (0, false) = false → rings x (0, true) = false →
      (out i).1 (APFB01.physicalClass _ x) = xor (rings x (i.1.succ, i.2)) (s i))
    (_ : ∀ i, tested o.1 (out i)) (_ : IsEverything (tested o.1) o.2)
    (_ : ∀ i, ∃ x, (out i).1 (APFB01.physicalClass _ x) = false)
    (B : Finset (Record o.1))
    (_ : ∀ T : Finset (Fin n × Bool), sourceNeeds (keptByProtocol protocols keptFrag o.1) (sufficient o.1)
      (usesToRealize o.1) (T.image out) ⊆ (↑B : Set (Record o.1)))
    (_ : HoldsKeep (partyScore (fun _ : ↥B => epsilon o.1)
      (outKeeps (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) out B))),
        (∀ i x, (out i).1 (APFB01.physicalClass _ x) = xor (readAgainst (rings x) i) (s i)) ∧
        (∀ i, out i ∈ o.2.carried) ∧
        (∀ i, JointByTheTie (fun (q : Fin (n + 1) × Bool) x => rings x q) allowsMarked o.2.carried
          {(0, false), (0, true), (i.1.succ, false), (i.1.succ, true)}
          (fun x => (out i).1 (APFB01.physicalClass _ x))) ∧
        ∃ k : ℕ, 1 ≤ k ∧ epsilon o.1 * (2 * n * k : ℕ) ≤ C o.1 ∧
          let K := keptByFragments keptFrag o.1 p.val.2
          let F := recordForm (fun _ : ↥K => epsilon o.1)
            (partyMark (outKeeps (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) out K))
          (∀ x y, F (phases fun i => xor ((out i).1 (APFB01.physicalClass _ x)) (s i))
              (phases fun i => xor ((out i).1 (APFB01.physicalClass _ y)) (s i)) =
            epsilon o.1 * k * score (phases (readAgainst (rings x))) (phases (readAgainst (rings y)))) ∧
          MeetsK1 F (epsilon o.1 * k) := by
  obtain ⟨⟨o, p, h14, h9⟩, h5, _, h7, h8⟩ := h
  refine ⟨o, p, h14, h9, ?_⟩
  intro _ n rings hr out s listed tst whole unmarked B hB keeps
  exact K1_on_an_occupant_of_B06 step resource calibration C D protocols J actualJoint keptFrag sufficient usesToRealize
    tested epsilon h5 h7 h8 o p h14 h9 n rings hr out s listed tst whole unmarked B hB keeps

/-- **10. The occupant B06 supplies sits where there is a spare ring.** Its family is not empty (sentence 2), and each
distinction has a state on either side (B02). So where its context is held rings, there are at least two. -/
theorem B06s_occupant_sits_where_there_are_two_rings {X Q : Type*} {Cont : X → Q → Prop}
    {D : Set (APFB01.PhysicalState Cont → Bool)} {N : ℕ} {rings : X → Outs N} (hr : IsHeldRings Cont D rings)
    (a : OriginalAlignment Cont D) (ne : a.carried.Nonempty)
    (both : ∀ t ∈ D, ∀ b, ∃ x, t (APFB01.physicalClass Cont x) = b) : 2 ≤ N := by
  obtain ⟨t, _⟩ := ne
  obtain ⟨x, hx⟩ := both t.1 t.2 true
  obtain ⟨y, hy⟩ := both t.1 t.2 false
  exact what_distinguishes_anything_has_two_rings hr t.1 t.2 x y (by rw [hx, hy]; simp)

end Form

end APFSib.K1Finish
