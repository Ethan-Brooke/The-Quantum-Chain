/-
name: APFAuditor_K1_on_the_occupants_own_protocol_where_the_outputs_are_tested_members_of_its_family_and_the_holds_keep_the_table_on_its_own_records
title: K1 on the occupant's own protocol, with all needs met on that protocol's own records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 249, Closet branch auditor/249-4a09504a, 21 December 2026, private research; carried on her yes of Auditor
 250 and record 196. Imports are pointed at the rows on the tree. The reserved bound name is renamed Uses. No statement
 is changed.
status: PROVED (standard axioms), conditional as stated.
statement: in words.
 1. A protocol that serves a whole family keeps what every part of that family needs.
 2. Where the outputs of n held rings are tested members of the family one protocol serves, each distinction has one
    record, some protocol draws nothing, the unit is positive, and the holds keep the table on that protocol's own
    records, the table is a positive whole multiple of the unit times the occupant's score and meets K1's typed
    hypotheses.
 3. From the form of B06 of 28 November: there is an actual joint alignment whose whole family one admitted protocol of
    the original joint class draws, at its whole bill, every part drawn alone; and for any n outputs that are tested
    members of that family, 2 holds on that same protocol, if the holds keep its table.
note: It repairs builder 588, whose tasks were not tied to the one served family. STILL SUPPLIED: that the outputs of
 the held rings, or their readings against one ring, are tested tasks of this family; and that the holds keep the signed
 table on its records. No reference ring is derived. It imports the form of B06 of 28 November, and only what that form
 shares with sentences 1 to 9 of row 3761 is used. K1 stays open.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFBuilder_a_reading_of_held_rings_the_common_knock_does_not_change_is_the_reading_against_one_ring_and_on_one_ring_alone_nothing_is_read

set_option autoImplicit false

namespace Auditor249
open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1
open APFBuilder.K1OnHeldRings APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout
open APFOccupant.RingWords APFOccupant.RingWordsSpread

variable {n : ℕ}
variable {Dn Pr Rec : Type*} [DecidableEq Dn] {M : Pr → Set Rec}
  {A : Pr → Set Rec → Dn → Prop} {Uses : Pr → Dn → Set Rec → Prop}

/-- One server of the full family pays for a cover of the needs of every subfamily. -/
theorem cover {p : Pr} {S : Finset Dn} (hp : SourceServes M A Uses p S)
    (out : Fin n × Bool → Dn) (hm : ∀ i, out i ∈ S) (T : Finset (Fin n × Bool)) :
    sourceNeeds M A Uses (T.image out) ⊆ M p := by
  intro a ha
  apply ha p
  intro d hd
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
  exact hp _ (hm i)

/-- With the actual full server, K can be its own record set, including records first
    needed by a joint test. HoldsKeep is on ruling B's typed table on that K. -/
theorem wholeServer {p : Pr} {S : Finset Dn} (hp : SourceServes M A Uses p S)
    {test : Dn → Prop} (one : OneRecordEach M A Uses) {q₀ : Pr}
    (none : DrawsExactly M A Uses test q₀ ∅) (eps : ℝ) (pos : 0 < eps)
    (out : Fin n × Bool → Dn) (hm : ∀ i, out i ∈ S) (hd : ∀ i, test (out i))
    (K : Finset Rec) (hK : (↑K : Set Rec) = M p)
    (hH : HoldsKeep (partyScore (fun _ : ↥K => eps) (outKeeps M A Uses out K))) :
    ∃ k : ℕ, 1 ≤ k ∧
      let F := recordForm (fun _ : ↥K => eps) (partyMark (outKeeps M A Uses out K))
      (∀ e p : Fin n → ℂ, F e p = eps * k * score e p) ∧
      IsBilinear F ∧ IsNondegenerate F ∧ FaithfulNonnegDiagonal F (LinearEquiv.refl ℝ (Fin n → ℂ)) ∧
      (∀ r, Linearizes (fun v w => eps * k * wordScore r v w) (runClass r) (runClass r) F) ∧
      ∀ (r : Fin n) (θ : (Fin n → ℂ) ≃ₗ[ℝ] (Fin n → ℂ)), (∀ w, θ (runClass r w) = runClass r w) →
        θ = LinearEquiv.refl ℝ (Fin n → ℂ) := by
  have hk : ∀ i, sourceNeeds M A Uses {out i} ⊆ ↑K := by
    intro i
    rw [hK]
    simpa using cover hp out hm {i}
  obtain ⟨k,hk',heq,hb,hn,hf,hl⟩ :=
    K1_on_held_rings_from_the_records one none out hd K hk eps pos hH
  exact ⟨k,hk',heq,hb,hn,hf,hl,fun r θ h => the_boundary_role_exchange_is_the_identity r θ h⟩

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
  [∀ g, DecidableEq (Record g)]

/-- Keep the original joint, exact full task, continuation, resource and every-part
    property. A reference-indexed interpretation as tested tasks of THIS family,
    with signed holds for THIS table, remains conditional. -/
theorem onTheOriginalProtocol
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
    (hB06 : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J actualJoint keptFrag
      sufficient usesToRealize tested epsilon) :
    ∃ o ∈ actualJoint, o.2.carried.Nonempty ∧
      originalCost (J o.1) (fun p => resource o.1 p.val) (calibration o.1) o.2.carried ≤ (C o.1 : ENNReal) ∧
      ∃ p ∈ J o.1 o.2.carried,
        (∃ x : Raw o.1, Cont step resource calibration C o.1 x p.val) ∧
        let K := keptByFragments keptFrag o.1 p.val.2
        let M := fun q : {p // p ∈ protocols o.1} => (↑(keptByFragments keptFrag o.1 q.val.2) : Set (Record o.1))
        (calibration o.1 (resource o.1 p.val) : ℝ) = epsilon o.1 * (K.card : ℝ) ∧
        DrawsExactly M (sufficient o.1) (usesToRealize o.1) (tested o.1) p o.2.carried ∧
        EveryPartDrawnAlone M (sufficient o.1) (usesToRealize o.1) (tested o.1) o.2.carried ∧
        ∀ (_ : DecidableEq (Task (Cont step resource calibration C o.1) (D o.1)))
          (n : ℕ) (out : Fin n × Bool → Task (Cont step resource calibration C o.1) (D o.1)),
          (∀ i, out i ∈ o.2.carried) → (∀ i, tested o.1 (out i)) →
          (∀ T : Finset (Fin n × Bool), sourceNeeds M (sufficient o.1) (usesToRealize o.1) (T.image out) ⊆ (↑K : Set (Record o.1))) ∧
          (let params := outKeeps M (sufficient o.1) (usesToRealize o.1) out K
           HoldsKeep (partyScore (fun _ : ↥K => epsilon o.1) params) →
           ∃ k : ℕ, 1 ≤ k ∧
             let F := recordForm (fun _ : ↥K => epsilon o.1) (partyMark params)
             (∀ e p : Fin n → ℂ, F e p = epsilon o.1 * k * score e p) ∧
             IsBilinear F ∧ IsNondegenerate F ∧ FaithfulNonnegDiagonal F (LinearEquiv.refl ℝ (Fin n → ℂ)) ∧
             (∀ r, Linearizes (fun v w => epsilon o.1 * k * wordScore r v w) (runClass r) (runClass r) F) ∧
             ∀ (r : Fin n) (θ : (Fin n → ℂ) ≃ₗ[ℝ] (Fin n → ℂ)), (∀ w, θ (runClass r w) = runClass r w) →
               θ = LinearEquiv.refl ℝ (Fin n → ℂ)) := by
  obtain ⟨⟨o,ho,ne,bound,p,hp,hx,draw,parts⟩,hrec,_⟩ := hB06
  obtain ⟨one,_,pos,price,q₀,none⟩ := hrec o.1
  refine ⟨o,ho,ne,bound,p,hp,hx,price p.val,draw,parts,?_⟩
  intro eqD n out hm hd
  exact ⟨cover draw.1 out hm, wholeServer draw.1 one none _ pos out hm hd _ rfl⟩

end Auditor249
