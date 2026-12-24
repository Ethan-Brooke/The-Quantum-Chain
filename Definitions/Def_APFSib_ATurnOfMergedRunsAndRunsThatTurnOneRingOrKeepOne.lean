/-
name: APFSib_ATurnOfMergedRunsAndRunsThatTurnOneRingOrKeepOne
title: A turn of merged runs and runs that turn one ring or keep one
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: andThen, turn, UN, Seqs, at_, keepsRing, turnsOnly, knock, signed, copies', many', bothCrossed. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheOutputsTwoSettledFormsHaveAlikeAndK1InLinesCrossed
import Definitions.Def_APFSib_FormalSumsOfRunsWhatIsLostOfThemAndK2InLinesCrossed
import Theorems.Thm_APFSib_K1_holds_in_lines_crossed_on_the_occupant_drawn_in_marks_where_two_settled_forms_are_compared_by_a_bill_less_half_of_the_full_one
import Theorems.Thm_APFSib_K2_holds_in_lines_crossed_and_runs_merged_that_nothing_tells_apart_are_those_with_one_matrix_and_a_share_of_whole_bills_is_a_state_read_on_an_effect

set_option autoImplicit false

namespace APFSib.Lines

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K3OnTheOccupant APFSib.DrawnOccupant Filter Topology

variable {n : ℕ} {eps : ℝ} {T : Outs n → DataRun n}

/-- `S` first, and then `S'` -/
def andThen (S S' : List (DataRun n)) : List (DataRun n) := through S' S [nothing]

/-- **its turn** -/
noncomputable def turn (L : ℕ) (S : List (DataRun n)) : Mt n := (L : ℝ)⁻¹ • num S

/-- the unitary maps -/
abbrev UN (n : ℕ) : Type := ↥(unitaryGroup (Fin n) ℂ)

/-- sequences in a group of unitary maps that settle, member by member a group -/
def Seqs (H : Subgroup (UN n)) : Subgroup (ℕ → UN n) where
  carrier := {s | (∀ k, s k ∈ H) ∧ ∃ V : UN n, Tendsto s atTop (𝓝 V)}
  one_mem' := ⟨fun _ => H.one_mem, 1, tendsto_const_nhds⟩
  mul_mem' := fun ⟨a, V, hV⟩ ⟨b, W, hW⟩ => ⟨fun k => H.mul_mem (a k) (b k), V * W, hV.mul hW⟩
  inv_mem' := fun ⟨a, V, hV⟩ => ⟨fun k => H.inv_mem (a k), V⁻¹, tendsto_subtype_rng.2 ((continuous_star.tendsto _).comp (tendsto_subtype_rng.1 hV))⟩

/-- where one settles -/
noncomputable def at_ (H : Subgroup (UN n)) : Seqs H →* UN n where
  toFun s := s.2.2.choose
  map_one' := tendsto_nhds_unique (1 : Seqs H).2.2.choose_spec (tendsto_const_nhds (x := (1 : UN n)))
  map_mul' s t := tendsto_nhds_unique (s * t).2.2.choose_spec (s.2.2.choose_spec.mul t.2.2.choose_spec)

/-- the maps that keep ring `r` to itself, and those that turn ring `r` and nothing else -/
def keepsRing (r : Fin n) : Subgroup (UN n) where
  carrier := {V | ∃ z : ℂ, (V : Mt n) *ᵥ Pi.single r 1 = z • Pi.single r 1}
  one_mem' := ⟨1, by rw [one_smul]; exact one_mulVec _⟩
  mul_mem' := fun {V W} ⟨z, hz⟩ ⟨w, hw⟩ => ⟨w * z, by
    show ((V : Mt n) * (W : Mt n)) *ᵥ _ = _
    rw [← mulVec_mulVec, hw, mulVec_smul, hz, smul_smul]⟩
  inv_mem' := fun {V} ⟨z, hz⟩ => by
    have u : (V : Mt n)ᴴ * (V : Mt n) = 1 := mem_unitaryGroup_iff'.1 V.2
    have a : z • ((V : Mt n)ᴴ *ᵥ (Pi.single r 1 : Fin n → ℂ)) = Pi.single r 1 := by rw [← mulVec_smul, ← hz, mulVec_mulVec, u, one_mulVec]
    have ne : z ≠ 0 := by rintro rfl; have := congrFun a r; simp at this
    exact ⟨z⁻¹, by
      show (V : Mt n)ᴴ *ᵥ _ = _
      rw [← a, smul_smul, inv_mul_cancel₀ ne, one_smul, a]⟩

def turnsOnly (r : Fin n) : Subgroup (UN n) where
  carrier := {V | ∃ z : ℂ, (V : Mt n) = turnOne r z}
  one_mem' := ⟨1, by simp [turnOne]⟩
  mul_mem' := fun {V W} ⟨z, hz⟩ ⟨w, hw⟩ => ⟨z * w, by
    show ((V : Mt n) * (W : Mt n)) = _
    rw [hz, hw, turnOne, turnOne, turnOne, diagonal_mul_diagonal]; congr 1; funext s; by_cases h : s = r <;> simp [h]⟩
  inv_mem' := fun {V} ⟨z, hz⟩ => ⟨star z, by
    show (V : Mt n)ᴴ = _
    rw [hz, turnOne, turnOne, diagonal_conjTranspose]; congr 1; funext s; by_cases h : s = r <;> simp [h]⟩

/-- the common knock: every data ring's own line, crossed once -/
abbrev knock (n : ℕ) : DataRun n := allOnce n

/-- the signed count of ring `r`'s first output over a family -/
noncomputable def signed (r : Fin n) (P : Fam n) : ℝ := signedCount r (P.map data)

/-- `k` copies of runs merged, or of a family -/
def copies' (k : ℕ) (S : List (DataRun n)) : List (DataRun n) := (List.replicate k S).flatten

def many' (k : ℕ) (P : Fam n) : Fam n := (List.replicate k P).flatten

/-- the reference ring's own line crossed `a` times, and every data ring's `b` times, for each `a` of `A` and `b` of `B` -/
def bothCrossed (A B : List ℕ) (P : Fam n) : Fam n :=
  A.flatMap fun a => B.flatMap fun b => P.map (crossed (List.replicate a (Sum.inl 0) ++ (List.replicate b (knock n).lines).flatten))

end APFSib.Lines
