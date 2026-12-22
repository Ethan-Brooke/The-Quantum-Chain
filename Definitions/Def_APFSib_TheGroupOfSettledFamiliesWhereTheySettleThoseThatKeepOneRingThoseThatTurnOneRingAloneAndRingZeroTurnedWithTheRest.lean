/-
name: APFSib_TheGroupOfSettledFamiliesWhereTheySettleThoseThatKeepOneRingThoseThatTurnOneRingAloneAndRingZeroTurnedWithTheRest
title: The group of settled families, where they settle, those that keep one ring, those that turn one ring alone, and ring 0 turned with the rest
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K3 with the circle exact, Closet 9f074a614, 22 December 2026, on the author's word to him of 11:17, "Let's strengthen the weak spots, esp circle";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: definitions only.
statement: in words.
 1. Settled, settledAt: the families of loops that settle, as a group; and the unitary turn at which one settles.
 2. SettledAlone, SettledOne: those whose loops keep a ring to itself; and those whose loops turn one ring and leave the others.
 3. knockBoth, bothTurned: ring 0 knocked with the rings read; and ring 0 turned by one family of knocks and the rings read by another.
note: Definitions of the research files named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTableOfATurnsCompletedScoresAFamilyOfLoopsThatSettlesAndReadingsHeldSideBySide
import Theorems.Thm_APFSib_a_family_of_loops_settles_in_every_completed_score_exactly_when_what_it_does_settles_and_then_at_a_unitary_turn
import Theorems.Thm_APFSib_a_loop_is_one_closed_run_of_a_context_with_rings_for_each_member_and_that_run_walked_back_is_the_loop_walked_back
import Theorems.Thm_APFSib_K3_on_the_rebuilt_occupant_its_clauses_together_on_the_fragment_of_K1_and_K2_with_the_circle_read_to_any_fineness_as_a_closure
import Definitions.Def_APFSib_TheSignedCountOfOneRingWhatItsFirstOutputShowsTheTurnOfOneRingAndOneRingTurnedAgainstTheOthers
import Definitions.Def_APFSib_CayleysTurnOfAMatrixAndTheSetOfTurnsThatLoopsMake
import Definitions.Def_APFSib_TheGroupOfLoopsAFamilyTakenManyTimesAndACommonTurn
import Definitions.Def_APFSib_AFamilyWalkedBackOneFamilyAfterAnotherALoopAgainstItsReferenceAndTheTurnItMakes

set_option autoImplicit false

namespace APFSib.K3OnTheOccupant

section

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun Filter

variable {n : ℕ}

/-- **3. The settled families are a group,** loop after loop, member by member. -/
def Settled (n : ℕ) : Subgroup (ℕ → loopGroup n) where
  carrier := {s | Settles s}
  one_mem' := (settles_exactly_when_what_it_does_settles 1).2 ⟨1, tendsto_const_nhds⟩
  mul_mem' := by
    intro s t hs ht
    obtain ⟨Un, hU⟩ := (settles_exactly_when_what_it_does_settles s).1 hs
    obtain ⟨V, hV⟩ := (settles_exactly_when_what_it_does_settles t).1 ht
    exact (settles_exactly_when_what_it_does_settles _).2 ⟨Un * V, hU.mul hV⟩
  inv_mem' := by
    intro s hs
    obtain ⟨Un, hU⟩ := (settles_exactly_when_what_it_does_settles s).1 hs
    have c : Continuous fun M : Mt n => star M := continuous_star
    exact (settles_exactly_when_what_it_does_settles _).2 ⟨Un⁻¹, (c.tendsto _).comp hU⟩

/-- Where a settled family settles. -/
noncomputable def settledAt (n : ℕ) : Settled n →* Matrix.unitaryGroup (Fin n) ℂ where
  toFun s := ((settles_exactly_when_what_it_does_settles s.1).1 s.2).choose
  map_one' := by
    apply Subtype.ext
    have h := ((settles_exactly_when_what_it_does_settles (1 : Settled n).1).1 (1 : Settled n).2).choose_spec
    exact tendsto_nhds_unique h (tendsto_const_nhds (x := (1 : Mt n)))
  map_mul' s t := by
    apply Subtype.ext
    have h := ((settles_exactly_when_what_it_does_settles (s * t).1).1 (s * t).2).choose_spec
    have hs := ((settles_exactly_when_what_it_does_settles s.1).1 s.2).choose_spec
    have ht := ((settles_exactly_when_what_it_does_settles t.1).1 t.2).choose_spec
    exact tendsto_nhds_unique h (hs.mul ht)

/-- The settled families whose loops all keep ring `r` to itself. -/
def SettledAlone (r : Fin n) : Subgroup (Settled n) where
  carrier := {s | ∀ k, ∃ z : ℂ, doing s.1 k *ᵥ Pi.single r 1 = z • Pi.single r 1}
  one_mem' := fun k => ⟨1, by show (1 : Mt n) *ᵥ _ = _; rw [one_mulVec, one_smul]⟩
  mul_mem' := by
    intro s t hs ht k
    obtain ⟨z, hz⟩ := hs k
    obtain ⟨z', hz'⟩ := ht k
    refine ⟨z' * z, ?_⟩
    show (doing s.1 k * doing t.1 k) *ᵥ _ = _
    rw [← mulVec_mulVec, hz', mulVec_smul, hz, smul_smul]
  inv_mem' := by
    intro s hs k
    obtain ⟨z, hz⟩ := hs k
    have u : (doing s.1 k)ᴴ * doing s.1 k = 1 := mem_unitaryGroup_iff'.1 (s.1 k : Matrix.unitaryGroup (Fin n) ℂ).2
    refine ⟨star z, ?_⟩
    show (doing s.1 k)ᴴ *ᵥ _ = _
    have a : z • ((doing s.1 k)ᴴ *ᵥ (Pi.single r 1 : Fin n → ℂ)) = Pi.single r 1 := by
      rw [← mulVec_smul, ← hz, mulVec_mulVec, u, one_mulVec]
    have zz : star z * z = 1 := by
      have b := congrArg (fun v => star v ⬝ᵥ v) hz
      simp only [star_mulVec, star_smul, smul_dotProduct, dotProduct_smul] at b
      rw [dotProduct_mulVec, vecMul_vecMul, u, vecMul_one] at b
      simp at b
      rw [Complex.star_def, mul_comm]; exact b.symm
    calc (doing s.1 k)ᴴ *ᵥ (Pi.single r 1 : Fin n → ℂ) = (star z * z) • ((doing s.1 k)ᴴ *ᵥ Pi.single r 1) := by rw [zz, one_smul]
      _ = star z • Pi.single r 1 := by rw [← smul_smul, a]

end

section

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

noncomputable def knockBoth (a b : ℕ) : List (RMove (n + 1)) := (both_knocked a b).choose

/-- Ring 0 turned by the family `A`, and the rings read by the family `B`: every pair, on every preparation of the whole context. -/
noncomputable def bothTurned (A B : List ℕ) (P : List (Outs (n + 1))) : List (Outs (n + 1)) :=
  A.flatMap fun a => B.flatMap fun b => P.map (doneTo (holdsOf (knockBoth a b)))

end

end APFSib.K3OnTheOccupant
