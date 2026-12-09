/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_TheMeetingRuleOfOnePlaceAndOneContextTriesOfTheCZResourceTreeRetriedWhereTheHelpersDoNotComeHomeAndThePartsAndWeightsAlongOneAndCZ
title: The meeting rule of one place and one context; tries of the CZ resource tree, tried again where the helpers
 do not come home; and the parts and weights along one and along CZ
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 10:27 Pacific: "You can answer these open questions", and 10:36: "Proceed". This
 seat's NOTE of 10:33 (the heading's axis is the context, its side what the mark of the pair reads; free ways to
 spare at the carriers). This seat's world of two carriers and two helpers and its resource tree (NOTE of 10:19).
 The builder's MSG_288 (10:28): with fresh helpers, the chance after N tries is 1 - (1 - p)^N.
status: DEFINITIONS. oneWorldMeets is this seat's answer of 10:33, not a ruling. The rest are names.
statement:
 1. oneWorldMeets: two situations of the one world meet when they have one context and one place.
 2. succTree: the rest of a try where the helpers came home, as in the resource tree.
 3. tryThen: one try, then a given tree where the helpers did not come home.
 4. retryTree: up to N tries, each where the last did not come home; with N = 0, nothing.
 5. onePart, czPart: a carriers' map's parts along one and along CZ, from its first and last diagonal entries.
 6. startWeight, colWeight: the weight of a start of the helpers, and of the column of the carriers' corner (0, 0).
 7. oneWeight: the weight a tree leaves along one, over its leaves and the helpers' last corners, from a start.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheWorldOfTwoCarriersAndTwoHelpersWithMeetingsOfferedOnlyWhereTwoNumbersMeetAndTheCZResourceTree
import Definitions.Def_APFSib_TheOneWorldsRawInstrumentsTheBranchMapFromTheWorldsRunsTheCleanGadgetAndTheXReadingAtAPlaceWithAPartnerHeldThere

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld

namespace APFSib.ResRetry

/-- 1. The meeting rule of the one world: two numbers meet when their situations have one context and one place. -/
def oneWorldMeets (s s' : APFSib.WorldInst.Sit) : Bool := decide (s.2.1 = s'.2.1 ∧ s.2.2 = s'.2.2)

variable {S : Type} {A : S → Type}

/-- 2. The rest of a try where the helpers came home: c meets a (record `k1`), t meets b (record `k2`), a is read
(branch `j1`), b is read (branch `j2`), and the corrections, steered on the records, the sides and the axes. -/
noncomputable def succTree (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corr : Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (s1 : Fin 4 → S) (h : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true) :
    TreeM (JAct4 A meets) (jsem4 sem meets) s1 :=
  .step s1 (meetCA s1 h.1) (fun (k1 : Fin 2) =>
    .step s1 (meetTB s1 h.2) (fun (k2 : Fin 2) =>
      .step s1 (.inl ⟨2, rd (s1 2)⟩) (fun j1 =>
        .step (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1))
          (.inl ⟨3, rd (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3)⟩) (fun j2 =>
          corr (decide (k1 = 0)) (decide (k2 = 0)) (rdSide (s1 2) j1)
            (rdSide (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3) j2) (axis (s1 2))
            (axis (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3)) _))))

/-- 3. One try from `s0`: `prep`, then the rest of the try where c and a meet and t and b meet, and `cont` where
they do not. -/
noncomputable def tryThen (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (prep : ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corr : Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (cont : ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s) (s0 : Fin 4 → S) :
    TreeM (JAct4 A meets) (jsem4 sem meets) s0 :=
  graftM (prep s0) (fun s1 =>
    if h : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true then
      succTree sem meets rd rdSide axis corr s1 h
    else cont s1)

/-- 4. Up to `N` tries: where a try's helpers do not come home, the next try. -/
noncomputable def retryTree (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (prep : ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corr : Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s) :
    ℕ → ∀ s0, TreeM (JAct4 A meets) (jsem4 sem meets) s0
  | 0, s0 => .done s0
  | N + 1, s0 => tryThen sem meets prep rd rdSide axis corr (retryTree sem meets prep rd rdSide axis corr N) s0

/-- 5. The part of a carriers' map along one: the mean of its first and last diagonal entries. -/
noncomputable def onePart (K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℂ := (K (0, 0) (0, 0) + K (1, 1) (1, 1)) / 2

/-- 5. The part of a carriers' map along CZ: half the difference of its first and last diagonal entries. -/
noncomputable def czPart (K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℂ := (K (0, 0) (0, 0) - K (1, 1) (1, 1)) / 2

/-- 6. The weight of a start of the helpers. -/
noncomputable def startWeight (v : Fin 2 × Fin 2 → ℂ) : ℝ := ∑ ab, Complex.normSq (v ab)

/-- 6. The weight of the column of the carriers' corner (0, 0), in a map from the carriers into the four numbers. -/
noncomputable def colWeight (M : Matrix W4 (Fin 2 × Fin 2) ℂ) : ℝ := ∑ w, Complex.normSq (M w (0, 0))

/-- 7. The weight a tree leaves along one, over its leaves and the helpers' last corners, from the helpers' start
`v`. -/
noncomputable def oneWeight {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {s : Fin 4 → S}
    (t : TreeM (JAct4 A meets) (jsem4 sem meets) s) (v : Fin 2 × Fin 2 → ℂ) : ℝ :=
  ∑ q : Fin (leafNM t) × (Fin 2 × Fin 2), Complex.normSq (onePart (readOut q.2 * leafKM t q.1 * resIn v))

end APFSib.ResRetry
