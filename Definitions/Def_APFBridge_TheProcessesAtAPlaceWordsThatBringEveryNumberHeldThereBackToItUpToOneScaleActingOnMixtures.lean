/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFBridge_TheProcessesAtAPlaceWordsThatBringEveryNumberHeldThereBackToItUpToOneScaleActingOnMixtures
title: The bridge's processes at a place: lists of steps that bring every number held at the place back to it, up to one scale, read there, acting on the bridge's mixtures number by number
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 15:46 Pacific: "good proceed" (to item (vi), processes, next in
 Amendment F). Row 104's ProcessRep and Processes. The bridge of pass 282 (Def_APFBridge_OneWayAtAPlace...).
status: SUPPLIED. Names for the bridge's processes only; nothing here is derived. Which lists count as processes,
 and that a process is read back at its own place only, are this bridge's choices. Whatever a list leaves at other
 places is not read by the process.
statement: in words.
 1. sideOf: the side of each of a number's two complex parts, the part with the axis first.
 2. retMat L l p: the two-by-two matrix a list reads at p, on both sides, from e1 and from e2 held at p alone.
 3. Returns L p l: there is a whole number c above nought such that, from any number v held at p alone, the list
    leaves at p a number whose weight is c times the weight of v.
 4. Ret L p: the lists that do so.
 5. retAct L p l s: the mixture s with each of its numbers replaced by what the list leaves at p from that number
    held at p alone, its weight in the mixture kept. Its weight is c times the number's, so it is not nought.
 6. procs L p: these lists, so acting, as the processes of the bridge's fragment at p.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. Nothing here says a weight is a
 probability.
-/
import Definitions.Def_APFBridge_OneWayAtAPlaceAsPaper5sFragmentMixturesOfNumbersHeldThereAndWordsReadAtEveryPlaceAndSide

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFBridge

/-- 1. The side of each of a number's two complex parts. -/
def sideOf : Fin 2 → Bool := ![true, false]

/-- 2. The matrix a list reads at `p`, from a number held at `p` alone. -/
def retMat (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (p : V3) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => row L l p p (sideOf i) j

/-- 3. A list brings every number held at `p` back to `p`, up to one scale. -/
def Returns (L : APFOne.Quarter.LinksQ) (p : V3) (l : List APFOne.Mirror.OneStep) : Prop :=
  ∃ c : ℤ, 0 < c ∧ ∀ v : Num4,
    weight (APFOne.Mirror.runThrough L l (APFPaper6.MarkGrid.onlyAt p v) p) = c * weight v

/-- 4. The lists that do so. -/
abbrev Ret (L : APFOne.Quarter.LinksQ) (p : V3) : Type := {l : List APFOne.Mirror.OneStep // Returns L p l}

/-- 5. Such a list acting on a mixture, number by number, read back at `p`. -/
def retAct (L : APFOne.Quarter.LinksQ) (p : V3) (l : Ret L p) (s : Mix) : Mix :=
  ⟨s.1, ⟨fun i => ((s.2.1 i).1,
      APFOne.Mirror.runThrough L l.1 (APFPaper6.MarkGrid.onlyAt p (s.2.1 i).2) p),
    ⟨fun i => ⟨(s.2.2.1 i).1, by
      obtain ⟨c, hc, h⟩ := l.2
      rw [h]
      exact mul_ne_zero (ne_of_gt hc) (s.2.2.1 i).2⟩, s.2.2.2⟩⟩⟩

/-- 6. The bridge's processes at `p`. -/
def procs (L : APFOne.Quarter.LinksQ) (p : V3) : APFTarget.Processes (bridge L p) where
  Pr := Ret L p
  act := retAct L p

end APFBridge
