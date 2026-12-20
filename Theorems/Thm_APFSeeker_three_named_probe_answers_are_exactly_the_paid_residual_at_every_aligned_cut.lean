/-
APF Foundation Ledger — private research, Seeker 310
name: APFSeeker_three_named_probe_answers_are_exactly_the_paid_residual_at_every_aligned_cut
title: Three named probe answers are exactly the paid residual at every aligned cut
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, master 0d4007d, 308 and 309, Sib 019ccbb, Builder 536.
statement: Three named probe answers are exactly the paid residual at every aligned cut. Profiles from the specified original histories include spent keys. Test bits denote admission of separate words. No mandatory preparation or basis reduction is asserted.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_MovesAndProbesOnTheCompletePaidFinish
import Theorems.Thm_APFSeeker_three_fixed_cells_decode_every_aligned_pair_and_commute_with_both_independent_turns

set_option autoImplicit false

namespace Seeker.Probes310
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Service097 (LocalWord)
open Seeker.Held094 (setWord94 setMemory94)
open Seeker.Families090 (cellTest90)
open Seeker.RingTest (state)
open Seeker.Five097
open Seeker.Groups097 (entry97 members97 phaseClass97 exactClass97 total97 companions97)
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Note156 (numbers)
open Seeker.Persistence308
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Held094 (bits94 memory94)

open Seeker.Persistence309
open APFSib.Predictor
open APFSib.OriginalResidual

theorem priceThree {C : NNReal} (hc : 1 ≤ C) {hr : Respects C}
    {s : Room} {w : LocalWord} {z : Headings} (h : valid C hr s w z) :
    InClass C gTwo s ⟨gTwo,w⟩ ∧ (∀ ε, bill86 ε w = 3*ε) ∧
    (∀ q : WordFrom Fr gTwo, paid C s w q ↔
      (∃ t, Executes step q.2 (cut z) t) ∧
      calibration gTwo (keys ∪ resource gTwo q) ≤ cap C gTwo) := by
  refine ⟨⟨⟨_,h.1⟩,?_⟩,Service097.priced97 w h.2.1,fun q => spent h.1 h.2.1 q.1 q.2⟩
  change calibration gTwo (charge w) ≤ cap C gTwo
  rw [h.2.1]
  exact (ServingMotion.admitted_from_start C hc site Finset.univ).2


theorem answer {C : NNReal} (hc : 1 ≤ C) {hr : Respects C} {s : Room}
    {w : LocalWord} {z : Headings} (h : valid C hr s w z) (j : Cell) :
    let v := w.append (cellTest90 j)
    charge v = keys ∧ (∀ ε, bill86 ε v = 3*ε) ∧
    (paid C s w (offer j) ↔ showAt z j = true) ∧
    (paid C s w (offer j) → ∃ r, Executes step v s r ∧ satisfies C hr r ∧
      ∀ q : WordFrom Fr gTwo, paid C s v q ↔
        (∃ t, Executes step q.2 r t) ∧
          calibration gTwo (keys ∪ resource gTwo q) ≤ cap C gTwo) := by
  obtain ⟨pr,cost,ad,ok⟩ :=
    Service097.checked97 C hc hr s (mem z) w j h.1 h.2.1 h.2.2
  refine ⟨pr,cost,ad.trans (by rw [measured]),?_⟩
  intro yes
  obtain ⟨r,go,task⟩ := ok (ad.mp yes)
  exact ⟨r,go,task,fun q => spent go pr q.1 q.2⟩

theorem predicted {C : NNReal} (hc : 1 ≤ C) {hr : Respects C}
    {s : Room} {w : LocalWord} {z : Headings} (h : valid C hr s w z) (hz : aligned z) :
    paid C s w = menu C (bits z) := by
  funext q
  unfold menu
  rw [reconstruct z hz]
  exact propext ((priceThree hc h).2.2 q)

theorem threeIff {C : NNReal} (hc : 1 ≤ C) {hr : Respects C}
    {s t : Room} {w v : LocalWord} {z y : Headings}
    (h : valid C hr s w z) (g : valid C hr t v y) (hz : aligned z) (hy : aligned y) :
    (paid C s w = paid C t v ↔ bits z = bits y) ∧
    (paid C s w = paid C t v ↔ ∀ j : Cell, j = 0 ∨ j = 4 ∨ j = 13 →
      (paid C s w (offer j) ↔ paid C t v (offer j))) := by
  have back (e : bits z = bits y) : paid C s w = paid C t v := by
    rw [predicted hc h hz,predicted hc g hy,e]
  have read (j : Cell) (e : paid C s w (offer j) ↔ paid C t v (offer j)) :
      showAt z j = showAt y j :=
    Bool.eq_iff_iff.mpr (((answer hc h j).2.2.1.symm.trans e).trans (answer hc g j).2.2.1)
  constructor
  · refine ⟨fun e => ?_,back⟩
    exact Prod.ext (read 0 (by rw [e]))
      (Prod.ext (read 4 (by rw [e])) (read 13 (by rw [e])))
  · refine ⟨fun e j _ => by rw [e],fun f => back ?_⟩
    exact Prod.ext (read 0 (f 0 (Or.inl rfl)))
      (Prod.ext (read 4 (f 4 (Or.inr (Or.inl rfl)))) (read 13 (f 13 (Or.inr (Or.inr rfl)))))

theorem afterAny {C : NNReal} {s t : Room} {w v : LocalWord}
    (h : paid C s w = paid C t v) {k : Ctx} (q : Word Fr gTwo k) :
    residual step resource calibration (cap C) s (w.append q) =
    residual step resource calibration (cap C) t (v.append q) :=
  one_residual_stays_one_after_any_further_word step resource calibration (cap C) s t w v h q

end Seeker.Probes310
