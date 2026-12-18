/-
APF Foundation Ledger — private research, Seeker 259
name: APFSeeker_every_common_continuation_after_the_paid_write_has_the_same_admission
title: Every postwrite word has the same execution domain and the same original prefix admission
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, Source241, Arrival255, Start256 and Gate258.
statement: Every postwrite word has the same execution domain and the same original prefix admission. Original supplied world. Comparison through the original writer, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_complete_first_writes_have_the_same_entry_and_the_full_spent_union

set_option autoImplicit false

namespace Seeker.Write259

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Read246
open Seeker.Timing247 (onset captured observe tag enter)
open Seeker.Contact249
open Seeker.Origin248 (entrance earlierSign)
open Seeker.Ancestry250 (cutAt high)
open Seeker.Arrival255
open Seeker.Start256
open Seeker.Gate258 (lead arrive agrees)
open Seeker.Source241 (initial written)
open Seeker.Raw243 (reset resetRun)
open Seeker.Pair083 (named83)
open Seeker.Ancestry250 (gainFor)
open Seeker.Derivation (flatWrite)
open APFPaper6.TwoWays (Joint2)
open Seeker.RingTest (J)

theorem executions (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool)
    {g : Ctx} (v : Word Fr gTwo g) :
    (∃ y, Executes step v (record m i) y) ↔ ∃ y, Executes step v (flatWrite named83) y := by
  rw [(reached C hc hr m i).2]
  exact CornerScalar.word _ (nonzeroMultiplier m i) v _

theorem futures (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m n : Memory) (i j : Bool)
    {g : Ctx} (v : Word Fr gTwo g) :
    InClass C gTwo (src m) ⟨g,(toRecord m i).append v⟩ ↔
    InClass C gTwo (src n) ⟨g,(toRecord n j).append v⟩ := by
  rw [(paidFirst C hc hr m i).2.2.2.2 v,(paidFirst C hc hr n j).2.2.2.2 v,
    executions C hc hr m i v,executions C hc hr n j v]

theorem noPaidSeparator (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    {g : Ctx} (v : Word Fr gTwo g) :
    ¬ ∀ i, InClass C gTwo (src m) ⟨g,(toRecord m i).append v⟩ ↔ agrees (arrive m i) := by
  intro tests
  have e := (tests true).symm.trans ((futures C hc hr m m true false v).trans (tests false))
  exact iff_not_self (e.symm.trans (Gate258.changes m).2.2)

end Seeker.Write259
