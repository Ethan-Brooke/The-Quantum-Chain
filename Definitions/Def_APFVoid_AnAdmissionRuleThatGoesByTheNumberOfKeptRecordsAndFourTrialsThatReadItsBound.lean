/-
name: APFVoid_AnAdmissionRuleThatGoesByTheNumberOfKeptRecordsAndFourTrialsThatReadItsBound
title: An admission rule that goes by the number of kept records, and four trials that read its bound
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: definitions only.
statement: in words.
 raw, count: a word that can run, and how many records it keeps. ByCount, Sound, attained: the two conditions on a rule, and the counts it allows. freshStep, extended, observations: the original history, one more mark, and the two
 answers. tests, decode, OrderedRow, Border: the four trials and the reader.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheThreeRecordsOfTheOccupantAsOneRecordPartsAndFourFullHistories
import Theorems.Thm_APFVoid_on_a_full_original_history_whether_one_more_original_part_is_allowed_tells_exactly_whether_its_record_is_kept_and_four_full_histories_show_it

set_option autoImplicit false

namespace Astra.CapacityReadback097

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight APFPaper6

open APFOne.TicksBeforePair (site)

open APFOne.FirstPairRecord (start)

open Seeker.Contact (Memory)

open Seeker.RingTest (D)

open Seeker.Chain097 (history97)

open Seeker.Five097 (packed97)

open Seeker.Derivation (flatFinish)

open Astra.SaturatedHistories (LocalWord probe record)

abbrev Offer := WordFrom Fr gTwo

abbrev Room := St gTwo

abbrev Profile := Room → Offer → Prop

abbrev offer (w : LocalWord) : Offer := ⟨gTwo,w⟩

def raw (s : Room) (w : Offer) := ∃ z, Executes step w.2 s z

noncomputable def count (w : Offer) := (resource gTwo w).card

/-- The profile law uses only whole-history record order on executable words.
    In particular, it accepts an unlimited raw-execution profile as an instance. -/
def ByCount (A : Profile) :=
  ∀ {s t : Room} {u v : Offer}, A s u → raw t v → count v ≤ count u → A t v

def Sound (A : Profile) := ∀ s w, A s w → raw s w

def attained (A : Profile) (s : Room) : Set ℕ := {n | ∃ w, A s w ∧ count w = n}

def freshStep : Fr gTwo gTwo := .grid _ (.mk (0,0) true site true)

def extended (x y : D) : LocalWord := (history97 x y).append (.single freshStep)

def observations (A : Profile) (b : Bool) (m : Memory) (x y : D) :=
  A (start site b m) (offer (history97 x y)) ∧ ¬ A (start site b m) (offer (extended x y))

/-- Four alternatives from the very same launch. The first two select one and then
    both modulators. They use no grid read and run even when the pair book is blank. -/
def tests (x y : D) : Fin 4 → Offer := ![
  offer (probe .first), offer ((probe .first).append (probe .second)),
  offer (history97 x y), offer (extended x y)]

/-- Nothing numerical is passed to the decoder. none means all four trials fit. -/
def decode (answers : Fin 4 → Bool) : Option ℕ :=
  if (List.ofFn answers).all id then none else some ((List.ofFn answers).count true)

abbrev OrderedRow (a : Fin 4 → Bool) :=
  ∀ i j : Fin 4, i.val ≤ j.val → a j = true → a i = true

abbrev Border (a : Fin 4 → Bool) :=
  match decode a with
  | none => a 3 = true
  | some n => ∃ i : Fin 4, i.val = n ∧ a i = false ∧
      (n = 0 ∨ ∃ j : Fin 4, j.val + 1 = n ∧ a j = true)

instance (a : Fin 4 → Bool) : Decidable (Border a) := by
  unfold Border
  cases decode a <;> infer_instance

end Astra.CapacityReadback097
