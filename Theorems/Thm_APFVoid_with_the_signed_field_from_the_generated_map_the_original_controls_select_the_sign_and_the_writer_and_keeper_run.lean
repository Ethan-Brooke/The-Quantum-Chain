/-
name: APFVoid_with_the_signed_field_from_the_generated_map_the_original_controls_select_the_sign_and_the_writer_and_keeper_run
title: With the signed field from the generated map, the original controls select the sign and the writer and keeper run
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. One calibration from any memory; the display selects the map; the two active settings write 4 and -4 with the full task; the
    others leave the writer shut.
note: The map is taken as the starting room of the service. That it is one paid protocol is not shown. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheGeneratedMapSelectedByTheDisplay
import Theorems.Thm_APFVoid_the_ring_of_maps_made_from_the_grids_own_words_contains_the_mounted_inlet_on_every_field_and_no_single_word_does_it
import Definitions.Def_APFVoid_TheInletAsASumOfWordMapsForEachSetting

set_option autoImplicit false

namespace Astra.WordService093

open APFPaper1.Continuation APFPaper6 APFOne

open TicksBeforePair (site)

open TurnWriter (writer)

open TwoWaysGrid (zeroJ)

open PortFlight093 (seed writerAt)

open PortDelivery093 (start finish service)

open PortSettings093 (tune tuned)

open InletControl093 (stage panel command setting)

open Seeker.Dispatch (Room)

open Seeker.Lineage091 (atSix91)

open Seeker.Derivation (sameWord)

theorem controlled (m : Seeker.Contact.Memory) (C : NNReal) (hr : Respects C) :
    ∃ n : Fin 4, ∀ k : Fin 4, let w := (tune n).append (stage k)
      let y := panel k (tuned n (start m))
      let z := readPanel y
      Executes step w (start m) y ∧ y.1.2 = seed ∧ command y = setting k ∧
      WordTransport093.InRing (WordInlet093.fieldMap (command y)) ∧
      z.1.2 = InletRelay093.goalField (setting k) ∧
      Executes step Seeker.Coupling.motion z (atSix91 z) ∧
      (runs (writer site) (atSix91 z) ↔ setting k ≠ .bypass) ∧
      (setting k ≠ .bypass → Executes step sameWord.val.2 z (finish z) ∧ Seeker.Return.satisfies C hr (finish z)) := by
  obtain ⟨n,ctrl⟩ := InletControl093.controls m
  refine ⟨n,?_⟩; intro k w y z
  obtain ⟨go,_,orig,tag⟩ := ctrl k
  have yF : y.1.2 = seed := congrArg Prod.snd orig
  have out : z.1.2 = WordInlet093.fieldMap (setting k) seed := by
    change WordInlet093.fieldMap (command y) y.1.2 = _
    rw [tag,yF]
  have gate : writerAt 2 z.1.2 ≠ zeroJ ↔ setting k ≠ .bypass := by
    rw [out,(WordInlet093.onOriginal _).2.2]
    cases setting k <;> decide +kernel
  exact ⟨go,yF,tag,WordInlet093.generated _,out.trans (WordInlet093.onOriginal _).1,
    (Seeker.Lineage091.sixRuns91 _ _).1.mpr rfl,gate,fun h => service C hr z (gate.mpr h)⟩

end Astra.WordService093
