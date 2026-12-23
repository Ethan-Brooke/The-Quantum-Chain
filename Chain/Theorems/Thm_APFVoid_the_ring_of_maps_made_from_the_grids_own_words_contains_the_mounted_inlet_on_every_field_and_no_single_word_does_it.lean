/-
name: APFVoid_the_ring_of_maps_made_from_the_grids_own_words_contains_the_mounted_inlet_on_every_field_and_no_single_word_does_it
title: The ring of maps made from the grid's own words contains the mounted inlet, on every field, and no single word does it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. For each setting a sum of composed word maps equals the mounted inlet, on every field, whatever stands in the other cells.
 2. On the 093 start it gives the signed fields and fixes the bare reference.
 3. No single executed word from the start gives either signed field.
note: In record 207's sense of generation. One paid operation that does the sum is not supplied. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheInletAsASumOfWordMapsForEachSetting
import Theorems.Thm_APFVoid_two_grid_words_of_twelve_hops_one_for_each_heading_added_carry_the_whole_joint_from_one_port_to_the_other
import Theorems.Thm_APFVoid_with_the_mounted_inlet_the_original_writer_and_keeper_run_on_both_signs_and_the_bill_is_five_just_when_the_inlet_adds_two_keys
import Definitions.Def_APFVoid_TheTwelveHopPathOfEachHeadingBetweenTheTwoPortsAndTheirSumAsAFieldMap
import Definitions.Def_APFVoid_WordsWithOneMountedInletAddedAndTheirKeptKeys

set_option autoImplicit false

namespace Astra.WordInlet093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open APFOne.TicksBeforePair (site)

open TwoWays (Joint2 jadd jquarter quarter jcmul cmul)

open TwoWaysGrid (JField zeroJ)

open GridK4 (fadd fneg atPair GenF)

open TheK4Target (GoesWith jneg)

open Seeker.Ports093 (port93)

open InletRelay093 (Setting route)

open WordTransport093 (transfer transportAt InRing)

private theorem turnLinear : GoesWith jquarter := by
  refine ⟨?_,fun _ => rfl⟩
  intro J K
  apply Prod.ext <;> apply Num4.ext <;> simp [jquarter,jadd,quarter,nadd] <;> ring

theorem generated (s : Setting) : InRing (fieldMap s) := by
  have keep (b : Bool) := GridK4.the_grids_own_words_generate_every_move_at_a_pair_of_places
    site (port93 b) id (show GoesWith id from ⟨fun _ _ => rfl,fun _ => rfl⟩)
  have turned := GridK4.the_grids_own_words_generate_every_move_at_a_pair_of_places
    site (port93 true) jquarter turnLinear
  have leftOut := GenF.add (GenF.add GenF.one (GenF.neg (keep true)))
    (GenF.comp (WordTransport093.generated true) turned)
  have rightOut := GenF.add (GenF.comp (WordTransport093.generated false) (keep false)) (GenF.neg turned)
  cases s
  · exact GenF.one
  · exact GenF.add leftOut rightOut
  · exact GenF.add leftOut (GenF.neg rightOut)

/-- The native word algebra supplies the complete earlier relay including
    reverse incidence and arbitrary spectator cells. -/
theorem exactMap (s : Setting) (F : JField) : fieldMap s F = route s F := by
  have rl : port93 true ≠ port93 false := by decide +kernel
  have lr := Ne.symm rl
  funext p q
  by_cases a : p=site
  · subst p
    by_cases l : q=port93 false
    · subst q
      cases s <;> apply Prod.ext <;> apply Num4.ext <;>
        simp [fieldMap,route,InletRelay093.output,InletRelay093.mix,InletRelay093.lane,MarkWorld.relay,
          transportAt,atPair,fadd,fneg,jadd,jneg,jquarter,jcmul,cmul,quarter,nadd,zeroJ,turnJ,turn_eq,lr] <;> ring
    · by_cases r : q=port93 true
      · subst q
        cases s <;> apply Prod.ext <;> apply Num4.ext <;>
          simp [fieldMap,route,InletRelay093.output,InletRelay093.mix,InletRelay093.lane,MarkWorld.relay,
            transportAt,atPair,fadd,fneg,jadd,jneg,jquarter,jcmul,cmul,quarter,nadd,zeroJ,turnJ,turn_eq,rl] <;> ring
      · cases s <;> apply Prod.ext <;> apply Num4.ext <;>
          simp [fieldMap,route,transportAt,atPair,fadd,fneg,jadd,jneg,jcmul,cmul,nadd,zeroJ,l,r]
  · cases s <;> apply Prod.ext <;> apply Num4.ext <;>
      simp [fieldMap,route,transportAt,atPair,fadd,fneg,jadd,jneg,jcmul,cmul,nadd,zeroJ,a,ite_self]

theorem onOriginal (s : Setting) :
    fieldMap s PortFlight093.seed = InletRelay093.goalField s ∧
    fieldMap s (Seeker.Coupling.source false) = Seeker.Coupling.source false ∧
    PortFlight093.writerAt 2 (fieldMap s PortFlight093.seed) = FixedControls093.kept (InletRelay093.amplitude s) := by
  simp only [exactMap]
  exact ⟨InletRelay093.exactField s,InletRelay093.referenceField s,(InletRelay093.reads s).2.2⟩

/-- Compare these very maps with an executed history from the original room. -/
theorem noSingleWord (m : Seeker.Contact.Memory) (s : Setting) (on : s ≠ .bypass) :
    ¬ ∃ (w : Seeker.Trial150.LocalWord) (y : Seeker.Dispatch.Room),
      APFPaper1.Continuation.Executes step w (PortDelivery093.start m) y ∧
      y.1.2 = fieldMap s PortFlight093.seed := by
  rw [(onOriginal s).1]
  exact InletTrial093.newPhysicalDuty m s on

end Astra.WordInlet093
