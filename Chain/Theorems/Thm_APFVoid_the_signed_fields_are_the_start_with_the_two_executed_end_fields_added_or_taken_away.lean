/-
name: APFVoid_the_signed_fields_are_the_start_with_the_two_executed_end_fields_added_or_taken_away
title: The signed fields are the start with the two executed end fields added, or taken away
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Each heading's map on the start is the end field of its executed word.
 2. The +4 field is the start with both added, and the -4 field the start with both taken away.
note: The adding is record 207's; the two words are separate trials. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFVoid_each_headings_path_runs_as_a_paid_word_from_the_original_start_and_keeps_thirteen_addresses_sixteen_with_the_service
import Theorems.Thm_APFVoid_the_ring_of_maps_made_from_the_grids_own_words_contains_the_mounted_inlet_on_every_field_and_no_single_word_does_it
import Definitions.Def_APFVoid_EachHeadingsPathAsAGridWordFromTheOriginalStart
import Definitions.Def_APFVoid_TheInletAsASumOfWordMapsForEachSetting

set_option autoImplicit false

namespace Astra.WordReplay093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TicksBeforePair (site)

open Seeker.Ports093 (port93)

open PortFlight093 (seed)

open TwoWaysGrid (JField zeroJ onlyAtJ swapJ)

open GridK4 (fadd fneg atPair)

open WordTransport093 (branch transfer transportAt)

open WordBranches093 (original selected)

theorem branchField (h : Bool) :
    branch false h seed = onlyAtJ site (port93 true) (selected h) := by
  rw [WordTransport093.branchAt]
  funext p q
  by_cases hp : p=site
  · subst p
    cases h <;> by_cases eq : q=port93 true <;>
      simp [GridK4.exch,GridK4.single,GridK4.part,onlyAtJ,selected,eq,swapJ,TheK4Target.zero4,
        TwoWays.gainSecond,MarkWorld.partOn,zeroJ]
  · have blank := PortDelivery093.noHiddenPacket p (port93 false) (by simp [hp])
    cases h <;> by_cases eq : q=port93 true <;>
      simp [GridK4.exch,GridK4.single,GridK4.part,onlyAtJ,eq,hp,blank,swapJ,TheK4Target.zero4,zeroJ]

/-- On this launch there is no incoming right component. The complete signed
    maps reduce to the stationary launch plus or minus the two transported columns. -/
theorem stationary :
    fadd seed (transfer false seed) = InletRelay093.goalField .like ∧
    fadd seed (fneg (transfer false seed)) = InletRelay093.goalField .opposed := by
  have lhs (p : V3) (h : p≠site) : seed p (port93 false) = zeroJ :=
    PortDelivery093.noHiddenPacket _ _ (by simp [h])
  have grid (h : Bool) : (if h then fadd seed (transfer false seed) else fadd seed (fneg (transfer false seed))) =
      InletRelay093.goalField (if h then .like else .opposed) := by
    rw [← InletRelay093.exactField]
    funext p q
    by_cases r : q=port93 true
    · subst q
      by_cases a : p=site
      · subst p
        cases h <;> decide +kernel
      · cases h <;> simp [fadd,fneg,transportAt,lhs p a,InletRelay093.route,a,TheK4Target.jneg,
          TwoWays.jadd,TwoWays.jcmul,TwoWays.cmul,nadd,zeroJ]
    · have fixed (s : InletRelay093.Setting) : InletRelay093.route s seed p q = seed p q := by
        by_cases l : p=site ∧ q=port93 false
        · obtain ⟨rfl,rfl⟩ := l; exact (InletRelay093.reads s).2.1
        · exact InletRelay093.frame _ _ (by tauto)
      cases h <;> simp [fadd,fneg,transportAt,r,fixed,TheK4Target.jneg,TwoWays.jadd,TwoWays.jcmul,
        TwoWays.cmul,nadd,zeroJ]
  exact ⟨grid true,grid false⟩

theorem sameStart (m : Seeker.Contact.Memory) :
    ∃ a b, Executes step (original false true) (PortDelivery093.start m) a ∧
      Executes step (original false false) (PortDelivery093.start m) b ∧
      a.2 = m ∧ b.2 = m ∧
      fadd seed (fadd a.1.2 b.1.2) = InletRelay093.goalField .like ∧
      fadd seed (fneg (fadd a.1.2 b.1.2)) = InletRelay093.goalField .opposed := by
  obtain ⟨a,ga,ma,fa⟩ := WordBranches093.executesLeg true m
  obtain ⟨b,gb,mb,fb⟩ := WordBranches093.executesLeg false m
  refine ⟨a,b,ga,gb,ma,mb,?_⟩
  rw [fa,fb,← branchField true,← branchField false]
  exact stationary

end Astra.WordReplay093
