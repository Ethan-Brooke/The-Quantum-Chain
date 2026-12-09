import SpectatorParity
import WriterIdentity

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3
open APFOne.TurnWriter APFOne.WriterIdentity

namespace APFOne.RemoteRepair

private theorem word_preserves_mono {g h : Ctx} (w : Word Fr g h) (x : St g) (y : St h)
    (hm : Mono x) (run : Executes step w x y) : Mono y := by
  induction w with
  | nil => exact run ▸ hm
  | cons f w ih =>
    obtain ⟨z,⟨_,rfl⟩,tail⟩ := run
    exact ih (act f x) y (mono_act f x hm) tail

private theorem writing_localizes {g h : Ctx} (f : Fr g h) (x : St g) (r : GridRec)
    (hit : fragmentWriter f = some r) : Mono (act f x) := by
  cases f with
  | grid b gf =>
    cases gf <;> simp [fragmentWriter,gridWriter] at hit
    exact mkPair_mono _ b _ _ x
  | marks | knockBoth => contradiction

/-- A real occurrence anywhere in an original executed word forces the final
first-way support onto a single spatial parity, at any price or context. -/
theorem after_a_writer_only_one_parity {g h : Ctx} (w : Word Fr g h) (x : St g) (y : St h)
    (r : GridRec) (appears : containsWriter r w) (run : Executes step w x y) : Mono y := by
  induction w with
  | nil => exact False.elim appears
  | cons f w ih =>
    obtain ⟨z,⟨_,rfl⟩,tail⟩ := run
    rcases appears with hit | later
    · exact word_preserves_mono w _ y (writing_localizes f x r hit) tail
    · exact ih _ y later tail

/-- The target has the same paid book as the named three-task initial state.
From any original preparation missing the designated token, every possible
history misses its physical class. The two sites have opposite spatial parity. -/
theorem no_missing_history_to_two_site_carrier (C : NNReal) (hC : 1 ≤ C) (p q : V3)
    (different : parity p ≠ parity q) {g : Ctx} (w : Word Fr g gTwo) (x : St g) (y : St gTwo)
    (absent : x.1.1 (pairKey p) = false) (run : Executes step w x y) :
    InClass C gTwo y ≠ InClass C gTwo (target p q) := by
  intro same
  have served : InClass C gTwo (target p q) (pKeepTwo p).val :=
    ⟨⟨_,(ServingMotion.executes_iff p _ _).mpr ⟨decide_eq_true rfl,rfl⟩⟩,
      (ServingMotion.admitted_from_start C hC p Finset.univ).2⟩
  rw [← same] at served
  obtain ⟨⟨z,suffix⟩,_⟩ := served
  have now := ((ServingMotion.executes_iff p y z).mp suffix).1
  have ever := (endpoint_flag_iff w x y (0,0) p false run).mp now
  change x.1.1 (pairKey p) = true ∨ _ at ever
  rw [absent] at ever
  have localized := after_a_writer_only_one_parity w x y (pairKey p)
    (ever.resolve_left (by decide)) run
  have tests := target_accepts_both C hC p q different
  rw [← same] at tests
  exact mono_excludes_two_probes C hC p q different y localized tests

/-- Concrete neighbouring sites witness the obstruction. The universal word
statement includes the literal mate of this target and all other missing starts. -/
theorem neighbouring_sites (C : NNReal) (hC : 1 ≤ C) :
    let p : V3 := ⟨0,0,0⟩
    let q : V3 := ⟨1,0,0⟩
    ∀ {g : Ctx} (w : Word Fr g gTwo) (x : St g) (y : St gTwo),
      x.1.1 (pairKey p) = false → Executes step w x y →
        InClass C gTwo y ≠ InClass C gTwo (target p q) := by
  intro p q g w x y absent he
  exact no_missing_history_to_two_site_carrier C hC p q (by decide) w x y absent he

#print axioms neighbouring_sites

#print axioms after_a_writer_only_one_parity
#print axioms no_missing_history_to_two_site_carrier
end APFOne.RemoteRepair
