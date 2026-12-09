import MissingMate
import WriterIdentity

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3
open APFOne.TurnWriter

namespace APFOne.BookPersistence

/-- An existing entry survives all original fragments at every intermediate context. -/
theorem existing_pair_survives {g h : Ctx} (w : Word Fr g h) (x : St g) (y : St h)
    (c : GCtx) (p : V3) (u : Bool) (run : Executes step w x y)
    (present : x.1.1 (APFPaper6.TiedGrid.pairRec c p u) = true) :
    y.1.1 (APFPaper6.TiedGrid.pairRec c p u) = true :=
  (WriterIdentity.endpoint_flag_iff w x y c p u run).2 (Or.inl present)

/-- When the grid can afford one record the full three-record protocol itself detects
exactly the designated bit at any preparation in the original serving context. -/
theorem full_service_detects_bit (C : NNReal) (hC : 1 ≤ C) (p : V3) (z : St gTwo) :
    InClass C gTwo z (pKeepTwo p).val ↔ z.1.1 (pairKey p) = true := by
  constructor
  · rintro ⟨⟨y,run⟩,_⟩
    exact ((ServingMotion.executes_iff p z y).mp run).1
  · intro present
    exact ⟨⟨ServingMotion.finish z,(ServingMotion.executes_iff p z _).2 ⟨present,rfl⟩⟩,
      (ServingMotion.admitted_from_start C hC p Finset.univ).2⟩

/-- No original excursion from any state with this grid record can reach even the
physical class of a literal missing-bit preparation in the full serving context. -/
theorem missing_class_unreachable (C : NNReal) (hC : 1 ≤ C) {g : Ctx} (p : V3)
    (x : St g) (present : x.1.1 (pairKey p) = true) (t y : St gTwo)
    (w : Word Fr g gTwo) (run : Executes step w x y) :
    InClass C gTwo y (pKeepTwo p).val ∧
    ¬ InClass C gTwo (mate p t) (pKeepTwo p).val ∧
    APFB01.physicalClass (InClass C gTwo) y ≠ APFB01.physicalClass (InClass C gTwo) (mate p t) := by
  have serves := (full_service_detects_bit C hC p y).2
    (existing_pair_survives w x y (0,0) p false run present)
  have absent : (mate p t).1.1 (pairKey p) = false := Function.update_self ..
  have blocked : ¬ InClass C gTwo (mate p t) (pKeepTwo p).val := by
    intro h
    exact Bool.noConfusion (absent.symm.trans ((full_service_detects_bit C hC p _).1 h))
  refine ⟨serves,blocked,?_⟩
  intro same
  have equal := congrArg (Quot.lift (InClass C gTwo) (fun _ _ h => h)) same
  change InClass C gTwo y = InClass C gTwo (mate p t) at equal
  exact blocked (equal ▸ serves)

#print axioms existing_pair_survives
#print axioms full_service_detects_bit
#print axioms missing_class_unreachable
end APFOne.BookPersistence
