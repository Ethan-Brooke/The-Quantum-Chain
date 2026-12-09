import RemoteSwitch
import TaggedReturn

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFSib.Place APFSib.CZResource APFSib.MTree APFSib.WorldInst APFSib.WorldJoin
open APFOne.RegisterTransfer APFOne.CodedReceiver APFOne.PortExchange
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
namespace APFOne.AddressedExchange

abbrev Addr := V3 × V3
abbrev Values := TwoWays.Joint2 × TwoWays.Joint2

def data (k : Addr) (x : PairState) : Values := (x.1.1.2 k.1 k.2,x.2.1.2 k.1 k.2)
def put (k : Addr) (x : St gTwo) (j : TwoWays.Joint2) : St gTwo :=
  ((x.1.1,fun p q => if (p,q) = k then j else x.1.2 p q),x.2)
def patch (k : Addr) (x : PairState) (v : Values) : PairState :=
  (put k x.1 v.1,put k x.2 v.2)
def slot (k : Addr) (x : PairState) : PairState := patch k x (data k x).swap
def receiver : Addr := (SpatialReceiver.port,site)

private theorem data_patch (j k : Addr) (x : PairState) (v : Values) :
    data j (patch k x v) = if j = k then v else data j x := by
  cases j with
  | mk p q => by_cases same : (p,q) = k <;> simp [data,patch,put,same]

theorem action (j k : Addr) (x : PairState) :
    data j (slot k x) = if j = k then (data j x).swap else data j x := by
  rw [slot,data_patch]
  by_cases same : j = k <;> simp [same]

private theorem ext_pair {x y : PairState} (books : TaggedReturn.bookPair x = TaggedReturn.bookPair y)
    (marks : TaggedReturn.markPair x = TaggedReturn.markPair y) (all : ∀ j, data j x = data j y) :
    x = y := by
  apply Prod.ext <;> apply Prod.ext
  · apply Prod.ext
    · exact congrArg (fun v : ReferenceEmitter.Book × ReferenceEmitter.Book => v.1) books
    · funext p q; exact congrArg Prod.fst (all (p,q))
  · exact congrArg (fun v : ReferenceEmitter.Marks × ReferenceEmitter.Marks => v.1) marks
  · apply Prod.ext
    · exact congrArg (fun v : ReferenceEmitter.Book × ReferenceEmitter.Book => v.2) books
    · funext p q; exact congrArg Prod.snd (all (p,q))
  · exact congrArg (fun v : ReferenceEmitter.Marks × ReferenceEmitter.Marks => v.2) marks

/-- The single-address specification determines the entire output on the
two original owners, including the books, hidden marks and every field cell. -/
theorem uniquely (k : Addr) (x y : PairState) :
    y = slot k x ↔
      TaggedReturn.bookPair y = TaggedReturn.bookPair x ∧
      TaggedReturn.markPair y = TaggedReturn.markPair x ∧
      ∀ j, data j y = if j = k then (data j x).swap else data j x := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl,fun j => action j k x⟩
  · rintro ⟨books,marks,all⟩
    exact ext_pair books marks (fun j => (all j).trans (action j k x).symm)

def sequence : List Addr → PairState → PairState
  | [],x => x
  | k::ks,x => sequence ks (slot k x)

private theorem ledgers (ks : List Addr) (x : PairState) :
    TaggedReturn.bookPair (sequence ks x) = TaggedReturn.bookPair x ∧
    TaggedReturn.markPair (sequence ks x) = TaggedReturn.markPair x := by
  induction ks generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons k ks ih => exact ih (slot k x)

theorem lookup (ks : List Addr) (once : ks.Nodup) (j : Addr) (x : PairState) :
    data j (sequence ks x) = if j ∈ ks then (data j x).swap else data j x := by
  induction ks generalizing x with
  | nil => simp [sequence]
  | cons k ks ih =>
    have h := List.nodup_cons.mp once
    rw [sequence,ih h.2,action]
    by_cases atHead : j = k
    · subst j; simp [h.1]
    · simp [atHead]

theorem six (x : PairState) :
    sequence RemotePartition.apertures x = RemoteSwitch.exchange x := by
  have led := ledgers RemotePartition.apertures x
  apply ext_pair (x := sequence RemotePartition.apertures x) (y := RemoteSwitch.exchange x) led.1 led.2
  intro j
  rw [lookup _ RemotePartition.apertures_checked.1]
  obtain ⟨p,q⟩ := j
  by_cases h : (p,q) ∈ RemotePartition.apertures <;> simp [data,RemoteSwitch.exchange,RemoteSwitch.redirect,h,Prod.swap]

theorem port (x : PairState) : slot receiver x = PortExchange.swap x := by
  apply ext_pair (x := slot receiver x) (y := PortExchange.swap x) rfl rfl
  rintro ⟨p,q⟩
  rw [action]
  by_cases hp : p = SpatialReceiver.port <;> by_cases hq : q = site <;>
    simp_all [receiver,data,PortExchange.swap,replacePort,Prod.mk.injEq,Prod.swap]

/-- The intervening operation includes the separate local serving histories.
The two steps here describe where the same raw operation is required. -/
theorem two_legs (between : PairState → PairState) (x : PairState) :
    slot receiver (between (sequence RemotePartition.apertures x)) =
      PortExchange.swap (between (RemoteSwitch.exchange x)) := by rw [six,port]

theorem seven_sites : (RemotePartition.apertures ++ [receiver]).Nodup ∧
    (RemotePartition.apertures ++ [receiver]).length = 7 := by decide +kernel

noncomputable section
def shell (k : Addr) (x : PairState) := patch k x (zeroJ,zeroJ)
def inputs (k : Addr) (x : PairState) (spare : TwoWays.Joint2) : TaggedReturn.Three :=
  ((data k x).1,(data k x).2,spare)
def decode (k : Addr) (t : TaggedReturn.Tag) (retained : PairState) (v : Vector) : Option PairState :=
  (TaggedReturn.checked (TaggedReturn.normalize t v)).map (fun a => patch k retained (a.1,a.2.1))
def effect (k : Addr) : TaggedReturn.Tag → PairState → PairState
  | .moved,x => slot k x
  | .held,x => x

private theorem reinstall (k : Addr) (x : PairState) (t : TaggedReturn.Tag) (spare : TwoWays.Joint2) :
    let a := TaggedReturn.changeTriple t (inputs k x spare)
    patch k (shell k x) (a.1,a.2.1) = effect k t x := by
  dsimp only
  apply ext_pair (by cases t <;> rfl) (by cases t <;> rfl)
  intro j
  cases t <;> by_cases same : j = k <;>
    simp [effect,slot,shell,data_patch,TaggedReturn.changeTriple,inputs,same,Prod.swap]

/-- With both addressed packets supplied to the existing code and the owner
remainder retained, its checked normalized decoder exchanges just that address
on the moved branch and returns both complete owners on the held branch. -/
theorem exact_return (k : Addr) (x : PairState) (t : TaggedReturn.Tag) (spare : TwoWays.Joint2) :
    decode k t (shell k x)
      (branch (TaggedReturn.index t) (TaggedReturn.tripleCode (inputs k x spare))) =
        some (effect k t x) := by
  unfold decode
  rw [TaggedReturn.extract_branch]
  exact congrArg some (reinstall k x t spare)

theorem native_leaf_return (k : Addr) (x : PairState) (t : TaggedReturn.Tag) (spare : TwoWays.Joint2)
    (σ : Fin 4 → Sit) (h : σ 0 = start) :
    decode k t (shell k x) (Matrix.mulVec (leafKM (oneStep σ) (branchLeaf σ (TaggedReturn.index t)))
      (TaggedReturn.tripleCode (inputs k x spare))) = some (effect k t x) := by
  rw [(native_leaf σ (TaggedReturn.index t)).1,h]
  exact exact_return k x t spare

/-- At the final site the existing local decoder on the full encoded receiver
contents gives precisely the same moved slot on its genuine branch 25. -/
theorem original_port_decoder (x : PairState) (σ : Fin 4 → Sit) (h : σ 0 = start) :
    TaggedReturn.restore .moved (TaggedReturn.shell x)
      (Matrix.mulVec (leafKM (oneStep σ) (branchLeaf σ 25)) (represented x)) =
        some (slot receiver x) := by
  rw [port]
  exact TaggedReturn.same_leaf .moved σ h x

end
#print axioms uniquely
#print axioms six
#print axioms port
#print axioms two_legs
#print axioms seven_sites
#print axioms native_leaf_return
#print axioms original_port_decoder
end APFOne.AddressedExchange
