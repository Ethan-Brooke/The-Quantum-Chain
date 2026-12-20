/-
APF Foundation Ledger — private research, Seeker 233
name: APFSeeker_TheJointSignCodeAndFourCheckedOffers
title: A fixed wire stores the balanced reading and four optional checked words replace even the literal trees
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 569, K4 row 2272 and Seeker 232.
statement: A fixed wire stores the balanced reading and four optional checked words replace even the literal trees.
note: Supplied receiver and separate algebra. No adoption of a physical copy identification or new premise.
-/
import Definitions.Def_APFSeeker_ThreeRoomsAndRawAgreement

set_option autoImplicit false

namespace Seeker.Keep233

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232

open APFOccupant.HeldRing (H1 H2 H3 H4)
open APFMark.Inside (drawCell signZ)

abbrev Signs := Bool × Bool

def decode (u : Signs) : GaussianInt :=
  ⟨signZ u.1 - signZ u.2, signZ u.1 + signZ u.2⟩

def selectE (p a b : Expr) : Expr :=
  .beside (.cross (.beside (.cross p) (.cross a))) (.cross (.beside p (.cross b)))

/-- If a=b the code is (ac,ad). If a=-b it is (ad,-ac). True means negative. -/
def panel : Expr × Expr :=
  let same := eqSign (.var 6) (.var 10)
  let ac := eqSign (.var 6) (.var 15)
  let ad := eqSign (.var 6) (.var 19)
  (selectE same (.cross ac) (.cross ad), selectE same (.cross ad) ac)

def bitAt (s : Room) (e : Expr) : Bool := value (drawCell twoModulators.dims s.2 e)
def code (s : Room) : Signs := (bitAt s panel.1,bitAt s panel.2)

def askFor (u : Signs) : Expr :=
  .cross (.beside (if u.1 then .cross panel.1 else panel.1)
    (if u.2 then .cross panel.2 else panel.2))

def stencil (u : Signs) : APFPaper5.K1.SideAndRing.St :=
  if u.1 then (if u.2 then H4 else H1) else (if u.2 then H2 else H3)

def cell (u : Signs) (j : Fin 18) : Bool :=
  let v := if j.val < 9 then H3 else stencil u
  let k : Fin 9 := ⟨j.val % 9, Nat.mod_lt _ (by decide)⟩
  Fin.cases v.1 v.2 k

def literal (b : Bool) : Expr := if b then .cross .blank else .blank

def table (f : Signs → Bool) : Expr :=
  let row := fun a => selectE panel.2 (literal (f (a,true))) (literal (f (a,false)))
  selectE panel.1 (row true) (row false)

/-- None computes the code from the incoming forms. Some checks one putative code
and draws the corresponding constant interiors. No phase is passed to the first wire. -/
def storeWire : Option Signs → Wire twoModulators.dims
  | none => (fun _ => .cross .blank,fun j => table (fun u => cell u j))
  | some u => (fun _ => .cross .blank,fun j => literal (cell u j))

def stored (k : Option Signs) (s : Room) : Room :=
  (s.1,runWire twoModulators.dims (storeWire k) s.2)

def storeWord (k : Option Signs) : Word Fr gTwo gTwo :=
  Word.single (.marks (0,0) (.wire twoModulators (storeWire k)))

def checkWire (u : Signs) : Wire twoModulators.dims :=
  (fun _ => askFor u, fun j => .var (2+j.val))

def checkWord (u : Signs) : Word Fr gTwo gTwo :=
  .cons (.marks (0,0) (.wire twoModulators (checkWire u)))
    (.single (.marks (0,0) (.read twoModulators 0)))

def offer (u : Signs) := (checkWord u).append (storeWord (some u))

end Seeker.Keep233
