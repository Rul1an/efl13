module
public import EFL13.M33Three.MaskCompletion
@[expose] public section

namespace EFL13M33Three.Pasch54
open EFL13M33Stars
def fixed (a b c : Fin 7) : List Nat :=
  [15,120,7*128,25*128,42*128,52*128,33*128 ||| mask a.val,18*128 ||| mask b.val,12*128 ||| mask c.val]
def ms (a b c : Fin 7) := MaskCompletion.filled (fixed a b c)
def groups (lines : List Nat) (w : Nat) := (List.range 13).map fun c =>
  (lines.zipIdx.filter (fun m => ((w >>> (4*m.2)) &&& 15) == c)).map Prod.fst
def valid (a b c : Fin 7) (w : Nat) : Bool :=
  FreeColour.check (ms a b c) (groups (ms a b c) w) 13

theorem certify (a b c : Fin 7) (w : Nat) (ok : valid a b c w = true) :
    EFLCritical.Colorable (decoded (ms a b c)) 13 :=
  FreeColour.certified (ms := ms a b c) (groups := groups (ms a b c) w) (k := 13) ok
end EFL13M33Three.Pasch54
