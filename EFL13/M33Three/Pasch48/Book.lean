module
import Mathlib.Data.List.Permutation
public import EFL13.M33Three.Pasch54Model
public import EFL13.M33Three.QuadSixABExact
@[expose] public section
namespace EFL13M33Three.Pasch48
open EFL13M33Stars
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def bank : List (List Nat) := [[7, 25, 42, 52], [7, 25, 44, 50], [7, 26, 41, 52], [7, 26, 44, 49], [7, 28, 41, 50], [7, 28, 42, 49], [11, 21, 38, 56], [11, 21, 44, 50], [11, 22, 37, 56], [11, 22, 44, 49], [11, 28, 37, 50], [11, 28, 38, 49], [13, 19, 38, 56], [13, 19, 42, 52], [13, 22, 35, 56], [13, 22, 42, 49], [13, 26, 35, 52], [13, 26, 38, 49], [14, 19, 37, 56], [14, 19, 41, 52], [14, 21, 35, 56], [14, 21, 41, 50], [14, 25, 35, 52], [14, 25, 37, 50], [19, 28, 37, 42], [19, 28, 38, 41], [21, 26, 35, 44], [21, 26, 38, 41], [22, 25, 35, 44], [22, 25, 37, 42]]
def permMask (w : List Nat) (m : Nat) := ((List.range 6).filter (fun j => m.testBit j)).foldl
  (fun a j => a ||| 2^w[j]!) 0
def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys
def outerCode (w : List Nat) := (([7,25,42,52] : List Nat).map (permMask w)).foldr ins []
private theorem table : (List.range 6).permutations'.all (fun w => bank.contains (outerCode w)) = true := by decide +kernel
theorem covered (w : List Nat) (hw : w.Perm (List.range 6)) : outerCode w ∈ bank :=
  List.contains_iff_mem.mp (List.all_eq_true.mp table w (List.mem_permutations'.mpr hw))
def fixed (j : Nat) (d : List Nat) := SixAB.anchors j ++ d.map (fun x => x*128)
def ms (j : Nat) (d : List Nat) := MaskCompletion.filled (fixed j d)
def ok (j : Nat) (d : List Nat) (c : Nat) :=
  FreeColour.check (ms j d) (Pasch54.groups (ms j d) c) 13
theorem solve (j : Nat) (d : List Nat) (c : Nat) (h : ok j d c = true) :
    EFLCritical.Colorable (decoded (ms j d)) 13 :=
  FreeColour.certified (ms := ms j d) (groups := Pasch54.groups (ms j d) c) h
end EFL13M33Three.Pasch48
