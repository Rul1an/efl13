module
public import EFL13.M33Three.PaintedLeaf
public import EFL13.M33Three.Pivot
@[expose] public section

namespace EFLPairDerivation
open EFLPaintedLeaf
def bounded (ms : List Nat) := ms.all fun m => decide (m < 8192)

def moved (w : Nat) (src dst : List Nat) : Bool :=
  let targets := src.map (EFL13M33Stars.image w)
  EFL13M33Stars.image w 8191 == 8191 && targets.all dst.contains && dst.all targets.contains

def branches (ms : List Nat) (x y : Nat) (ls : List Nat) : Bool :=
  decide (x < 13 ∧ y < 13 ∧ x ≠ y) && bounded ms &&
    (ms ++ EFLTree.shortMasks 13).all (fun a =>
      !a.testBit x || !a.testBit y || ls.contains a || !(ms.all fun m => keep m a))

inductive Done : List Nat → Prop where
  | leaf {ms gs b} (small : bounded ms = true) (cert : accepts ms gs b = true) : Done ms
  | rename {src dst} (w : Nat) (ok : moved w src dst = true) (h : Done dst) : Done src
  | branch {ms} (x y : Nat) (ls : List Nat) (ok : branches ms x y ls = true)
      (each : ∀ a ∈ ls, Done (a :: ms)) : Done ms
end EFLPairDerivation
