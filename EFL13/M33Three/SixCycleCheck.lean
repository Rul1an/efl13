module
public import EFL13.M33Three.PairDerivationSound
@[expose] public section

namespace EFL13M33Three.SixCycles
open EFLPairDerivation EFLPaintedLeaf EFL13M33Stars
abbrev Spec := List Nat × List Nat × List Nat
abbrev Entry := Spec × List (List Nat)
namespace EflAux0320
def mixed (base : Nat) (labels : List Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | off, n :: ns =>
    (List.range n).map (fun i => mask (labels[off+i]?.getD 13) |||
      mask (base+off+i) ||| mask (base+off+(i+1)%n)) ++ mixed base labels (off+n) ns

end EflAux0320
open EflAux0320 (mixed)
def whole (s : Spec) : List Nat :=
  let cells := s.2.1
  let fixed := [15,120] ++ cells.zipIdx.map (fun (k,i) => mask (k/3) ||| mask (4+k%3) ||| mask (7+i))
    ++ mixed (7+cells.length) s.2.2 0 s.1
  let pairs := points.flatMap fun a => ((points.filter (a < ·)).map fun b => mask a ||| mask b)
  fixed ++ pairs.filter (fun m => fixed.all (fun l => m &&& l != m))
def check (e : Entry) : Bool :=
  let ms := whole e.1
  let gs := e.2
  bounded ms && accepts ms gs (paintedBits gs)

theorem certified {e : Entry} (h : check e = true) : CoreSol (decoded (whole e.1)) := by
  obtain ⟨small,paint⟩ := Bool.and_eq_true_iff.mp h
  exact sound (.leaf small paint)
end EFL13M33Three.SixCycles
