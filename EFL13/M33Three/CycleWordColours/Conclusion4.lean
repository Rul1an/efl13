module
public import EFL13.M33Three.CycleWordColours.C4P00
public import EFL13.M33Three.CycleWordColours.C4P01
public import EFL13.M33Three.CycleWordColours.C4P02
public import EFL13.M33Three.CycleWordColours.C4P03
public import EFL13.M33Three.CycleWordColours.C4P04
public import EFL13.M33Three.CycleWordColours.C4P05
public import EFL13.M33Three.CycleWordColours.C4P06
public import EFL13.M33Three.CycleWordColours.C4P07
public import EFL13.M33Three.CycleWordColours.C4P08
public import EFL13.M33Three.CycleWordColours.C4P09
public import EFL13.M33Three.CycleWordColours.C4P10
public import EFL13.M33Three.CycleWordColours.C4P11
public import EFL13.M33Three.CycleWordColours.C4P12
public import EFL13.M33Three.CycleWordColours.C4P13
public import EFL13.M33Three.CycleWordColours.C4P14
public import EFL13.M33Three.CycleWordColours.C4P15
public import EFL13.M33Three.CycleWordColours.C4P16
public import EFL13.M33Three.CycleWordColours.C4P17
public import EFL13.M33Three.CycleWordColours.C4P18
public import EFL13.M33Three.CycleWordColours.C4P19
public import EFL13.M33Three.CycleWordColours.C4P20
public import EFL13.M33Three.CycleWordColours.C4P21
public import EFL13.M33Three.CycleWordColours.C4P22
public import EFL13.M33Three.CycleWordColours.C4P23
@[expose] public section
namespace EFL13M33Three.SixCycles.WordOrder
open EFL13M33Stars
set_option maxRecDepth 8192
theorem checked4 {w : Word} (admit : List.Forall₂ (fun x (xs : Word) => x ∈ xs) w (slots true)) (h : ordered w) (ok : legal true w = true) : EFLCritical.Colorable (decoded (whole (spec true w))) 12 := by
  obtain ⟨p,hp,hw⟩ := split_domain admit h ok
  have eq : roots true = [[0, 4, 0, 4, 0], [0, 4, 0, 4, 1], [0, 4, 0, 4, 3], [0, 4, 0, 4, 4], [0, 4, 0, 4, 5], [0, 4, 0, 5, 0], [0, 4, 0, 5, 1], [0, 4, 0, 5, 3], [0, 4, 0, 5, 4], [0, 4, 0, 5, 5], [0, 4, 0, 5, 6], [0, 4, 1, 4, 0], [0, 4, 1, 4, 1], [0, 4, 1, 4, 2], [0, 4, 1, 4, 3], [0, 4, 1, 4, 4], [0, 4, 1, 4, 5], [0, 4, 1, 5, 0], [0, 4, 1, 5, 1], [0, 4, 1, 5, 2], [0, 4, 1, 5, 3], [0, 4, 1, 5, 4], [0, 4, 1, 5, 5], [0, 4, 1, 5, 6]] := by decide +kernel
  simp only [eq,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact solveC4P00 hw
  · exact solveC4P01 hw
  · exact solveC4P02 hw
  · exact solveC4P03 hw
  · exact solveC4P04 hw
  · exact solveC4P05 hw
  · exact solveC4P06 hw
  · exact solveC4P07 hw
  · exact solveC4P08 hw
  · exact solveC4P09 hw
  · exact solveC4P10 hw
  · exact solveC4P11 hw
  · exact solveC4P12 hw
  · exact solveC4P13 hw
  · exact solveC4P14 hw
  · exact solveC4P15 hw
  · exact solveC4P16 hw
  · exact solveC4P17 hw
  · exact solveC4P18 hw
  · exact solveC4P19 hw
  · exact solveC4P20 hw
  · exact solveC4P21 hw
  · exact solveC4P22 hw
  · exact solveC4P23 hw
end EFL13M33Three.SixCycles.WordOrder
