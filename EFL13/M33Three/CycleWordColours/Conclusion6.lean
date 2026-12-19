module
public import EFL13.M33Three.CycleWordColours.C6P00
public import EFL13.M33Three.CycleWordColours.C6P01
public import EFL13.M33Three.CycleWordColours.C6P02
public import EFL13.M33Three.CycleWordColours.C6P03
public import EFL13.M33Three.CycleWordColours.C6P04
public import EFL13.M33Three.CycleWordColours.C6P05
public import EFL13.M33Three.CycleWordColours.C6P06
public import EFL13.M33Three.CycleWordColours.C6P07
public import EFL13.M33Three.CycleWordColours.C6P08
public import EFL13.M33Three.CycleWordColours.C6P09
public import EFL13.M33Three.CycleWordColours.C6P10
public import EFL13.M33Three.CycleWordColours.C6P11
public import EFL13.M33Three.CycleWordColours.C6P12
public import EFL13.M33Three.CycleWordColours.C6P13
public import EFL13.M33Three.CycleWordColours.C6P14
public import EFL13.M33Three.CycleWordColours.C6P15
public import EFL13.M33Three.CycleWordColours.C6P16
public import EFL13.M33Three.CycleWordColours.C6P17
public import EFL13.M33Three.CycleWordColours.C6P18
public import EFL13.M33Three.CycleWordColours.C6P19
public import EFL13.M33Three.CycleWordColours.C6P20
public import EFL13.M33Three.CycleWordColours.C6P21
public import EFL13.M33Three.CycleWordColours.C6P22
public import EFL13.M33Three.CycleWordColours.C6P23
public import EFL13.M33Three.CycleWordColours.C6P24
public import EFL13.M33Three.CycleWordColours.C6P25
public import EFL13.M33Three.CycleWordColours.C6P26
public import EFL13.M33Three.CycleWordColours.C6P27
public import EFL13.M33Three.CycleWordColours.C6P28
public import EFL13.M33Three.CycleWordColours.C6P29
public import EFL13.M33Three.CycleWordColours.C6P30
public import EFL13.M33Three.CycleWordColours.C6P31
public import EFL13.M33Three.CycleWordColours.C6P32
public import EFL13.M33Three.CycleWordColours.C6P33
public import EFL13.M33Three.CycleWordColours.C6P34
public import EFL13.M33Three.CycleWordColours.C6P35
public import EFL13.M33Three.CycleWordColours.C6P36
public import EFL13.M33Three.CycleWordColours.C6P37
public import EFL13.M33Three.CycleWordColours.C6P38
public import EFL13.M33Three.CycleWordColours.C6P39
public import EFL13.M33Three.CycleWordColours.C6P40
public import EFL13.M33Three.CycleWordColours.C6P41
public import EFL13.M33Three.CycleWordColours.C6P42
public import EFL13.M33Three.CycleWordColours.C6P43
public import EFL13.M33Three.CycleWordColours.C6P44
public import EFL13.M33Three.CycleWordColours.C6P45
public import EFL13.M33Three.CycleWordColours.C6P46
@[expose] public section
namespace EFL13M33Three.SixCycles.WordOrder
open EFL13M33Stars
set_option maxRecDepth 8192
theorem checked6 {w : Word} (admit : List.Forall₂ (fun x (xs : Word) => x ∈ xs) w (slots false)) (h : ordered w) (ok : legal false w = true) : EFLCritical.Colorable (decoded (whole (spec false w))) 12 := by
  obtain ⟨p,hp,hw⟩ := split_domain admit h ok
  have eq : roots false = [[0, 0, 0], [0, 0, 1], [0, 0, 3], [0, 0, 4], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 3, 0], [0, 3, 1], [0, 3, 3], [0, 3, 4], [0, 4, 0], [0, 4, 1], [0, 4, 3], [0, 4, 4], [0, 4, 5], [3, 0, 0], [3, 0, 1], [3, 0, 3], [3, 0, 4], [3, 3, 0], [3, 3, 3], [3, 3, 4], [3, 4, 0], [3, 4, 3], [3, 4, 4], [3, 4, 5], [4, 0, 0], [4, 0, 1], [4, 0, 3], [4, 0, 4], [4, 0, 5], [4, 3, 0], [4, 3, 3], [4, 3, 4], [4, 3, 5], [4, 4, 0], [4, 4, 3], [4, 4, 4], [4, 4, 5], [4, 5, 0], [4, 5, 3], [4, 5, 4], [4, 5, 5], [4, 5, 6]] := by decide +kernel
  simp only [eq,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact solveC6P00 hw
  · exact solveC6P01 hw
  · exact solveC6P02 hw
  · exact solveC6P03 hw
  · exact solveC6P04 hw
  · exact solveC6P05 hw
  · exact solveC6P06 hw
  · exact solveC6P07 hw
  · exact solveC6P08 hw
  · exact solveC6P09 hw
  · exact solveC6P10 hw
  · exact solveC6P11 hw
  · exact solveC6P12 hw
  · exact solveC6P13 hw
  · exact solveC6P14 hw
  · exact solveC6P15 hw
  · exact solveC6P16 hw
  · exact solveC6P17 hw
  · exact solveC6P18 hw
  · exact solveC6P19 hw
  · exact solveC6P20 hw
  · exact solveC6P21 hw
  · exact solveC6P22 hw
  · exact solveC6P23 hw
  · exact solveC6P24 hw
  · exact solveC6P25 hw
  · exact solveC6P26 hw
  · exact solveC6P27 hw
  · exact solveC6P28 hw
  · exact solveC6P29 hw
  · exact solveC6P30 hw
  · exact solveC6P31 hw
  · exact solveC6P32 hw
  · exact solveC6P33 hw
  · exact solveC6P34 hw
  · exact solveC6P35 hw
  · exact solveC6P36 hw
  · exact solveC6P37 hw
  · exact solveC6P38 hw
  · exact solveC6P39 hw
  · exact solveC6P40 hw
  · exact solveC6P41 hw
  · exact solveC6P42 hw
  · exact solveC6P43 hw
  · exact solveC6P44 hw
  · exact solveC6P45 hw
  · exact solveC6P46 hw
end EFL13M33Three.SixCycles.WordOrder
