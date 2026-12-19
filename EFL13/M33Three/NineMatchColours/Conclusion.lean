module
public import EFL13.M33Three.NineMatchColours.K63P00
public import EFL13.M33Three.NineMatchColours.K63P01
public import EFL13.M33Three.NineMatchColours.K63P02
public import EFL13.M33Three.NineMatchColours.K63P03
public import EFL13.M33Three.NineMatchColours.K63P04
public import EFL13.M33Three.NineMatchColours.K63P05
public import EFL13.M33Three.NineMatchColours.K63P06
public import EFL13.M33Three.NineMatchColours.K63P07
public import EFL13.M33Three.NineMatchColours.K63P08
public import EFL13.M33Three.NineMatchColours.K63P09
public import EFL13.M33Three.NineMatchColours.K63P10
public import EFL13.M33Three.NineMatchColours.K63P11
public import EFL13.M33Three.NineMatchColours.K63P12
public import EFL13.M33Three.NineMatchColours.K63P13
public import EFL13.M33Three.NineMatchColours.K63P14
public import EFL13.M33Three.NineMatchColours.K95P00
public import EFL13.M33Three.NineMatchColours.K95P01
public import EFL13.M33Three.NineMatchColours.K95P02
public import EFL13.M33Three.NineMatchColours.K95P03
public import EFL13.M33Three.NineMatchColours.K95P04
public import EFL13.M33Three.NineMatchColours.K95P05
public import EFL13.M33Three.NineMatchColours.K95P06
public import EFL13.M33Three.NineMatchColours.K95P07
public import EFL13.M33Three.NineMatchColours.K95P08
public import EFL13.M33Three.NineMatchColours.K95P09
public import EFL13.M33Three.NineMatchColours.K95P10
public import EFL13.M33Three.NineMatchColours.K95P11
public import EFL13.M33Three.NineMatchColours.K95P12
public import EFL13.M33Three.NineMatchColours.K95P13
public import EFL13.M33Three.NineMatchColours.K95P14
public import EFL13.M33Three.NineMatchColours.K119P00
public import EFL13.M33Three.NineMatchColours.K119P01
public import EFL13.M33Three.NineMatchColours.K119P02
public import EFL13.M33Three.NineMatchColours.K119P03
public import EFL13.M33Three.NineMatchColours.K119P04
public import EFL13.M33Three.NineMatchColours.K119P05
public import EFL13.M33Three.NineMatchColours.K119P06
public import EFL13.M33Three.NineMatchColours.K119P07
public import EFL13.M33Three.NineMatchColours.K119P08
public import EFL13.M33Three.NineMatchColours.K119P09
public import EFL13.M33Three.NineMatchColours.K119P10
public import EFL13.M33Three.NineMatchColours.K119P11
public import EFL13.M33Three.NineMatchColours.K119P12
public import EFL13.M33Three.NineMatchColours.K119P13
public import EFL13.M33Three.NineMatchColours.K119P14
public import EFL13.M33Three.NineMatchColours.K238P00
public import EFL13.M33Three.NineMatchColours.K238P01
public import EFL13.M33Three.NineMatchColours.K238P02
public import EFL13.M33Three.NineMatchColours.K238P03
public import EFL13.M33Three.NineMatchColours.K238P04
public import EFL13.M33Three.NineMatchColours.K238P05
public import EFL13.M33Three.NineMatchColours.K238P06
public import EFL13.M33Three.NineMatchColours.K238P07
public import EFL13.M33Three.NineMatchColours.K238P08
public import EFL13.M33Three.NineMatchColours.K238P09
public import EFL13.M33Three.NineMatchColours.K238P10
public import EFL13.M33Three.NineMatchColours.K238P11
public import EFL13.M33Three.NineMatchColours.K238P12
public import EFL13.M33Three.NineMatchColours.K238P13
public import EFL13.M33Three.NineMatchColours.K238P14
@[expose] public section
namespace EFL13M33Three.NineMatch
open EFL13M33Stars
private theorem row63 {p a} (hp : p ∈ pairings (List.range 6)) (ha : a ∈ choices 63 p) : CoreSol (decoded (whole 63 a)) := by
  have exactList : pairings (List.range 6) = [pK63P00,pK63P01,pK63P02,pK63P03,pK63P04,pK63P05,pK63P06,pK63P07,pK63P08,pK63P09,pK63P10,pK63P11,pK63P12,pK63P13,pK63P14] := by decide +kernel
  simp only [exactList,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cK63P00 ha
  · exact cK63P01 ha
  · exact cK63P02 ha
  · exact cK63P03 ha
  · exact cK63P04 ha
  · exact cK63P05 ha
  · exact cK63P06 ha
  · exact cK63P07 ha
  · exact cK63P08 ha
  · exact cK63P09 ha
  · exact cK63P10 ha
  · exact cK63P11 ha
  · exact cK63P12 ha
  · exact cK63P13 ha
  · exact cK63P14 ha
private theorem row95 {p a} (hp : p ∈ pairings (List.range 6)) (ha : a ∈ choices 95 p) : CoreSol (decoded (whole 95 a)) := by
  have exactList : pairings (List.range 6) = [pK95P00,pK95P01,pK95P02,pK95P03,pK95P04,pK95P05,pK95P06,pK95P07,pK95P08,pK95P09,pK95P10,pK95P11,pK95P12,pK95P13,pK95P14] := by decide +kernel
  simp only [exactList,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cK95P00 ha
  · exact cK95P01 ha
  · exact cK95P02 ha
  · exact cK95P03 ha
  · exact cK95P04 ha
  · exact cK95P05 ha
  · exact cK95P06 ha
  · exact cK95P07 ha
  · exact cK95P08 ha
  · exact cK95P09 ha
  · exact cK95P10 ha
  · exact cK95P11 ha
  · exact cK95P12 ha
  · exact cK95P13 ha
  · exact cK95P14 ha
private theorem row119 {p a} (hp : p ∈ pairings (List.range 6)) (ha : a ∈ choices 119 p) : CoreSol (decoded (whole 119 a)) := by
  have exactList : pairings (List.range 6) = [pK119P00,pK119P01,pK119P02,pK119P03,pK119P04,pK119P05,pK119P06,pK119P07,pK119P08,pK119P09,pK119P10,pK119P11,pK119P12,pK119P13,pK119P14] := by decide +kernel
  simp only [exactList,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cK119P00 ha
  · exact cK119P01 ha
  · exact cK119P02 ha
  · exact cK119P03 ha
  · exact cK119P04 ha
  · exact cK119P05 ha
  · exact cK119P06 ha
  · exact cK119P07 ha
  · exact cK119P08 ha
  · exact cK119P09 ha
  · exact cK119P10 ha
  · exact cK119P11 ha
  · exact cK119P12 ha
  · exact cK119P13 ha
  · exact cK119P14 ha
private theorem row238 {p a} (hp : p ∈ pairings (List.range 6)) (ha : a ∈ choices 238 p) : CoreSol (decoded (whole 238 a)) := by
  have exactList : pairings (List.range 6) = [pK238P00,pK238P01,pK238P02,pK238P03,pK238P04,pK238P05,pK238P06,pK238P07,pK238P08,pK238P09,pK238P10,pK238P11,pK238P12,pK238P13,pK238P14] := by decide +kernel
  simp only [exactList,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cK238P00 ha
  · exact cK238P01 ha
  · exact cK238P02 ha
  · exact cK238P03 ha
  · exact cK238P04 ha
  · exact cK238P05 ha
  · exact cK238P06 ha
  · exact cK238P07 ha
  · exact cK238P08 ha
  · exact cK238P09 ha
  · exact cK238P10 ha
  · exact cK238P11 ha
  · exact cK238P12 ha
  · exact cK238P13 ha
  · exact cK238P14 ha
theorem all_coloured {j p a} (hj : j ∈ SixAB.reps) (hp : p ∈ pairings (List.range 6)) (ha : a ∈ choices j p) : CoreSol (decoded (whole j a)) := by
  simp only [SixAB.reps,List.mem_cons,List.mem_nil_iff,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · exact row63 hp ha
  · exact row95 hp ha
  · exact row119 hp ha
  · exact row238 hp ha
end EFL13M33Three.NineMatch
