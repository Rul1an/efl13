module
public import EFL13.M34NF.Level2
public import EFL13.M34NF.R3_0
public import EFL13.M34NF.R3_1
public import EFL13.M34NF.R3_2
public import EFL13.M34NF.R3_3
public import EFL13.M34NF.R3_4
@[expose] public section
namespace EFLM34NF
set_option maxRecDepth 12000
theorem normal4 : Normal 4 lv4 := by
  apply grow (before := lv3) normal3
  intro src hs
  simp only [lv3,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact R3_0.covers
  · exact R3_1.covers
  · exact R3_2.covers
  · exact R3_3.covers
  · exact R3_4.covers
end EFLM34NF
