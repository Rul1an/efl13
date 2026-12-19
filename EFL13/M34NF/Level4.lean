module
public import EFL13.M34NF.Level3
public import EFL13.M34NF.R4_0
public import EFL13.M34NF.R4_1
public import EFL13.M34NF.R4_2
public import EFL13.M34NF.R4_3
public import EFL13.M34NF.R4_4
public import EFL13.M34NF.R4_5
public import EFL13.M34NF.R4_6
public import EFL13.M34NF.R4_7
public import EFL13.M34NF.R4_8
public import EFL13.M34NF.R4_9
public import EFL13.M34NF.R4_10
@[expose] public section
namespace EFLM34NF
set_option maxRecDepth 12000
theorem normal5 : Normal 5 lv5 := by
  apply grow (before := lv4) normal4
  intro src hs
  simp only [lv4,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact R4_0.covers
  · exact R4_1.covers
  · exact R4_2.covers
  · exact R4_3.covers
  · exact R4_4.covers
  · exact R4_5.covers
  · exact R4_6.covers
  · exact R4_7.covers
  · exact R4_8.covers
  · exact R4_9.covers
  · exact R4_10.covers
end EFLM34NF
