module
public import EFL13.M34NF.Level4
public import EFL13.M34NF.R5_0
public import EFL13.M34NF.R5_1
public import EFL13.M34NF.R5_2
public import EFL13.M34NF.R5_3
public import EFL13.M34NF.R5_4
public import EFL13.M34NF.R5_5
public import EFL13.M34NF.R5_6
public import EFL13.M34NF.R5_7
public import EFL13.M34NF.R5_8
public import EFL13.M34NF.R5_9
public import EFL13.M34NF.R5_10
public import EFL13.M34NF.R5_11
public import EFL13.M34NF.R5_12
public import EFL13.M34NF.R5_13
public import EFL13.M34NF.R5_14
public import EFL13.M34NF.R5_15
public import EFL13.M34NF.R5_16
public import EFL13.M34NF.R5_17
public import EFL13.M34NF.R5_18
public import EFL13.M34NF.R5_19
public import EFL13.M34NF.R5_20
public import EFL13.M34NF.R5_21
public import EFL13.M34NF.R5_22
public import EFL13.M34NF.R5_23
public import EFL13.M34NF.R5_24
public import EFL13.M34NF.R5_25
@[expose] public section
namespace EFLM34NF
set_option maxRecDepth 12000
theorem normal6 : Normal 6 lv6 := by
  apply grow (before := lv5) normal5
  intro src hs
  simp only [lv5,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact R5_0.covers
  · exact R5_1.covers
  · exact R5_2.covers
  · exact R5_3.covers
  · exact R5_4.covers
  · exact R5_5.covers
  · exact R5_6.covers
  · exact R5_7.covers
  · exact R5_8.covers
  · exact R5_9.covers
  · exact R5_10.covers
  · exact R5_11.covers
  · exact R5_12.covers
  · exact R5_13.covers
  · exact R5_14.covers
  · exact R5_15.covers
  · exact R5_16.covers
  · exact R5_17.covers
  · exact R5_18.covers
  · exact R5_19.covers
  · exact R5_20.covers
  · exact R5_21.covers
  · exact R5_22.covers
  · exact R5_23.covers
  · exact R5_24.covers
  · exact R5_25.covers
end EFLM34NF
