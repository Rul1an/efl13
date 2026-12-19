module
public import EFL13.M34NF.Level1
public import EFL13.M34NF.R2_0
public import EFL13.M34NF.R2_1
@[expose] public section
namespace EFLM34NF
set_option maxRecDepth 12000
theorem normal3 : Normal 3 lv3 := by
  apply grow (before := lv2) normal2
  intro src hs
  simp only [lv2,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact R2_0.covers
  · exact R2_1.covers
end EFLM34NF
