module
public import EFL13.M34NF.Level0
public import EFL13.M34NF.R1_0
@[expose] public section
namespace EFLM34NF
set_option maxRecDepth 12000
theorem normal2 : Normal 2 lv2 := by
  apply grow (before := lv1) normal1
  intro src hs
  simp only [lv1,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact R1_0.covers
end EFLM34NF
