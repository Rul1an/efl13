module
public import EFL13.M34NF.R0_0
@[expose] public section
namespace EFLM34NF
set_option maxRecDepth 12000
theorem normal1 : Normal 1 lv1 := by
  apply grow (before := lv0) base
  intro src hs
  simp only [lv0,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact R0_0.covers
end EFLM34NF
