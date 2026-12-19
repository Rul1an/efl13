module
public import EFL13.Outer.OuterFinal
public import EFL13.Outer.O57_51_3_3_0_0.D6_5
@[expose] public section
namespace EFLOuter.O57_51_3_3_0_0
open EFLOuter

theorem k6_5_0 : D6_5_0.all finalOK = true := by decide +kernel

theorem k6_5_1 : D6_5_1.all finalOK = true := by decide +kernel

theorem k6_5_2 : D6_5_2.all finalOK = true := by decide +kernel

theorem k6_5_3 : D6_5_3.all finalOK = true := by decide +kernel

theorem k6_5 : D6_5.all finalOK = true := by
  simp only [D6_5, Tab.all, k6_5_0, k6_5_1, k6_5_2, k6_5_3, Bool.and_self]

end EFLOuter.O57_51_3_3_0_0
