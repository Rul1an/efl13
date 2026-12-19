module
public import EFL13.Outer.OuterFinal
public import EFL13.Outer.O57_51_3_3_0_0.D6_1
@[expose] public section
namespace EFLOuter.O57_51_3_3_0_0
open EFLOuter

theorem k6_1_0 : D6_1_0.all finalOK = true := by decide +kernel

theorem k6_1_1 : D6_1_1.all finalOK = true := by decide +kernel

theorem k6_1_2 : D6_1_2.all finalOK = true := by decide +kernel

theorem k6_1_3 : D6_1_3.all finalOK = true := by decide +kernel

theorem k6_1 : D6_1.all finalOK = true := by
  simp only [D6_1, Tab.all, k6_1_0, k6_1_1, k6_1_2, k6_1_3, Bool.and_self]

end EFLOuter.O57_51_3_3_0_0
