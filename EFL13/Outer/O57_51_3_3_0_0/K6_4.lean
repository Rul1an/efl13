module
public import EFL13.Outer.OuterFinal
public import EFL13.Outer.O57_51_3_3_0_0.D6_4
@[expose] public section
namespace EFLOuter.O57_51_3_3_0_0
open EFLOuter

theorem k6_4_0 : D6_4_0.all finalOK = true := by decide +kernel

theorem k6_4_1 : D6_4_1.all finalOK = true := by decide +kernel

theorem k6_4_2 : D6_4_2.all finalOK = true := by decide +kernel

theorem k6_4_3 : D6_4_3.all finalOK = true := by decide +kernel

theorem k6_4 : D6_4.all finalOK = true := by
  simp only [D6_4, Tab.all, k6_4_0, k6_4_1, k6_4_2, k6_4_3, Bool.and_self]

end EFLOuter.O57_51_3_3_0_0
