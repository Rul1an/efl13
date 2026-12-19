module
public import EFL13.Outer.Small
public import EFL13.Outer.O57_50_6_0_1_0.D7_3
@[expose] public section
namespace EFLOuter.O57_50_6_0_1_0

theorem k7_3_0 : D7_3_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_3_1 : D7_3_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_3 : D7_3.all EFLTable.quickFinal = true := by
  simp only [D7_3, EFLTable.Tab.all, k7_3_0, k7_3_1, Bool.and_self]

end EFLOuter.O57_50_6_0_1_0
