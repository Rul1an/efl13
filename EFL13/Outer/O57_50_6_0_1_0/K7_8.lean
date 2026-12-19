module
public import EFL13.Outer.Small
public import EFL13.Outer.O57_50_6_0_1_0.D7_8
@[expose] public section
namespace EFLOuter.O57_50_6_0_1_0

theorem k7_8_0 : D7_8_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_8_1 : D7_8_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_8 : D7_8.all EFLTable.quickFinal = true := by
  simp only [D7_8, EFLTable.Tab.all, k7_8_0, k7_8_1, Bool.and_self]

end EFLOuter.O57_50_6_0_1_0
