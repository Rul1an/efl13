module
public import EFL13.Outer.Small
public import EFL13.Outer.O57_50_6_0_1_0.D7_16
@[expose] public section
namespace EFLOuter.O57_50_6_0_1_0

theorem k7_16_0 : D7_16_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_16_1 : D7_16_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_16 : D7_16.all EFLTable.quickFinal = true := by
  simp only [D7_16, EFLTable.Tab.all, k7_16_0, k7_16_1, Bool.and_self]

end EFLOuter.O57_50_6_0_1_0
