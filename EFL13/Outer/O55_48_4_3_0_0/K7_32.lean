module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_48_4_3_0_0.D7_32
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k7_32_0 : D7_32_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_32_1 : D7_32_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_32 : D7_32.all EFLTable.quickFinal = true := by
  simp only [D7_32, EFLTable.Tab.all, k7_32_0, k7_32_1, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
