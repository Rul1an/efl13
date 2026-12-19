module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_48_4_3_0_0.D7_115
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k7_115_0 : D7_115_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_115_1 : D7_115_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_115 : D7_115.all EFLTable.quickFinal = true := by
  simp only [D7_115, EFLTable.Tab.all, k7_115_0, k7_115_1, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
