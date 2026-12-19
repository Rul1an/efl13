module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_48_4_3_0_0.D7_55
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k7_55_0 : D7_55_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_55_1 : D7_55_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_55 : D7_55.all EFLTable.quickFinal = true := by
  simp only [D7_55, EFLTable.Tab.all, k7_55_0, k7_55_1, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
