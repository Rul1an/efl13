module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_48_4_3_0_0.D7_92
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k7_92_0 : D7_92_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_92_1 : D7_92_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_92 : D7_92.all EFLTable.quickFinal = true := by
  simp only [D7_92, EFLTable.Tab.all, k7_92_0, k7_92_1, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
