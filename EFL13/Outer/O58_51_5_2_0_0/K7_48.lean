module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_48
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_48_0 : D7_48_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_48_1 : D7_48_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_48_2 : D7_48_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_48_3 : D7_48_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_48 : D7_48.all EFLTable.quickFinal = true := by
  simp only [D7_48, EFLTable.Tab.all, k7_48_0, k7_48_1, k7_48_2, k7_48_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
