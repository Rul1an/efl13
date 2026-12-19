module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_62
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_62_0 : D7_62_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_62_1 : D7_62_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_62_2 : D7_62_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_62_3 : D7_62_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_62 : D7_62.all EFLTable.quickFinal = true := by
  simp only [D7_62, EFLTable.Tab.all, k7_62_0, k7_62_1, k7_62_2, k7_62_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
