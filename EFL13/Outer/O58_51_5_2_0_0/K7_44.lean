module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_44
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_44_0 : D7_44_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_44_1 : D7_44_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_44_2 : D7_44_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_44_3 : D7_44_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_44 : D7_44.all EFLTable.quickFinal = true := by
  simp only [D7_44, EFLTable.Tab.all, k7_44_0, k7_44_1, k7_44_2, k7_44_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
