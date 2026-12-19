module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_51
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_51_0 : D7_51_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_51_1 : D7_51_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_51_2 : D7_51_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_51_3 : D7_51_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_51 : D7_51.all EFLTable.quickFinal = true := by
  simp only [D7_51, EFLTable.Tab.all, k7_51_0, k7_51_1, k7_51_2, k7_51_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
