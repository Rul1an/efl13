module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_41
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_41_0 : D7_41_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_41_1 : D7_41_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_41_2 : D7_41_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_41_3 : D7_41_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_41 : D7_41.all EFLTable.quickFinal = true := by
  simp only [D7_41, EFLTable.Tab.all, k7_41_0, k7_41_1, k7_41_2, k7_41_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
