module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_62
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_62_0 : D9_62_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_62_1 : D9_62_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_62_2 : D9_62_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_62_3 : D9_62_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_62 : D9_62.all EFLTable.quickFinal = true := by
  simp only [D9_62, EFLTable.Tab.all, k9_62_0, k9_62_1, k9_62_2, k9_62_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
