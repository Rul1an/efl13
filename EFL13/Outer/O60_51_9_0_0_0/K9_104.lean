module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_104
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_104_0 : D9_104_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_104_1 : D9_104_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_104_2 : D9_104_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_104_3 : D9_104_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_104 : D9_104.all EFLTable.quickFinal = true := by
  simp only [D9_104, EFLTable.Tab.all, k9_104_0, k9_104_1, k9_104_2, k9_104_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
