module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_114
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_114_0 : D9_114_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_114_1 : D9_114_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_114_2 : D9_114_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_114_3 : D9_114_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_114 : D9_114.all EFLTable.quickFinal = true := by
  simp only [D9_114, EFLTable.Tab.all, k9_114_0, k9_114_1, k9_114_2, k9_114_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
