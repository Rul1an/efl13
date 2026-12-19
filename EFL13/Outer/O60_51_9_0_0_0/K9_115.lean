module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_115
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_115_0 : D9_115_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_115_1 : D9_115_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_115_2 : D9_115_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_115_3 : D9_115_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_115 : D9_115.all EFLTable.quickFinal = true := by
  simp only [D9_115, EFLTable.Tab.all, k9_115_0, k9_115_1, k9_115_2, k9_115_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
