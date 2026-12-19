module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_139
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_139_0 : D9_139_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_139_1 : D9_139_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_139_2 : D9_139_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_139_3 : D9_139_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_139 : D9_139.all EFLTable.quickFinal = true := by
  simp only [D9_139, EFLTable.Tab.all, k9_139_0, k9_139_1, k9_139_2, k9_139_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
