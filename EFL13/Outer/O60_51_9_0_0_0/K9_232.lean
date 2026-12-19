module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_232
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_232_0 : D9_232_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_232_1 : D9_232_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_232_2 : D9_232_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_232_3 : D9_232_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_232 : D9_232.all EFLTable.quickFinal = true := by
  simp only [D9_232, EFLTable.Tab.all, k9_232_0, k9_232_1, k9_232_2, k9_232_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
