module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_219
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_219_0 : D9_219_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_219_1 : D9_219_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_219_2 : D9_219_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_219_3 : D9_219_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_219 : D9_219.all EFLTable.quickFinal = true := by
  simp only [D9_219, EFLTable.Tab.all, k9_219_0, k9_219_1, k9_219_2, k9_219_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
