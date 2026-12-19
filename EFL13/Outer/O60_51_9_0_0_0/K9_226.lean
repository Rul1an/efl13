module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_226
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_226_0 : D9_226_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_226_1 : D9_226_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_226_2 : D9_226_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_226_3 : D9_226_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_226 : D9_226.all EFLTable.quickFinal = true := by
  simp only [D9_226, EFLTable.Tab.all, k9_226_0, k9_226_1, k9_226_2, k9_226_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
