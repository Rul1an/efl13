module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_249
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_249_0 : D9_249_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_249_1 : D9_249_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_249_2 : D9_249_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_249_3 : D9_249_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_249 : D9_249.all EFLTable.quickFinal = true := by
  simp only [D9_249, EFLTable.Tab.all, k9_249_0, k9_249_1, k9_249_2, k9_249_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
