module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_186
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_186_0 : D9_186_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_186_1 : D9_186_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_186_2 : D9_186_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_186_3 : D9_186_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_186 : D9_186.all EFLTable.quickFinal = true := by
  simp only [D9_186, EFLTable.Tab.all, k9_186_0, k9_186_1, k9_186_2, k9_186_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
