module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_19
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_19_0 : D9_19_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_19_1 : D9_19_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_19_2 : D9_19_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_19_3 : D9_19_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_19 : D9_19.all EFLTable.quickFinal = true := by
  simp only [D9_19, EFLTable.Tab.all, k9_19_0, k9_19_1, k9_19_2, k9_19_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
