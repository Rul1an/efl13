module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_135
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_135_0 : D9_135_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_135_1 : D9_135_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_135_2 : D9_135_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_135_3 : D9_135_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_135 : D9_135.all EFLTable.quickFinal = true := by
  simp only [D9_135, EFLTable.Tab.all, k9_135_0, k9_135_1, k9_135_2, k9_135_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
