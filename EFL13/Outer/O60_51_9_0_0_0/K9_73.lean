module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_73
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_73_0 : D9_73_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_73_1 : D9_73_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_73_2 : D9_73_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_73_3 : D9_73_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_73 : D9_73.all EFLTable.quickFinal = true := by
  simp only [D9_73, EFLTable.Tab.all, k9_73_0, k9_73_1, k9_73_2, k9_73_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
