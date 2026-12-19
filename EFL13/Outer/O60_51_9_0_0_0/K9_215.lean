module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_215
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_215_0 : D9_215_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_215_1 : D9_215_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_215_2 : D9_215_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_215_3 : D9_215_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_215 : D9_215.all EFLTable.quickFinal = true := by
  simp only [D9_215, EFLTable.Tab.all, k9_215_0, k9_215_1, k9_215_2, k9_215_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
