module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_235
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_235_0 : D9_235_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_235_1 : D9_235_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_235_2 : D9_235_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_235_3 : D9_235_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_235 : D9_235.all EFLTable.quickFinal = true := by
  simp only [D9_235, EFLTable.Tab.all, k9_235_0, k9_235_1, k9_235_2, k9_235_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
