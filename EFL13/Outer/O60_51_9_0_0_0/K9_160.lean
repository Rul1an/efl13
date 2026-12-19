module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_160
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_160_0 : D9_160_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_160_1 : D9_160_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_160_2 : D9_160_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_160_3 : D9_160_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_160 : D9_160.all EFLTable.quickFinal = true := by
  simp only [D9_160, EFLTable.Tab.all, k9_160_0, k9_160_1, k9_160_2, k9_160_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
