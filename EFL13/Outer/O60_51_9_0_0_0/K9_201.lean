module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_201
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_201_0 : D9_201_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_201_1 : D9_201_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_201_2 : D9_201_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_201_3 : D9_201_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_201 : D9_201.all EFLTable.quickFinal = true := by
  simp only [D9_201, EFLTable.Tab.all, k9_201_0, k9_201_1, k9_201_2, k9_201_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
