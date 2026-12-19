module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O59_51_7_1_0_0.D4_1
public import EFL13.Outer.O59_51_7_1_0_0.T5
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k4_1_0 : D4_1_0.all (EFLTable.fastParent T5 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k4_1_1 : D4_1_1.all (EFLTable.fastParent T5 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k4_1_2 : D4_1_2.all (EFLTable.fastParent T5 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k4_1_3 : D4_1_3.all (EFLTable.fastParent T5 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k4_1 : D4_1.all (EFLTable.fastParent T5 3) = true := by
  simp only [D4_1, EFLTable.Tab.all, k4_1_0, k4_1_1, k4_1_2, k4_1_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
