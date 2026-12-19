module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O59_51_7_1_0_0.D3_0
public import EFL13.Outer.O59_51_7_1_0_0.T4
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k3_0_0 : D3_0_0.all (EFLTable.fastParent T4 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k3_0_1 : D3_0_1.all (EFLTable.fastParent T4 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k3_0 : D3_0.all (EFLTable.fastParent T4 3) = true := by
  simp only [D3_0, EFLTable.Tab.all, k3_0_0, k3_0_1, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
