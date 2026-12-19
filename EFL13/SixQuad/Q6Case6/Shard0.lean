module
public import EFL13.SixQuad.Q6Case6.Data
@[expose] public section
namespace Q6Case6
open NFKernel
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def parts0 : List (Nat × List Nat) := []
def witnesses0 : List Witness := []
theorem checked0 : paired (Q6Kernel.check Q6ModelData.masks bs) (Q6Kernel.rows 6 parts0) witnesses0 = true := by decide
end Q6Case6
