module
public import EFL13.SixQuad.Q6Case1.Shard0
@[expose] public section
namespace Q6Case1
open NFKernel
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def allWitnesses : List Witness := witnesses0
theorem partition : parts0 = layers cs := rfl
theorem result : paired (Q6Kernel.check Q6ModelData.masks bs) (Q6Kernel.rows 1 (layers cs)) allWitnesses = true := by
  rw [← partition]
  exact checked0
end Q6Case1
