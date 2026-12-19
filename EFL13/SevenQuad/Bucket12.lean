module
public import EFL13.SevenQuad.Core
@[expose] public section

namespace EFLSevenQuads
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem bucket_12 : candidateBucketOK 12 = true := by decide +kernel
end EFLSevenQuads
