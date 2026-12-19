module
public import EFL13.M33Three.ReciprocalTwoBatchMini57Limits
import all Mathlib.Data.List.Sort
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small
open Stripe3.Two.Next (permutes)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
def band23_0 : Band := ⟨[(true,3582863420437008),(true,3582863703413568),(true,3582858906178608),(false,3582854596608288)],1,3,0⟩
theorem proved23 : ∃ t, tests [10, 20, 33, 192] 4 t = true :=
  ⟨(band23_0,band23_0,band23_0),by decide +kernel⟩
end EFL13M33Three.QuadNine.OddTwo.Small
