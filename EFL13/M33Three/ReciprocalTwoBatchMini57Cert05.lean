module
public import EFL13.M33Three.ReciprocalTwoBatchMini57Limits
import all Mathlib.Data.List.Sort
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small
open Stripe3.Two.Next (permutes)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
def band5_0 : Band := ⟨[(true,3582859126518288),(true,3582851089044288),(true,3582854612259888),(false,3582863420375568),(true,3582863184507408),(false,3582863451755568),(false,3582859173503808),(true,3582859676881968),(true,3582851104850448),(true,3582863703491088),(false,3582851089183248),(true,3582858906117168),(true,3582863687823648),(true,3582850821596208),(false,3582855099924768),(false,3582863703491088),(true,3582859661230368),(true,3582851089183248),(true,3582854612336928),(true,3582863687684928),(true,3582863703352368),(true,3582850569999408),(false,3582854612259648),(false,3582851104850208),(true,3582859173642528)],5,12,0⟩
theorem proved5 : ∃ t, tests [10, 96] 2 t = true :=
  ⟨(band5_0,band5_0,band5_0),by decide +kernel⟩
end EFL13M33Three.QuadNine.OddTwo.Small
