module
public import EFL13.M33Three.ReciprocalTwoBatchMini57Limits
import all Mathlib.Data.List.Sort
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small
open Stripe3.Two.Next (permutes)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
def band9_0 : Band := ⟨[(true,3582859126518288),(true,3582851089044288),(true,3582854612259888),(false,3582863420375568),(true,3582863184507408),(false,3582863451755568),(false,3582859173503808),(true,3582859676881968),(true,3582851104711488),(false,3582863168778528),(true,3582855147110928),(true,3582854612198448),(false,3582855147033648),(true,3582855099847728),(true,3582851088983088),(false,3582851089121808),(true,3582863184368688),(false,3582855147110928),(true,3582859126456608),(false,3582851104850208),(false,3582859126379328),(true,3582859126379328),(true,3582855147172368),(false,3582850585728048),(true,3582850585866768)],5,12,0⟩
theorem proved9 : ∃ t, tests [96, 384] 2 t = true :=
  ⟨(band9_0,band9_0,band9_0),by decide +kernel⟩
end EFL13M33Three.QuadNine.OddTwo.Small
