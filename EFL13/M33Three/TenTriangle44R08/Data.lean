module
public import EFL13.M33Three.TenTriangle44R08.Plans000
public import EFL13.M33Three.TenTriangle44R08.Plans008
public import EFL13.M33Three.TenTriangle44R08.Plans016
public import EFL13.M33Three.TenTriangle44R08.Plans024
public import EFL13.M33Three.TenTriangle44R08.Plans032
public import EFL13.M33Three.TenTriangle44R08.Plans040
public import EFL13.M33Three.TenTriangle44R08.Plans048
public import EFL13.M33Three.TenTriangle44R08.Plans056
public import EFL13.M33Three.TenTriangle44R08.Plans064
public import EFL13.M33Three.TenTriangle44R08.Plans072
public import EFL13.M33Three.TenTriangle44R08.Plans080
public import EFL13.M33Three.TenTriangle44R08.Plans088
public import EFL13.M33Three.TenTriangle44R08.Plans096
public import EFL13.M33Three.TenTriangle44R08.Plans104

@[expose] public section
namespace EFL13M33Three.TenTriangle44R08
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def plans := ps0 ++ ps8 ++ ps16 ++ ps24 ++ ps32 ++ ps40 ++ ps48 ++ ps56 ++ ps64 ++ ps72 ++ ps80 ++ ps88 ++ ps96 ++ ps104
theorem valid_plans : plans.all (valid core xs)=true := by simp [plans,ps0_ok,ps8_ok,ps16_ok,ps24_ok,ps32_ok,ps40_ok,ps48_ok,ps56_ok,ps64_ok,ps72_ok,ps80_ok,ps88_ok,ps96_ok,ps104_ok]
end EFL13M33Three.TenTriangle44R08
