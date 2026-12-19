module
public import EFL13.M33Three.TenTriangle44R13.Plans000
public import EFL13.M33Three.TenTriangle44R13.Plans008
public import EFL13.M33Three.TenTriangle44R13.Plans016
public import EFL13.M33Three.TenTriangle44R13.Plans024
public import EFL13.M33Three.TenTriangle44R13.Plans032
public import EFL13.M33Three.TenTriangle44R13.Plans040
public import EFL13.M33Three.TenTriangle44R13.Plans048
public import EFL13.M33Three.TenTriangle44R13.Plans056
public import EFL13.M33Three.TenTriangle44R13.Plans064
public import EFL13.M33Three.TenTriangle44R13.Plans072
public import EFL13.M33Three.TenTriangle44R13.Plans080
public import EFL13.M33Three.TenTriangle44R13.Plans088
public import EFL13.M33Three.TenTriangle44R13.Plans096
public import EFL13.M33Three.TenTriangle44R13.Plans104
public import EFL13.M33Three.TenTriangle44R13.Plans112
public import EFL13.M33Three.TenTriangle44R13.Plans120
public import EFL13.M33Three.TenTriangle44R13.Plans128
public import EFL13.M33Three.TenTriangle44R13.Plans136
public import EFL13.M33Three.TenTriangle44R13.Plans144
public import EFL13.M33Three.TenTriangle44R13.Plans152

@[expose] public section
namespace EFL13M33Three.TenTriangle44R13
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def plans := ps0 ++ ps8 ++ ps16 ++ ps24 ++ ps32 ++ ps40 ++ ps48 ++ ps56 ++ ps64 ++ ps72 ++ ps80 ++ ps88 ++ ps96 ++ ps104 ++ ps112 ++ ps120 ++ ps128 ++ ps136 ++ ps144 ++ ps152
theorem valid_plans : plans.all (valid core xs)=true := by simp [plans,ps0_ok,ps8_ok,ps16_ok,ps24_ok,ps32_ok,ps40_ok,ps48_ok,ps56_ok,ps64_ok,ps72_ok,ps80_ok,ps88_ok,ps96_ok,ps104_ok,ps112_ok,ps120_ok,ps128_ok,ps136_ok,ps144_ok,ps152_ok]
end EFL13M33Three.TenTriangle44R13
