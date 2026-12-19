module
public meta import RecBits
public import EFL13.M33Three.ReciprocalQuickRows
public import EFL13.M33Three.ReciprocalInkX6553018
public import EFL13.M33Three.ReciprocalEarly
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X6553018
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
def r5 : List Card10 := [
  ((recBits% 10 0x6084408410821),0x192101d280203fff),
  ((recBits% 10 0x6044408810821),0x8444044098fffc02e),
  ((recBits% 10 0x6104088412021),0x81000741ff0b000c2),
  ((recBits% 10 0x6024408412021),0xe04803fe608013050),
  ((recBits% 10 0x6104088810424),0x68064c8300009421f),
  ((recBits% 10 0x6084088410430),0xcf3849400027e0009),
  ((recBits% 10 0x6044088810430),0x1b8038060028015394),
  ((recBits% 10 0x6024408810424),0x105247200cf3428c80),
  ((recBits% 10 0x6084408110824),0x12078424f05200201),
  ((recBits% 10 0x6104088112024),0x49200c0b01201c071),
  ((recBits% 10 0x6044088112030),0x48000806208bc00),
  ((recBits% 10 0x6024408112024),0x1ff1010e8000000000),
  ((recBits% 10 0x6104048810824),0xf9083c20080202a),
  ((recBits% 10 0x6084048410830),0xc2943c06980a0e002),
  ((recBits% 10 0x6044048810830),0x1080017c0970086024),
  ((recBits% 10 0x6024048412030),0x2208cc21001e02b21),
  ((recBits% 10 0x6014408810824),0x7180583912282a00),
  ((recBits% 10 0x6014088412030),0xcd450a08e018810)]
theorem index5 : Pool.pool roots book 5 = r5 := Few.pool_fast (eq_of_beq (by decide +kernel))
end EFL13M33Three.QuadNine.Walk10.X6553018
