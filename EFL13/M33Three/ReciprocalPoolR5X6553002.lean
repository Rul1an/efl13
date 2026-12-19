module
public meta import RecBits
public import EFL13.M33Three.ReciprocalQuickRows
public import EFL13.M33Three.ReciprocalInkX6553002
public import EFL13.M33Three.ReciprocalEarly
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X6553002
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
def r5 : List Card10 := [
  ((recBits% 10 0x640480810480c),0x28084080950004),
  ((recBits% 10 0x620500810480c),0x848109a1098),
  ((recBits% 10 0x6204208111012),0x44f401f0028010),
  ((recBits% 10 0x6084808111012),0x13283e00402442),
  ((recBits% 10 0x6204108112012),0x2c970001186841),
  ((recBits% 10 0x6044808112012),0x70413081800022),
  ((recBits% 10 0x620408811400c),0x7230880083ffff),
  ((recBits% 10 0x602480811400c),0x4204400ffc1e61),
  ((recBits% 10 0x640404a00480c),0x1002456870000),
  ((recBits% 10 0x6204048811012),0x1d09356a061618),
  ((recBits% 10 0x608404a011012),0x400100209dc0f8),
  ((recBits% 10 0x6204048412012),0x2a00a01f00e200),
  ((recBits% 10 0x604404a012012),0x42282086c06850),
  ((recBits% 10 0x602404a01400c),0x105ffff4088081),
  ((recBits% 10 0x601500a00480c),0x8ec280180116),
  ((recBits% 10 0x6014808811012),0x200c061d4ac5f),
  ((recBits% 10 0x601420a011012),0x4740081f04146),
  ((recBits% 10 0x6014808412012),0x4d88023201e80),
  ((recBits% 10 0x601410a012012),0x422002282b8021),
  ((recBits% 10 0x601408a01400c),0x7ff0480214a102)]
theorem index5 : Pool.pool roots book 5 = r5 := Few.pool_fast (eq_of_beq (by decide +kernel))
end EFL13M33Three.QuadNine.Walk10.X6553002
