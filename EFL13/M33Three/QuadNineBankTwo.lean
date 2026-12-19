module
public import EFL13.M33Three.QuadNineSpanTwo00
public import EFL13.M33Three.QuadNineSpanTwo02
public import EFL13.M33Three.QuadNineSpanTwo04
public import EFL13.M33Three.QuadNineSpanTwo06
public import EFL13.M33Three.QuadNineSpanTwo08
public import EFL13.M33Three.QuadNineSpanTwo10
public import EFL13.M33Three.QuadNineSpanTwo12
public import EFL13.M33Three.QuadNineSpanTwo15
public import EFL13.M33Three.QuadNineSpanTwo18
public import EFL13.M33Three.QuadNineSpanTwo21
public import EFL13.M33Three.QuadNineSpanTwo25
public import EFL13.M33Three.QuadNineSpanTwo31
public import EFL13.M33Three.QuadNineSpanTwo40
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two
open Cells
set_option maxRecDepth 16384
theorem verified : pass 1 78 rs D = true := allOK (through 0 2 part00 (through 2 2 part02 (through 4 2 part04 (through 6 2 part06 (through 8 2 part08 (through 10 2 part10 (through 12 3 part12 (through 15 3 part15 (through 18 3 part18 (through 21 4 part21 (through 25 6 part25 (through 31 9 part31 (through 40 38 part40 last)))))))))))))
theorem bank : Bank3 left3 :=
  certify ls ok indexOK verified (by decide +kernel) (by decide +kernel) (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Two
