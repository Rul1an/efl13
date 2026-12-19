module
public import EFL13.M29Three.A29
@[expose] public section
namespace EFLM29Three.V29_05
open EFLM29Three.Check EFLM29Three.Geometry
open EFLM30Two.Transport (Sol)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open EFLM29Three.A29
def a20 : List Nat := [1572,1576,1584,1604,1608,1616,1632,1668,1672,1680,1696,1728,1796,1800,1808,1824,1856,1920,2059,2067,2073,2074,2083,2089,2090,2097,2098,2104,2115,2121,2122,2129,2130,2136,2145,2146,2152,2160,2179,2185,2186,2193,2194,2200,2209,2210,2216,2224,2241,2242,2248,2256,2272,2307,2313,2314,2321,2322,2328,2337,2338,2344,2352,2369]
private def rs20 : List Entry := []
theorem c20 : Covered es (part o f a20 qs) := certify es classes accepted rs20 (by decide +kernel) (by decide +kernel)
def a21 : List Nat := [2370,2376,2384,2400,2433,2434,2440,2448,2464,2496,2570,2578,2584,2594,2600,2608,2626,2632,2640,2656,2690,2696,2704,2720,2752,2818,2824,2832,2848,2880,2944,3081,3089,3096,3105,3112,3120,3137,3144,3152,3168,3201,3208,3216,3232,3264,3329,3336,3344,3360,3392,3456,3592,3600,3616,3648,3712,3840,4103,4614,5125,5636,6147,6658]
private def rs21 : List Entry := []
theorem c21 : Covered es (part o f a21 qs) := certify es classes accepted rs21 (by decide +kernel) (by decide +kernel)
def a22 : List Nat := [7169,7680]
private def rs22 : List Entry := []
theorem c22 : Covered es (part o f a22 qs) := certify es classes accepted rs22 (by decide +kernel) (by decide +kernel)
end EFLM29Three.V29_05
