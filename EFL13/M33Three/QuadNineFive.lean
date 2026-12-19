module
public import EFL13.M33Three.QuadNineCheck
@[expose] public section
namespace EFL13M33Three.QuadNine
open EFL13Completion
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def seed0 : List Nat := [515, 524, 560, 704, 1029, 1034, 1104, 1184, 7680]
def map0 (j : Fin 13) : List Nat := if j.val=0 then [7680, 9, 34, 20, 384] else if j.val=1 then [515, 1184, 4100, 72, 2304] else if j.val=2 then [524, 257, 66, 2080, 4224] else if j.val=3 then [560, 1029, 258, 136, 4160] else if j.val=4 then [704, 1034, 17, 2052, 288] else if j.val=5 then [65, 18, 132, 40, 768] else if j.val=6 then [129, 6, 2056, 272, 4128] else if j.val=7 then [1104, 33, 4098, 260, 2176] else if j.val=8 then [2049, 130, 36, 24, 4352] else if j.val=9 then [4097, 2050, 264, 144, 96] else if j.val=10 then [4104, 2064, 320] else if j.val=11 then [4112, 2112, 1280] else [68]
theorem safe0 : Colorable (completion (base seed0)) := by
  apply exactCover map0
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

def seed1 : List Nat := [515, 524, 560, 704, 1029, 1034, 1104, 1312, 7680]
def map1 (j : Fin 13) : List Nat := if j.val=0 then [7680, 129, 34, 72, 272] else if j.val=1 then [704, 1312, 4097, 2050, 24] else if j.val=2 then [515, 1104, 4100, 2056, 384] else if j.val=3 then [524, 257, 66, 2064, 4128, 1152] else if j.val=4 then [560, 1029, 130, 264, 4160] else if j.val=5 then [1034, 33, 132, 4112, 2112, 768] else if j.val=6 then [2049, 6, 136, 96, 4352] else if j.val=7 then [9, 4098, 36, 144, 2304] else if j.val=8 then [17, 258, 68, 4104, 160] else if j.val=9 then [65, 18, 260, 40, 2176] else if j.val=10 then [20, 2080, 320, 4224] else if j.val=11 then [2052] else []
theorem safe1 : Colorable (completion (base seed1)) := by
  apply exactCover map1
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

def seed2 : List Nat := [515, 524, 560, 704, 1029, 1042, 1064, 1344, 7680]
def map2 (j : Fin 13) : List Nat := if j.val=0 then [7680, 65, 258, 132, 24] else if j.val=1 then [704, 1042, 33, 4100, 264] else if j.val=2 then [524, 1344, 17, 4128, 2176] else if j.val=3 then [560, 1029, 10, 2112, 384] else if j.val=4 then [515, 1064, 20, 4160, 2304] else if j.val=5 then [257, 66, 136, 4112, 2080] else if j.val=6 then [9, 2050, 68, 144, 288] else if j.val=7 then [2049, 6, 72, 272, 4224] else if j.val=8 then [129, 36, 2056, 80, 4352] else if j.val=9 then [130, 260, 4104, 2064, 96] else if j.val=10 then [4097, 34, 2052, 1152, 768] else if j.val=11 then [4098, 160] else []
theorem safe2 : Colorable (completion (base seed2)) := by
  apply exactCover map2
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

def seed3 : List Nat := [515, 524, 560, 704, 1029, 1042, 1096, 1184, 7680]
def map3 (j : Fin 13) : List Nat := if j.val=0 then [7680, 257, 130, 36, 80] else if j.val=1 then [515, 1096, 260, 4112, 2176] else if j.val=2 then [524, 1184, 17, 258, 2112] else if j.val=3 then [560, 1029, 2050, 264, 4160] else if j.val=4 then [704, 33, 4098, 2052, 24, 1280] else if j.val=5 then [1042, 129, 4100, 2056, 96, 768] else if j.val=6 then [9, 68, 2064, 288, 4224] else if j.val=7 then [65, 20, 4104, 2080, 384] else if j.val=8 then [2049, 66, 136, 272, 4128] else if j.val=9 then [4097, 6, 40, 144, 320] else if j.val=10 then [10, 132, 2304] else if j.val=11 then [34, 4352] else []
theorem safe3 : Colorable (completion (base seed3)) := by
  apply exactCover map3
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

def seed4 : List Nat := [515, 524, 560, 704, 1029, 1042, 1096, 1312, 7680]
def map4 (j : Fin 13) : List Nat := if j.val=0 then [7680, 129, 34, 260, 24] else if j.val=1 then [704, 1312, 17, 4098, 2052] else if j.val=2 then [515, 1096, 4100, 2064, 384] else if j.val=3 then [524, 1042, 257, 160, 4160] else if j.val=4 then [560, 1029, 130, 4104, 2304] else if j.val=5 then [4097, 10, 68, 2080, 1152, 768] else if j.val=6 then [65, 2050, 136, 272, 4128] else if j.val=7 then [9, 258, 132, 4112, 96] else if j.val=8 then [33, 6, 144, 2112, 4352] else if j.val=9 then [66, 36, 264, 2176] else if j.val=10 then [2049, 20, 40, 320, 4224] else if j.val=11 then [2056, 80] else []
theorem safe4 : Colorable (completion (base seed4)) := by
  apply exactCover map4
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine
