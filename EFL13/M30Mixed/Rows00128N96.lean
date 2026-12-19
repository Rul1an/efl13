module
public import EFL13.Quick.PlanQuick
public import EFL13.M30Mixed.Plan
@[expose] public section
namespace EFLM30Mixed
open Finset EFL13Geometry EFLThreeFivesM25 EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def key128 : List Nat := [1025, 1026, 2052, 2056, 3072, 4097, 4100, 4104, 4112, 4128, 5120, 2098, 93]
theorem case128 : Sol key128 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2098, [2098]),(93, [93])],[(0,10),(1,10),(2,11),(3,11),(10,11),(0,12),(2,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key129 : List Nat := [1025, 1026, 2052, 2056, 3072, 4097, 4100, 4104, 4112, 4128, 5120, 2098, 199]
theorem case129 : Sol key129 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2098, [2098]),(199, [199])],[(0,10),(1,10),(2,11),(3,11),(10,11),(0,12),(2,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key130 : List Nat := [1025, 1026, 2052, 2056, 3072, 4097, 4100, 4104, 4112, 4128, 5120, 2098, 206]
theorem case130 : Sol key130 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2098, [2098]),(206, [206])],[(1,10),(0,10),(2,11),(3,11),(10,11),(2,12),(0,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key131 : List Nat := [1025, 1026, 2052, 2056, 3072, 4097, 4100, 4104, 4112, 4128, 5120, 2098, 1236]
theorem case131 : Sol key131 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2098, [2098]),(1236, [1236])],[(0,10),(1,10),(2,11),(3,11),(10,11),(2,12),(0,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key132 : List Nat := [1025, 1026, 2052, 2056, 3072, 4097, 4100, 4104, 4112, 4128, 5120, 2098, 213]
theorem case132 : Sol key132 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2098, [2098]),(213, [213])],[(0,10),(1,10),(2,11),(3,11),(10,11),(0,12),(2,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key133 : List Nat := [1025, 1026, 2052, 2056, 3072, 4097, 4100, 4104, 4112, 4128, 5120, 2098, 6592]
theorem case133 : Sol key133 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2098, [2098]),(6592, [6592])],[(1,10),(0,10),(2,11),(3,11),(10,11),(0,12),(2,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key134 : List Nat := [1025, 1026, 2052, 2056, 3072, 4097, 4100, 4104, 4112, 4128, 5120, 2098, 1488]
theorem case134 : Sol key134 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2098, [2098]),(1488, [1488])],[(0,10),(1,10),(2,11),(3,11),(10,11),(4,12),(0,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key135 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 5120, 6144, 1080, 79]
theorem case135 : Sol key135 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(79, [79])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key136 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 5120, 6144, 1080, 2147]
theorem case136 : Sol key136 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(2147, [2147])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key137 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 5120, 6144, 1080, 103]
theorem case137 : Sol key137 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(103, [103])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key138 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 5120, 6144, 1080, 203]
theorem case138 : Sol key138 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(203, [203])],[(0,10),(1,10),(3,11),(2,11),(4,11),(0,12),(1,12),(2,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key139 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 5120, 6144, 1080, 2273]
theorem case139 : Sol key139 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(2273, [2273])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key140 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 5120, 6144, 1080, 3520]
theorem case140 : Sol key140 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(3520, [3520])],[(0,10),(1,10),(2,11),(3,11),(4,11),(10,12),(0,12),(1,12),(2,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key141 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 5120, 6144, 1080, 4552]
theorem case141 : Sol key141 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(4552, [4552])],[(0,10),(1,10),(3,11),(2,11),(4,11),(0,12),(1,12),(2,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key142 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 4160, 6144, 120, 143]
theorem case142 : Sol key142 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(143, [143])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key143 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 4160, 6144, 120, 2211]
theorem case143 : Sol key143 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(2211, [2211])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key144 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 4160, 6144, 120, 167]
theorem case144 : Sol key144 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(167, [167])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key145 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 4160, 6144, 120, 5512]
theorem case145 : Sol key145 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(5512, [5512])],[(0,10),(1,10),(3,11),(2,11),(4,11),(0,12),(1,12),(2,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key146 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 4160, 6144, 120, 397]
theorem case146 : Sol key146 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(397, [397])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key147 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 4160, 6144, 120, 395]
theorem case147 : Sol key147 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(395, [395])],[(0,10),(1,10),(3,11),(2,11),(4,11),(0,12),(1,12),(2,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key148 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 4160, 6144, 120, 3488]
theorem case148 : Sol key148 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(3488, [3488])],[(0,10),(1,10),(2,11),(3,11),(4,11),(5,12),(0,12),(1,12),(2,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key149 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 4160, 6144, 120, 1444]
theorem case149 : Sol key149 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(1444, [1444])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(0,12),(1,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key150 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 4160, 6144, 120, 2465]
theorem case150 : Sol key150 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(2465, [2465])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key151 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 4160, 6144, 120, 421]
theorem case151 : Sol key151 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(421, [421])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key152 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 4160, 6144, 120, 5000]
theorem case152 : Sol key152 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(5000, [5000])],[(0,10),(1,10),(3,11),(2,11),(4,11),(0,12),(1,12),(2,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key153 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 4160, 6144, 120, 2976]
theorem case153 : Sol key153 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(2976, [2976])],[(0,10),(1,10),(2,11),(3,11),(4,11),(5,12),(0,12),(1,12),(2,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key154 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 4160, 6144, 120, 932]
theorem case154 : Sol key154 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(932, [932])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(0,12),(1,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key155 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4098, 4100, 5120, 27, 3296]
theorem case155 : Sol key155 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(3296, [3296])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(1,12),(2,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key156 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4098, 4100, 5120, 27, 1256]
theorem case156 : Sol key156 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(1256, [1256])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(1,12),(2,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key157 : List Nat := [1025, 1026, 1028, 2049, 2050, 2052, 2056, 4097, 4098, 4112, 5120, 27, 4204]
theorem case157 : Sol key157 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(4204, [4204])],[(2,10),(0,10),(1,10),(0,11),(1,11),(2,11),(3,11),(0,12),(1,12),(4,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key158 : List Nat := [1025, 1026, 1028, 2049, 2050, 2052, 2056, 4097, 4098, 4112, 5120, 27, 3184]
theorem case158 : Sol key158 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(3184, [3184])],[(0,10),(1,10),(2,10),(0,11),(1,11),(2,11),(3,11),(0,12),(1,12),(4,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key159 : List Nat := [1025, 1026, 1028, 2049, 2050, 2052, 2056, 4097, 4098, 4112, 5120, 27, 6368]
theorem case159 : Sol key159 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(6368, [6368])],[(0,11),(0,10),(1,10),(2,10),(1,11),(2,11),(3,11),(0,12),(1,12),(4,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key160 : List Nat := [1025, 1026, 1028, 2049, 2050, 2052, 2056, 4097, 4098, 4112, 5120, 27, 4328]
theorem case160 : Sol key160 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(4328, [4328])],[(3,11),(0,11),(0,10),(1,10),(2,10),(1,11),(2,11),(0,12),(1,12),(4,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key161 : List Nat := [1025, 1026, 1028, 2049, 2050, 2052, 2056, 4097, 4098, 4112, 5120, 27, 1256]
theorem case161 : Sol key161 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(1256, [1256])],[(0,10),(1,10),(2,10),(0,11),(1,11),(2,11),(3,11),(0,12),(1,12),(4,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key162 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4100, 5120, 6144, 4152, 203]
theorem case162 : Sol key162 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4152, [4152]),(203, [203])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(2,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key163 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4100, 5120, 6144, 4152, 5056]
theorem case163 : Sol key163 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4152, [4152]),(5056, [5056])],[(3,11),(4,11),(5,11),(0,12),(0,10),(1,10),(2,10),(1,12),(2,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key164 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 6144, 3120, 31]
theorem case164 : Sol key164 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3120, [3120]),(31, [31])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key165 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 6144, 3120, 1102]
theorem case165 : Sol key165 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3120, [3120]),(1102, [1102])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key166 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 6144, 3120, 87]
theorem case166 : Sol key166 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3120, [3120]),(87, [87])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key167 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 6144, 3120, 94]
theorem case167 : Sol key167 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3120, [3120]),(94, [94])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key168 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 6144, 3120, 1222]
theorem case168 : Sol key168 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3120, [3120]),(1222, [1222])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key169 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 6144, 3120, 211]
theorem case169 : Sol key169 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3120, [3120]),(211, [211])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key170 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 6144, 3120, 214]
theorem case170 : Sol key170 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3120, [3120]),(214, [214])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key171 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 4160, 1136, 31]
theorem case171 : Sol key171 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(31, [31])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key172 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 4160, 1136, 1166]
theorem case172 : Sol key172 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(1166, [1166])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key173 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 4160, 1136, 151]
theorem case173 : Sol key173 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(151, [151])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key174 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 4160, 1136, 158]
theorem case174 : Sol key174 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(158, [158])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key175 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 4160, 1136, 1414]
theorem case175 : Sol key175 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(1414, [1414])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key176 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 4160, 1136, 403]
theorem case176 : Sol key176 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(403, [403])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key177 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 4160, 1136, 406]
theorem case177 : Sol key177 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(406, [406])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key178 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 4160, 1136, 4993]
theorem case178 : Sol key178 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(4993, [4993])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key179 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 4160, 1136, 914]
theorem case179 : Sol key179 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(914, [914])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key180 : List Nat := [1025, 2050, 2052, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 4160, 1136, 158]
theorem case180 : Sol key180 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(158, [158])],[(0,10),(1,11),(2,11),(3,11),(4,11),(1,12),(0,12),(2,12),(3,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key181 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 4160, 2160, 31]
theorem case181 : Sol key181 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2160, [2160]),(31, [31])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key182 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 4160, 2160, 151]
theorem case182 : Sol key182 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2160, [2160]),(151, [151])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key183 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 4160, 2160, 403]
theorem case183 : Sol key183 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2160, [2160]),(403, [403])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key184 : List Nat := [1025, 1026, 2052, 2056, 3072, 4097, 4100, 4112, 4128, 5120, 6144, 58, 213]
theorem case184 : Sol key184 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(213, [213])],[(0,10),(1,10),(2,11),(3,11),(10,11),(0,12),(2,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key185 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 5120, 6144, 4148, 1240]
theorem case185 : Sol key185 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4148, [4148]),(1240, [1240])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key186 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 5120, 6144, 4148, 217]
theorem case186 : Sol key186 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4148, [4148]),(217, [217])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key187 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 5120, 6144, 4148, 5056]
theorem case187 : Sol key187 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4148, [4148]),(5056, [5056])],[(2,10),(0,10),(1,10),(4,11),(3,11),(5,11),(0,12),(1,12),(3,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key188 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 4097, 4104, 4112, 4128, 5120, 6150, 203]
theorem case188 : Sol key188 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6150, [6150]),(203, [203])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key189 : List Nat := [1025, 1026, 2052, 2056, 3072, 4097, 4098, 4112, 4128, 5120, 6144, 60, 2131]
theorem case189 : Sol key189 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60, [60]),(2131, [2131])],[(0,10),(1,10),(2,11),(3,11),(10,11),(0,12),(1,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key190 : List Nat := [1025, 1026, 2052, 2056, 3072, 4097, 4098, 4112, 4128, 5120, 6144, 60, 199]
theorem case190 : Sol key190 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60, [60]),(199, [199])],[(0,10),(1,10),(2,11),(3,11),(10,11),(0,12),(1,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key191 : List Nat := [1025, 1026, 2052, 2056, 3072, 4097, 4098, 4112, 4128, 5120, 6144, 60, 2257]
theorem case191 : Sol key191 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60, [60]),(2257, [2257])],[(0,10),(1,10),(2,11),(3,11),(10,11),(0,12),(1,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key192 : List Nat := [1025, 1026, 2052, 2056, 3072, 4097, 4098, 4112, 4128, 5120, 6144, 60, 4548]
theorem case192 : Sol key192 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60, [60]),(4548, [4548])],[(2,11),(3,11),(10,11),(0,10),(1,10),(0,12),(1,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key193 : List Nat := [1025, 1026, 2052, 2056, 3072, 4097, 4098, 4112, 4128, 5120, 6144, 60, 2512]
theorem case193 : Sol key193 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60, [60]),(2512, [2512])],[(2,11),(3,11),(10,11),(0,10),(1,10),(4,12),(0,12),(1,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key194 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 4097, 4104, 4112, 4128, 5120, 6150, 91]
theorem case194 : Sol key194 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6150, [6150]),(91, [91])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key195 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 2112, 4097, 4098, 4100, 4104, 1136, 155]
theorem case195 : Sol key195 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(155, [155])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(6,11),(0,12),(1,12),(2,12),(3,12)]⟩ (Plan.of_quick (by decide +kernel))

def key196 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 2112, 4097, 4098, 4100, 4104, 1136, 409]
theorem case196 : Sol key196 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(409, [409])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(6,11),(0,12),(1,12),(2,12),(3,12)]⟩ (Plan.of_quick (by decide +kernel))

def key197 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 2112, 4097, 4098, 4100, 4104, 1136, 403]
theorem case197 : Sol key197 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(403, [403])],[(0,10),(1,10),(2,10),(4,11),(3,11),(5,11),(6,11),(0,12),(1,12),(2,12),(3,12)]⟩ (Plan.of_quick (by decide +kernel))

def key198 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 2112, 4097, 4098, 4100, 4104, 1136, 1928]
theorem case198 : Sol key198 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(1928, [1928])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(6,11),(0,12),(1,12),(2,12),(3,12)]⟩ (Plan.of_quick (by decide +kernel))

def key199 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 2112, 4097, 4098, 4100, 4104, 1136, 913]
theorem case199 : Sol key199 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(913, [913])],[(0,10),(1,10),(2,10),(4,11),(3,11),(5,11),(6,11),(0,12),(1,12),(2,12),(3,12)]⟩ (Plan.of_quick (by decide +kernel))

def key200 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4104, 4160, 1136, 155]
theorem case200 : Sol key200 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(155, [155])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key201 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4104, 4160, 1136, 7552]
theorem case201 : Sol key201 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(7552, [7552])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key202 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4104, 4160, 1136, 4497]
theorem case202 : Sol key202 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(4497, [4497])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key203 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4104, 4160, 1136, 403]
theorem case203 : Sol key203 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(403, [403])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key204 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4104, 4160, 1136, 1928]
theorem case204 : Sol key204 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(1928, [1928])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key205 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4104, 4160, 1136, 410]
theorem case205 : Sol key205 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(410, [410])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key206 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4104, 4160, 1136, 914]
theorem case206 : Sol key206 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(914, [914])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key207 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 4097, 4104, 4112, 4128, 5120, 6150, 59]
theorem case207 : Sol key207 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6150, [6150]),(59, [59])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key208 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 4097, 4104, 4112, 4128, 5120, 6150, 1144]
theorem case208 : Sol key208 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6150, [6150]),(1144, [1144])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key209 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 4097, 4104, 4112, 4128, 5120, 6150, 122]
theorem case209 : Sol key209 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6150, [6150]),(122, [122])],[(1,10),(0,10),(2,10),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key210 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 4097, 4104, 4112, 4128, 5120, 6150, 1240]
theorem case210 : Sol key210 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6150, [6150]),(1240, [1240])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key211 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 4097, 4104, 4112, 4128, 5120, 6150, 218]
theorem case211 : Sol key211 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6150, [6150]),(218, [218])],[(1,10),(0,10),(2,10),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key212 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4104, 4160, 1136, 2246]
theorem case212 : Sol key212 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(2246, [2246])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key213 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4104, 4160, 1136, 206]
theorem case213 : Sol key213 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(206, [206])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key214 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4104, 4160, 1136, 2498]
theorem case214 : Sol key214 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(2498, [2498])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key215 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4104, 4160, 1136, 457]
theorem case215 : Sol key215 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(457, [457])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key216 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4104, 4160, 1136, 961]
theorem case216 : Sol key216 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(961, [961])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key217 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4104, 4160, 1136, 79]
theorem case217 : Sol key217 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(79, [79])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key218 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4104, 4160, 1136, 203]
theorem case218 : Sol key218 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(203, [203])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key219 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4104, 4160, 1136, 199]
theorem case219 : Sol key219 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(199, [199])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key220 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4104, 4160, 1136, 451]
theorem case220 : Sol key220 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(451, [451])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key221 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4104, 4160, 1136, 458]
theorem case221 : Sol key221 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(458, [458])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key222 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4104, 4160, 1136, 31]
theorem case222 : Sol key222 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(31, [31])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key223 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4104, 4160, 1136, 158]
theorem case223 : Sol key223 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(158, [158])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))
def keysR00128N96 := [key128,key129,key130,key131,key132,key133,key134,key135,key136,key137,key138,key139,key140,key141,key142,key143,key144,key145,key146,key147,key148,key149,key150,key151,key152,key153,key154,key155,key156,key157,key158,key159,key160,key161,key162,key163,key164,key165,key166,key167,key168,key169,key170,key171,key172,key173,key174,key175,key176,key177,key178,key179,key180,key181,key182,key183,key184,key185,key186,key187,key188,key189,key190,key191,key192,key193,key194,key195,key196,key197,key198,key199,key200,key201,key202,key203,key204,key205,key206,key207,key208,key209,key210,key211,key212,key213,key214,key215,key216,key217,key218,key219,key220,key221,key222,key223]
theorem checkedR00128N96 : ∀ k ∈ keysR00128N96, Sol k :=
  cons_solved case128 <| cons_solved case129 <| cons_solved case130 <| cons_solved case131 <| cons_solved case132 <| cons_solved case133 <| cons_solved case134 <| cons_solved case135 <| cons_solved case136 <| cons_solved case137 <| cons_solved case138 <| cons_solved case139 <| cons_solved case140 <| cons_solved case141 <| cons_solved case142 <| cons_solved case143 <| cons_solved case144 <| cons_solved case145 <| cons_solved case146 <| cons_solved case147 <| cons_solved case148 <| cons_solved case149 <| cons_solved case150 <| cons_solved case151 <| cons_solved case152 <| cons_solved case153 <| cons_solved case154 <| cons_solved case155 <| cons_solved case156 <| cons_solved case157 <| cons_solved case158 <| cons_solved case159 <| cons_solved case160 <| cons_solved case161 <| cons_solved case162 <| cons_solved case163 <| cons_solved case164 <| cons_solved case165 <| cons_solved case166 <| cons_solved case167 <| cons_solved case168 <| cons_solved case169 <| cons_solved case170 <| cons_solved case171 <| cons_solved case172 <| cons_solved case173 <| cons_solved case174 <| cons_solved case175 <| cons_solved case176 <| cons_solved case177 <| cons_solved case178 <| cons_solved case179 <| cons_solved case180 <| cons_solved case181 <| cons_solved case182 <| cons_solved case183 <| cons_solved case184 <| cons_solved case185 <| cons_solved case186 <| cons_solved case187 <| cons_solved case188 <| cons_solved case189 <| cons_solved case190 <| cons_solved case191 <| cons_solved case192 <| cons_solved case193 <| cons_solved case194 <| cons_solved case195 <| cons_solved case196 <| cons_solved case197 <| cons_solved case198 <| cons_solved case199 <| cons_solved case200 <| cons_solved case201 <| cons_solved case202 <| cons_solved case203 <| cons_solved case204 <| cons_solved case205 <| cons_solved case206 <| cons_solved case207 <| cons_solved case208 <| cons_solved case209 <| cons_solved case210 <| cons_solved case211 <| cons_solved case212 <| cons_solved case213 <| cons_solved case214 <| cons_solved case215 <| cons_solved case216 <| cons_solved case217 <| cons_solved case218 <| cons_solved case219 <| cons_solved case220 <| cons_solved case221 <| cons_solved case222 <| cons_solved case223 <| by simp
end EFLM30Mixed
