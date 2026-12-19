module
public import EFL13.Quick.PlanQuick
public import EFL13.M30Mixed.Plan
@[expose] public section
namespace EFLM30Mixed
open Finset EFL13Geometry EFLThreeFivesM25 EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def key3200 : List Nat := [513, 514, 1025, 1028, 2056, 2064, 2080, 4098, 4104, 4160, 6144, 116, 4497]
theorem case3200 : Sol key3200 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(4497, [4497])],[(0,9),(1,9),(0,10),(2,10),(4,11),(3,11),(5,11),(1,12),(3,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3201 : List Nat := [513, 514, 1025, 1028, 2056, 2064, 2080, 4098, 4104, 4160, 6144, 116, 403]
theorem case3201 : Sol key3201 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(403, [403])],[(0,9),(1,9),(0,10),(2,10),(4,11),(3,11),(5,11),(1,12),(3,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3202 : List Nat := [513, 514, 1025, 1028, 2056, 2064, 2080, 4098, 4104, 4160, 6144, 116, 1432]
theorem case3202 : Sol key3202 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(1432, [1432])],[(0,9),(1,9),(0,10),(2,10),(3,11),(4,11),(5,11),(1,12),(3,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3203 : List Nat := [513, 514, 1025, 1028, 2056, 2064, 2080, 4098, 4104, 4160, 6144, 116, 410]
theorem case3203 : Sol key3203 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(410, [410])],[(0,9),(1,9),(0,10),(2,10),(3,11),(4,11),(5,11),(1,12),(3,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3204 : List Nat := [513, 514, 1025, 1028, 2056, 2064, 2080, 4098, 4104, 4160, 6144, 116, 920]
theorem case3204 : Sol key3204 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(920, [920])],[(0,9),(1,9),(0,10),(2,10),(3,11),(4,11),(5,11),(1,12),(3,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3205 : List Nat := [513, 514, 1025, 1028, 2056, 2064, 2080, 4098, 4104, 4160, 6144, 116, 409]
theorem case3205 : Sol key3205 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(409, [409])],[(0,9),(1,9),(0,10),(2,10),(3,11),(4,11),(5,11),(1,12),(3,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3206 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2080, 4098, 4112, 4128, 4160, 2124, 692]
theorem case3206 : Sol key3206 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2124, [2124]),(692, [692])],[(0,9),(1,9),(2,10),(3,10),(0,11),(4,11),(5,11),(1,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3207 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2080, 4098, 4112, 4128, 4160, 2124, 752]
theorem case3207 : Sol key3207 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2124, [2124]),(752, [752])],[(0,9),(1,9),(2,10),(3,10),(0,11),(4,11),(5,11),(1,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3208 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2080, 4098, 4112, 4128, 4160, 2124, 7040]
theorem case3208 : Sol key3208 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2124, [2124]),(7040, [7040])],[(0,9),(1,9),(2,10),(3,10),(0,11),(4,11),(5,11),(1,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3209 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2080, 4098, 4112, 4128, 4160, 2124, 436]
theorem case3209 : Sol key3209 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2124, [2124]),(436, [436])],[(0,9),(1,9),(2,10),(3,10),(0,11),(4,11),(5,11),(1,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3210 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2080, 4098, 4112, 4128, 4160, 2124, 496]
theorem case3210 : Sol key3210 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2124, [2124]),(496, [496])],[(0,9),(1,9),(2,10),(3,10),(0,11),(4,11),(5,11),(1,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3211 : List Nat := [513, 1025, 1026, 2050, 2052, 2056, 2560, 4098, 4100, 4112, 4608, 538, 4328]
theorem case3211 : Sol key3211 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(538, [538]),(4328, [4328])],[(0,9),(0,10),(1,10),(1,11),(2,11),(3,11),(9,11),(1,12),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3212 : List Nat := [513, 1025, 1026, 2050, 2052, 2056, 2560, 4098, 4100, 4112, 4608, 538, 6368]
theorem case3212 : Sol key3212 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(538, [538]),(6368, [6368])],[(0,9),(0,10),(1,10),(1,11),(2,11),(3,11),(9,11),(1,12),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3213 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4097, 4098, 4100, 4608, 57, 5320]
theorem case3213 : Sol key3213 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(5320, [5320])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(0,12),(1,12),(2,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3214 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4097, 4098, 4100, 4608, 57, 1736]
theorem case3214 : Sol key3214 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(1736, [1736])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(0,12),(1,12),(2,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3215 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4097, 4098, 4100, 4608, 57, 1473]
theorem case3215 : Sol key3215 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(1473, [1473])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(0,12),(1,12),(2,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3216 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 2112, 4097, 4098, 4100, 4608, 120, 1417]
theorem case3216 : Sol key3216 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(1417, [1417])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(6,11),(0,12),(1,12),(2,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3217 : List Nat := [513, 1026, 1028, 2049, 2050, 2052, 2056, 4097, 4098, 4100, 4608, 15, 7216]
theorem case3217 : Sol key3217 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(15, [15]),(7216, [7216])],[(0,9),(1,10),(2,10),(0,11),(1,11),(2,11),(3,11),(0,12),(1,12),(2,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3218 : List Nat := [513, 1026, 1028, 2049, 2050, 2052, 2056, 4097, 4098, 4100, 4608, 15, 3632]
theorem case3218 : Sol key3218 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(15, [15]),(3632, [3632])],[(0,9),(1,10),(2,10),(0,11),(1,11),(2,11),(3,11),(0,12),(1,12),(2,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3219 : List Nat := [513, 1026, 1028, 2049, 2050, 2052, 2056, 4097, 4098, 4100, 4608, 15, 5176]
theorem case3219 : Sol key3219 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(15, [15]),(5176, [5176])],[(0,9),(1,10),(2,10),(0,11),(1,11),(2,11),(3,11),(0,12),(1,12),(2,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3220 : List Nat := [513, 1026, 1028, 2049, 2050, 2052, 2056, 4097, 4098, 4100, 4608, 15, 1592]
theorem case3220 : Sol key3220 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(15, [15]),(1592, [1592])],[(0,9),(1,10),(2,10),(0,11),(1,11),(2,11),(3,11),(0,12),(1,12),(2,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3221 : List Nat := [513, 1026, 1028, 2049, 2050, 2052, 2056, 4097, 4098, 4100, 4608, 15, 6256]
theorem case3221 : Sol key3221 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(15, [15]),(6256, [6256])],[(0,9),(1,10),(2,10),(0,11),(1,11),(2,11),(3,11),(0,12),(1,12),(2,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3222 : List Nat := [513, 1026, 1028, 2049, 2050, 2052, 2056, 4097, 4098, 4100, 4608, 15, 1137]
theorem case3222 : Sol key3222 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(15, [15]),(1137, [1137])],[(0,9),(1,10),(2,10),(0,11),(1,11),(2,11),(3,11),(0,12),(1,12),(2,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3223 : List Nat := [513, 1026, 1028, 2049, 2050, 2052, 2056, 4097, 4098, 4100, 4608, 15, 4216]
theorem case3223 : Sol key3223 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(15, [15]),(4216, [4216])],[(0,9),(1,10),(2,10),(0,11),(1,11),(2,11),(3,11),(0,12),(1,12),(2,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3224 : List Nat := [513, 514, 1028, 1032, 2052, 2064, 2560, 4100, 4104, 4608, 6144, 23, 620]
theorem case3224 : Sol key3224 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(23, [23]),(620, [620])],[(0,9),(1,9),(2,10),(3,10),(2,11),(4,11),(9,11),(2,12),(3,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3225 : List Nat := [513, 514, 1028, 1032, 2052, 2064, 2560, 4100, 4104, 4608, 6144, 23, 1648]
theorem case3225 : Sol key3225 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(23, [23]),(1648, [1648])],[(0,9),(1,9),(2,10),(3,10),(2,11),(4,11),(9,11),(2,12),(3,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3226 : List Nat := [513, 514, 1028, 1032, 2052, 2064, 2560, 4100, 4104, 4608, 6144, 23, 5232]
theorem case3226 : Sol key3226 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(23, [23]),(5232, [5232])],[(0,9),(1,9),(2,10),(3,10),(2,11),(4,11),(9,11),(2,12),(3,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3227 : List Nat := [513, 514, 1028, 1032, 2052, 2064, 2560, 4100, 4104, 4608, 6144, 23, 2153]
theorem case3227 : Sol key3227 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(23, [23]),(2153, [2153])],[(0,9),(1,9),(2,10),(3,10),(2,11),(4,11),(9,11),(2,12),(3,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3228 : List Nat := [513, 514, 1028, 1032, 2052, 2064, 2560, 4100, 4104, 4608, 6144, 23, 5217]
theorem case3228 : Sol key3228 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(23, [23]),(5217, [5217])],[(0,9),(1,9),(2,10),(3,10),(2,11),(4,11),(9,11),(2,12),(3,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3229 : List Nat := [513, 514, 1028, 1032, 2052, 2064, 2560, 4100, 4104, 4608, 6144, 23, 3169]
theorem case3229 : Sol key3229 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(23, [23]),(3169, [3169])],[(0,9),(1,9),(2,10),(3,10),(2,11),(4,11),(9,11),(2,12),(3,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3230 : List Nat := [513, 514, 1028, 1032, 2052, 2064, 2560, 4100, 4104, 4608, 6144, 23, 740]
theorem case3230 : Sol key3230 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(23, [23]),(740, [740])],[(0,9),(1,9),(2,10),(3,10),(2,11),(4,11),(9,11),(2,12),(3,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3231 : List Nat := [513, 514, 1028, 1032, 2052, 2064, 2560, 4100, 4104, 4608, 6144, 23, 4336]
theorem case3231 : Sol key3231 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(23, [23]),(4336, [4336])],[(0,9),(1,9),(2,10),(3,10),(2,11),(4,11),(9,11),(2,12),(3,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3232 : List Nat := [513, 514, 1028, 1032, 2052, 2064, 2560, 4100, 4104, 4608, 6144, 23, 4321]
theorem case3232 : Sol key3232 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(23, [23]),(4321, [4321])],[(0,9),(1,9),(2,10),(3,10),(2,11),(4,11),(9,11),(2,12),(3,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3233 : List Nat := [513, 514, 1028, 1032, 2052, 2064, 2560, 4100, 4104, 4608, 6144, 23, 2273]
theorem case3233 : Sol key3233 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(23, [23]),(2273, [2273])],[(0,9),(1,9),(2,10),(3,10),(2,11),(4,11),(9,11),(2,12),(3,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3234 : List Nat := [257, 514, 1025, 1028, 2049, 2050, 3072, 4097, 4104, 4608, 5120, 2316, 565]
theorem case3234 : Sol key3234 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2316, [2316]),(565, [565])],[(0,8),(1,9),(0,10),(2,10),(0,11),(1,11),(10,11),(0,12),(3,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3235 : List Nat := [257, 514, 1025, 1028, 2049, 2050, 3072, 4097, 4104, 4608, 5120, 2316, 4150]
theorem case3235 : Sol key3235 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2316, [2316]),(4150, [4150])],[(0,8),(1,9),(2,10),(0,10),(0,11),(1,11),(10,11),(0,12),(3,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3236 : List Nat := [257, 514, 1025, 1028, 2049, 2050, 3072, 4097, 4104, 4608, 5120, 2316, 55]
theorem case3236 : Sol key3236 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2316, [2316]),(55, [55])],[(0,8),(1,9),(0,10),(2,10),(0,11),(1,11),(10,11),(0,12),(3,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3237 : List Nat := [257, 514, 1025, 1028, 2049, 2050, 3072, 4097, 4104, 4608, 5120, 2316, 569]
theorem case3237 : Sol key3237 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2316, [2316]),(569, [569])],[(0,8),(1,9),(0,10),(2,10),(0,11),(1,11),(10,11),(0,12),(3,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3238 : List Nat := [257, 514, 1025, 1028, 2049, 2050, 3072, 4097, 4104, 4608, 5120, 2316, 59]
theorem case3238 : Sol key3238 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2316, [2316]),(59, [59])],[(0,8),(1,9),(0,10),(2,10),(0,11),(1,11),(10,11),(0,12),(3,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3239 : List Nat := [257, 514, 1025, 1028, 2049, 2050, 3072, 4097, 4104, 4608, 5120, 2316, 117]
theorem case3239 : Sol key3239 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2316, [2316]),(117, [117])],[(0,8),(1,9),(0,10),(2,10),(0,11),(1,11),(10,11),(0,12),(3,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3240 : List Nat := [257, 514, 1025, 1028, 2049, 2050, 3072, 4097, 4104, 4608, 5120, 2316, 121]
theorem case3240 : Sol key3240 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2316, [2316]),(121, [121])],[(0,8),(1,9),(0,10),(2,10),(0,11),(1,11),(10,11),(0,12),(3,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3241 : List Nat := [513, 514, 1025, 1028, 2052, 2056, 2560, 4097, 4100, 4608, 6144, 15, 5170]
theorem case3241 : Sol key3241 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(15, [15]),(5170, [5170])],[(1,9),(0,9),(0,10),(2,10),(2,11),(3,11),(9,11),(0,12),(2,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3242 : List Nat := [513, 514, 1025, 1028, 2052, 2056, 2560, 4097, 4100, 4608, 6144, 15, 3122]
theorem case3242 : Sol key3242 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(15, [15]),(3122, [3122])],[(1,9),(0,9),(0,10),(2,10),(2,11),(3,11),(9,11),(0,12),(2,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3243 : List Nat := [513, 514, 1025, 1028, 2052, 2056, 2560, 4097, 4100, 4608, 6144, 15, 2161]
theorem case3243 : Sol key3243 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(15, [15]),(2161, [2161])],[(0,9),(1,9),(0,10),(2,10),(2,11),(3,11),(9,11),(0,12),(2,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3244 : List Nat := [513, 514, 1025, 1028, 2052, 2056, 2560, 4097, 4100, 4608, 6144, 15, 4210]
theorem case3244 : Sol key3244 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(15, [15]),(4210, [4210])],[(1,9),(0,9),(0,10),(2,10),(2,11),(3,11),(9,11),(0,12),(2,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3245 : List Nat := [513, 514, 1025, 1028, 2052, 2056, 2560, 4097, 4104, 4112, 4608, 2067, 572]
theorem case3245 : Sol key3245 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2067, [2067]),(572, [572])],[(0,9),(1,9),(0,10),(2,10),(2,11),(3,11),(9,11),(0,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3246 : List Nat := [513, 514, 1025, 1028, 2052, 2056, 2560, 4097, 4104, 4112, 4608, 2067, 1592]
theorem case3246 : Sol key3246 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2067, [2067]),(1592, [1592])],[(0,9),(1,9),(0,10),(2,10),(2,11),(3,11),(9,11),(0,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3247 : List Nat := [513, 514, 1025, 1028, 2052, 2056, 2560, 4097, 4104, 4112, 4608, 2067, 7264]
theorem case3247 : Sol key3247 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2067, [2067]),(7264, [7264])],[(1,9),(0,9),(0,10),(2,10),(2,11),(3,11),(9,11),(0,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3248 : List Nat := [513, 514, 1025, 1028, 2052, 2056, 2560, 4097, 4104, 4112, 4608, 2067, 109]
theorem case3248 : Sol key3248 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2067, [2067]),(109, [109])],[(0,9),(1,9),(0,10),(2,10),(2,11),(3,11),(9,11),(0,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3249 : List Nat := [513, 514, 1025, 1028, 2052, 2056, 2560, 4097, 4104, 4112, 4608, 2067, 4198]
theorem case3249 : Sol key3249 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2067, [2067]),(4198, [4198])],[(1,9),(0,9),(0,10),(2,10),(2,11),(3,11),(9,11),(0,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3250 : List Nat := [513, 514, 1025, 1028, 2052, 2056, 2560, 4097, 4104, 4112, 4608, 2067, 1130]
theorem case3250 : Sol key3250 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2067, [2067]),(1130, [1130])],[(1,9),(0,9),(0,10),(2,10),(2,11),(3,11),(9,11),(0,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3251 : List Nat := [513, 514, 1025, 1028, 2052, 2056, 2560, 4097, 4104, 4112, 4608, 2067, 628]
theorem case3251 : Sol key3251 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2067, [2067]),(628, [628])],[(0,9),(1,9),(0,10),(2,10),(2,11),(3,11),(9,11),(0,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3252 : List Nat := [513, 514, 1025, 1028, 2052, 2056, 2560, 4097, 4104, 4112, 4608, 2067, 1648]
theorem case3252 : Sol key3252 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2067, [2067]),(1648, [1648])],[(0,9),(1,9),(0,10),(2,10),(2,11),(3,11),(9,11),(0,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3253 : List Nat := [513, 514, 1025, 1028, 2052, 2056, 2560, 4097, 4104, 4112, 4608, 2067, 632]
theorem case3253 : Sol key3253 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2067, [2067]),(632, [632])],[(0,9),(1,9),(0,10),(2,10),(2,11),(3,11),(9,11),(0,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3254 : List Nat := [513, 514, 1025, 1028, 2052, 2056, 2560, 4097, 4104, 4112, 4608, 2067, 6368]
theorem case3254 : Sol key3254 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2067, [2067]),(6368, [6368])],[(1,9),(0,9),(0,10),(2,10),(2,11),(3,11),(9,11),(0,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3255 : List Nat := [513, 514, 1025, 1028, 2052, 2056, 2560, 4097, 4104, 4112, 4608, 2067, 229]
theorem case3255 : Sol key3255 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2067, [2067]),(229, [229])],[(0,9),(1,9),(0,10),(2,10),(2,11),(3,11),(9,11),(0,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3256 : List Nat := [513, 514, 1025, 1028, 2052, 2056, 2560, 4097, 4104, 4112, 4608, 2067, 233]
theorem case3256 : Sol key3256 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2067, [2067]),(233, [233])],[(0,9),(1,9),(0,10),(2,10),(2,11),(3,11),(9,11),(0,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3257 : List Nat := [513, 514, 1025, 1028, 2052, 2056, 2560, 4097, 4104, 4112, 4608, 2067, 752]
theorem case3257 : Sol key3257 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2067, [2067]),(752, [752])],[(0,9),(1,9),(0,10),(2,10),(2,11),(3,11),(9,11),(0,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3258 : List Nat := [257, 514, 1025, 1028, 2049, 2050, 3072, 4097, 4104, 4608, 5120, 2316, 6256]
theorem case3258 : Sol key3258 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2316, [2316]),(6256, [6256])],[(0,8),(1,9),(2,10),(0,10),(0,11),(1,11),(10,11),(0,12),(3,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3259 : List Nat := [257, 514, 1025, 1028, 2049, 2050, 3072, 4097, 4104, 4608, 5120, 2316, 2672]
theorem case3259 : Sol key3259 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2316, [2316]),(2672, [2672])],[(0,8),(1,9),(2,10),(0,10),(0,11),(1,11),(10,11),(0,12),(3,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3260 : List Nat := [513, 514, 1028, 1032, 2052, 2056, 2560, 4100, 4104, 4608, 6144, 15, 3121]
theorem case3260 : Sol key3260 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(15, [15]),(3121, [3121])],[(0,9),(1,9),(2,10),(3,10),(2,11),(3,11),(9,11),(2,12),(3,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3261 : List Nat := [513, 514, 1028, 1032, 2052, 2056, 2560, 4100, 4104, 4608, 6144, 15, 2161]
theorem case3261 : Sol key3261 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(15, [15]),(2161, [2161])],[(0,9),(1,9),(2,10),(3,10),(2,11),(3,11),(9,11),(2,12),(3,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3262 : List Nat := [257, 514, 1025, 1280, 2050, 2052, 2056, 4098, 4112, 4608, 6144, 30, 2609]
theorem case3262 : Sol key3262 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(30, [30]),(2609, [2609])],[(0,8),(1,9),(0,10),(8,10),(1,11),(2,11),(3,11),(1,12),(4,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3263 : List Nat := [257, 514, 1025, 1280, 2050, 2052, 2056, 4098, 4112, 4608, 6144, 30, 2161]
theorem case3263 : Sol key3263 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(30, [30]),(2161, [2161])],[(0,8),(1,9),(0,10),(8,10),(1,11),(2,11),(3,11),(1,12),(4,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3264 : List Nat := [257, 514, 1025, 1280, 2050, 2052, 2056, 4098, 4112, 4608, 6144, 30, 2672]
theorem case3264 : Sol key3264 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(30, [30]),(2672, [2672])],[(0,8),(1,9),(0,10),(8,10),(1,11),(2,11),(3,11),(1,12),(4,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3265 : List Nat := [257, 514, 1025, 1280, 2050, 2052, 2056, 4098, 4112, 4608, 6144, 30, 4197]
theorem case3265 : Sol key3265 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(30, [30]),(4197, [4197])],[(0,8),(1,9),(0,10),(8,10),(1,11),(2,11),(3,11),(1,12),(4,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3266 : List Nat := [257, 514, 1025, 1280, 2050, 2052, 2056, 4098, 4112, 4608, 6144, 30, 613]
theorem case3266 : Sol key3266 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(30, [30]),(613, [613])],[(0,8),(1,9),(0,10),(8,10),(1,11),(2,11),(3,11),(1,12),(4,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3267 : List Nat := [257, 514, 1025, 1280, 2050, 2052, 2056, 4098, 4112, 4608, 6144, 30, 227]
theorem case3267 : Sol key3267 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(30, [30]),(227, [227])],[(0,8),(1,9),(0,10),(8,10),(1,11),(2,11),(3,11),(1,12),(4,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3268 : List Nat := [257, 514, 1025, 1280, 2050, 2052, 2056, 4098, 4112, 4608, 6144, 30, 2288]
theorem case3268 : Sol key3268 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(30, [30]),(2288, [2288])],[(0,8),(1,9),(0,10),(8,10),(1,11),(2,11),(3,11),(1,12),(4,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3269 : List Nat := [257, 514, 1025, 1280, 2050, 2052, 2056, 4098, 4112, 4608, 6144, 30, 4324]
theorem case3269 : Sol key3269 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(30, [30]),(4324, [4324])],[(0,8),(1,9),(0,10),(8,10),(1,11),(2,11),(3,11),(1,12),(4,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3270 : List Nat := [257, 514, 1025, 1280, 2050, 2052, 2056, 4098, 4112, 4608, 6144, 30, 740]
theorem case3270 : Sol key3270 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(30, [30]),(740, [740])],[(0,8),(1,9),(0,10),(8,10),(1,11),(2,11),(3,11),(1,12),(4,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3271 : List Nat := [257, 513, 768, 1026, 1028, 2050, 2052, 4097, 4098, 4100, 4104, 15, 3121]
theorem case3271 : Sol key3271 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(15, [15]),(3121, [3121])],[(0,8),(0,9),(8,9),(1,10),(2,10),(1,11),(2,11),(0,12),(1,12),(2,12),(3,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3272 : List Nat := [257, 513, 768, 1026, 1028, 2050, 2052, 4097, 4098, 4100, 4104, 15, 1137]
theorem case3272 : Sol key3272 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(15, [15]),(1137, [1137])],[(0,8),(0,9),(8,9),(1,10),(2,10),(1,11),(2,11),(0,12),(1,12),(2,12),(3,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3273 : List Nat := [257, 513, 768, 1026, 1028, 2050, 2052, 4098, 4100, 4104, 4112, 30, 3113]
theorem case3273 : Sol key3273 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(30, [30]),(3113, [3113])],[(0,8),(0,9),(8,9),(1,10),(2,10),(1,11),(2,11),(1,12),(2,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3274 : List Nat := [257, 513, 768, 1026, 1028, 2050, 2052, 4098, 4100, 4104, 4112, 30, 7264]
theorem case3274 : Sol key3274 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(30, [30]),(7264, [7264])],[(0,8),(0,9),(8,9),(1,10),(2,10),(1,11),(2,11),(1,12),(2,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3275 : List Nat := [257, 513, 768, 1026, 1028, 2050, 2052, 4098, 4100, 4104, 4112, 30, 3176]
theorem case3275 : Sol key3275 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(30, [30]),(3176, [3176])],[(0,8),(0,9),(8,9),(1,10),(2,10),(1,11),(2,11),(1,12),(2,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3276 : List Nat := [257, 513, 768, 1026, 1028, 2050, 2052, 4098, 4104, 4112, 4128, 58, 7360]
theorem case3276 : Sol key3276 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(7360, [7360])],[(0,8),(0,9),(8,9),(1,10),(2,10),(1,11),(2,11),(1,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3277 : List Nat := [257, 513, 768, 1026, 1028, 2050, 2052, 4098, 4104, 4112, 4128, 58, 3272]
theorem case3277 : Sol key3277 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(3272, [3272])],[(0,8),(0,9),(8,9),(1,10),(2,10),(1,11),(2,11),(1,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3278 : List Nat := [257, 513, 768, 1026, 1028, 2056, 2064, 4098, 4100, 4128, 4160, 120, 167]
theorem case3278 : Sol key3278 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(167, [167])],[(0,8),(0,9),(8,9),(1,10),(2,10),(3,11),(4,11),(1,12),(2,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3279 : List Nat := [257, 514, 1025, 1280, 2052, 2056, 2064, 4098, 4100, 4128, 6144, 568, 2147]
theorem case3279 : Sol key3279 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(568, [568]),(2147, [2147])],[(0,8),(1,9),(0,10),(8,10),(2,11),(3,11),(4,11),(1,12),(2,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3280 : List Nat := [257, 514, 1025, 1280, 2052, 2056, 2064, 4098, 4100, 4128, 6144, 568, 103]
theorem case3280 : Sol key3280 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(568, [568]),(103, [103])],[(0,8),(1,9),(0,10),(8,10),(2,11),(3,11),(4,11),(1,12),(2,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3281 : List Nat := [257, 514, 1025, 1280, 2052, 2056, 2064, 4098, 4100, 4128, 6144, 568, 79]
theorem case3281 : Sol key3281 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(568, [568]),(79, [79])],[(0,8),(1,9),(0,10),(8,10),(2,11),(3,11),(4,11),(1,12),(2,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3282 : List Nat := [257, 514, 1025, 1280, 2052, 2056, 2064, 4098, 4100, 4128, 6144, 568, 2274]
theorem case3282 : Sol key3282 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(568, [568]),(2274, [2274])],[(0,8),(1,9),(0,10),(8,10),(2,11),(3,11),(4,11),(1,12),(2,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3283 : List Nat := [257, 514, 1025, 1280, 2052, 2056, 2064, 4098, 4100, 4128, 6144, 568, 2273]
theorem case3283 : Sol key3283 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(568, [568]),(2273, [2273])],[(0,8),(1,9),(0,10),(8,10),(2,11),(3,11),(4,11),(1,12),(2,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3284 : List Nat := [257, 514, 1025, 1280, 2052, 2056, 2064, 4098, 4100, 4128, 6144, 568, 230]
theorem case3284 : Sol key3284 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(568, [568]),(230, [230])],[(0,8),(1,9),(0,10),(8,10),(2,11),(3,11),(4,11),(1,12),(2,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3285 : List Nat := [257, 514, 1025, 1280, 2052, 2056, 2064, 4098, 4100, 4128, 6144, 568, 229]
theorem case3285 : Sol key3285 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(568, [568]),(229, [229])],[(0,8),(1,9),(0,10),(8,10),(2,11),(3,11),(4,11),(1,12),(2,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3286 : List Nat := [257, 514, 1025, 1280, 2052, 2056, 2064, 4098, 4100, 4128, 6144, 568, 2753]
theorem case3286 : Sol key3286 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(568, [568]),(2753, [2753])],[(0,8),(1,9),(0,10),(8,10),(2,11),(3,11),(4,11),(1,12),(2,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3287 : List Nat := [257, 514, 1025, 1280, 2052, 2056, 2064, 4098, 4100, 4128, 6144, 568, 4801]
theorem case3287 : Sol key3287 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(568, [568]),(4801, [4801])],[(0,8),(1,9),(0,10),(8,10),(3,11),(2,11),(4,11),(1,12),(2,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3288 : List Nat := [257, 514, 1025, 1280, 2052, 2056, 2064, 4098, 4100, 4128, 6144, 568, 709]
theorem case3288 : Sol key3288 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(568, [568]),(709, [709])],[(0,8),(1,9),(0,10),(8,10),(2,11),(3,11),(4,11),(1,12),(2,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3289 : List Nat := [257, 514, 1025, 1280, 2052, 2056, 2064, 4098, 4100, 4128, 6144, 568, 4297]
theorem case3289 : Sol key3289 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(568, [568]),(4297, [4297])],[(0,8),(1,9),(0,10),(8,10),(3,11),(2,11),(4,11),(1,12),(2,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3290 : List Nat := [257, 514, 1025, 1280, 2052, 2056, 2064, 4098, 4100, 4128, 6144, 568, 203]
theorem case3290 : Sol key3290 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(568, [568]),(203, [203])],[(0,8),(1,9),(0,10),(8,10),(3,11),(2,11),(4,11),(1,12),(2,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3291 : List Nat := [257, 514, 1025, 1280, 2052, 2056, 2064, 4098, 4100, 4128, 6144, 568, 206]
theorem case3291 : Sol key3291 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(568, [568]),(206, [206])],[(0,8),(1,9),(0,10),(8,10),(2,11),(3,11),(4,11),(1,12),(2,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3292 : List Nat := [257, 514, 1025, 1280, 2052, 2056, 2064, 4098, 4100, 4128, 6144, 568, 205]
theorem case3292 : Sol key3292 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(568, [568]),(205, [205])],[(0,8),(1,9),(0,10),(8,10),(2,11),(3,11),(4,11),(1,12),(2,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3293 : List Nat := [257, 513, 768, 1026, 1028, 2056, 2064, 4098, 4104, 4128, 4160, 116, 143]
theorem case3293 : Sol key3293 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(143, [143])],[(0,8),(0,9),(8,9),(1,10),(2,10),(3,11),(4,11),(1,12),(3,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3294 : List Nat := [257, 513, 768, 1026, 1028, 2056, 2064, 4098, 4104, 4128, 4160, 116, 171]
theorem case3294 : Sol key3294 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(171, [171])],[(0,8),(0,9),(8,9),(1,10),(2,10),(3,11),(4,11),(1,12),(3,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3295 : List Nat := [257, 513, 768, 1026, 1028, 2056, 2064, 4098, 4100, 4128, 5120, 1080, 79]
theorem case3295 : Sol key3295 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(79, [79])],[(0,8),(0,9),(8,9),(1,10),(2,10),(3,11),(4,11),(1,12),(2,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))
def keysR03200N96 := [key3200,key3201,key3202,key3203,key3204,key3205,key3206,key3207,key3208,key3209,key3210,key3211,key3212,key3213,key3214,key3215,key3216,key3217,key3218,key3219,key3220,key3221,key3222,key3223,key3224,key3225,key3226,key3227,key3228,key3229,key3230,key3231,key3232,key3233,key3234,key3235,key3236,key3237,key3238,key3239,key3240,key3241,key3242,key3243,key3244,key3245,key3246,key3247,key3248,key3249,key3250,key3251,key3252,key3253,key3254,key3255,key3256,key3257,key3258,key3259,key3260,key3261,key3262,key3263,key3264,key3265,key3266,key3267,key3268,key3269,key3270,key3271,key3272,key3273,key3274,key3275,key3276,key3277,key3278,key3279,key3280,key3281,key3282,key3283,key3284,key3285,key3286,key3287,key3288,key3289,key3290,key3291,key3292,key3293,key3294,key3295]
theorem checkedR03200N96 : ∀ k ∈ keysR03200N96, Sol k :=
  cons_solved case3200 <| cons_solved case3201 <| cons_solved case3202 <| cons_solved case3203 <| cons_solved case3204 <| cons_solved case3205 <| cons_solved case3206 <| cons_solved case3207 <| cons_solved case3208 <| cons_solved case3209 <| cons_solved case3210 <| cons_solved case3211 <| cons_solved case3212 <| cons_solved case3213 <| cons_solved case3214 <| cons_solved case3215 <| cons_solved case3216 <| cons_solved case3217 <| cons_solved case3218 <| cons_solved case3219 <| cons_solved case3220 <| cons_solved case3221 <| cons_solved case3222 <| cons_solved case3223 <| cons_solved case3224 <| cons_solved case3225 <| cons_solved case3226 <| cons_solved case3227 <| cons_solved case3228 <| cons_solved case3229 <| cons_solved case3230 <| cons_solved case3231 <| cons_solved case3232 <| cons_solved case3233 <| cons_solved case3234 <| cons_solved case3235 <| cons_solved case3236 <| cons_solved case3237 <| cons_solved case3238 <| cons_solved case3239 <| cons_solved case3240 <| cons_solved case3241 <| cons_solved case3242 <| cons_solved case3243 <| cons_solved case3244 <| cons_solved case3245 <| cons_solved case3246 <| cons_solved case3247 <| cons_solved case3248 <| cons_solved case3249 <| cons_solved case3250 <| cons_solved case3251 <| cons_solved case3252 <| cons_solved case3253 <| cons_solved case3254 <| cons_solved case3255 <| cons_solved case3256 <| cons_solved case3257 <| cons_solved case3258 <| cons_solved case3259 <| cons_solved case3260 <| cons_solved case3261 <| cons_solved case3262 <| cons_solved case3263 <| cons_solved case3264 <| cons_solved case3265 <| cons_solved case3266 <| cons_solved case3267 <| cons_solved case3268 <| cons_solved case3269 <| cons_solved case3270 <| cons_solved case3271 <| cons_solved case3272 <| cons_solved case3273 <| cons_solved case3274 <| cons_solved case3275 <| cons_solved case3276 <| cons_solved case3277 <| cons_solved case3278 <| cons_solved case3279 <| cons_solved case3280 <| cons_solved case3281 <| cons_solved case3282 <| cons_solved case3283 <| cons_solved case3284 <| cons_solved case3285 <| cons_solved case3286 <| cons_solved case3287 <| cons_solved case3288 <| cons_solved case3289 <| cons_solved case3290 <| cons_solved case3291 <| cons_solved case3292 <| cons_solved case3293 <| cons_solved case3294 <| cons_solved case3295 <| by simp
end EFLM30Mixed
