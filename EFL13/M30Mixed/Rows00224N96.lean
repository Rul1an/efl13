module
public import EFL13.Quick.PlanQuick
public import EFL13.M30Mixed.Plan
@[expose] public section
namespace EFLM30Mixed
open Finset EFL13Geometry EFLThreeFivesM25 EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def key224 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4104, 4160, 1136, 151]
theorem case224 : Sol key224 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(151, [151])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key225 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4104, 4160, 1136, 406]
theorem case225 : Sol key225 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(406, [406])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key226 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4104, 4160, 1136, 409]
theorem case226 : Sol key226 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(409, [409])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key227 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 2112, 4097, 4098, 4100, 4104, 1136, 31]
theorem case227 : Sol key227 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(31, [31])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(6,11),(0,12),(1,12),(2,12),(3,12)]⟩ (Plan.of_quick (by decide +kernel))

def key228 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 2112, 4097, 4098, 4100, 4104, 1136, 2183]
theorem case228 : Sol key228 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(2183, [2183])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(6,11),(0,12),(1,12),(2,12),(3,12)]⟩ (Plan.of_quick (by decide +kernel))

def key229 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 2112, 4097, 4098, 4100, 4104, 1136, 151]
theorem case229 : Sol key229 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(151, [151])],[(0,10),(1,10),(2,10),(4,11),(3,11),(5,11),(6,11),(0,12),(1,12),(2,12),(3,12)]⟩ (Plan.of_quick (by decide +kernel))

def key230 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 2112, 4097, 4098, 4100, 4104, 1136, 2435]
theorem case230 : Sol key230 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(2435, [2435])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(6,11),(0,12),(1,12),(2,12),(3,12)]⟩ (Plan.of_quick (by decide +kernel))

def key231 : List Nat := [1025, 1026, 1028, 2049, 2050, 2052, 2056, 4097, 4098, 4100, 5120, 15, 3184]
theorem case231 : Sol key231 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(15, [15]),(3184, [3184])],[(0,10),(1,10),(2,10),(0,11),(1,11),(2,11),(3,11),(0,12),(1,12),(2,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key232 : List Nat := [1025, 1026, 1028, 2049, 2050, 2052, 2056, 4097, 4098, 4100, 5120, 15, 1144]
theorem case232 : Sol key232 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(15, [15]),(1144, [1144])],[(0,10),(1,10),(2,10),(0,11),(1,11),(2,11),(3,11),(0,12),(1,12),(2,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key233 : List Nat := [1025, 2050, 2052, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 4160, 1136, 47]
theorem case233 : Sol key233 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(47, [47])],[(0,10),(1,11),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(3,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key234 : List Nat := [1025, 2050, 2052, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 4160, 1136, 1166]
theorem case234 : Sol key234 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(1166, [1166])],[(0,10),(1,11),(2,11),(3,11),(4,11),(1,12),(0,12),(2,12),(3,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key235 : List Nat := [1025, 2050, 2052, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 4160, 1136, 174]
theorem case235 : Sol key235 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(174, [174])],[(0,10),(1,11),(2,11),(3,11),(4,11),(1,12),(0,12),(2,12),(3,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key236 : List Nat := [1025, 2050, 2052, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 4160, 1136, 7552]
theorem case236 : Sol key236 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(7552, [7552])],[(0,10),(1,11),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(3,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key237 : List Nat := [1025, 2050, 2052, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 4160, 1136, 1414]
theorem case237 : Sol key237 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(1414, [1414])],[(0,10),(1,11),(2,11),(3,11),(4,11),(1,12),(0,12),(2,12),(3,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key238 : List Nat := [1025, 2050, 2052, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 4160, 1136, 422]
theorem case238 : Sol key238 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(422, [422])],[(0,10),(1,11),(2,11),(3,11),(4,11),(1,12),(0,12),(2,12),(3,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key239 : List Nat := [1025, 2050, 2052, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 4160, 1136, 930]
theorem case239 : Sol key239 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1136, [1136]),(930, [930])],[(0,10),(1,11),(2,11),(3,11),(4,11),(1,12),(0,12),(2,12),(3,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key240 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4128, 4160, 6144, 114, 1180]
theorem case240 : Sol key240 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(114, [114]),(1180, [1180])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(0,12),(3,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key241 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4128, 4160, 6144, 114, 157]
theorem case241 : Sol key241 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(114, [114]),(157, [157])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(2,12),(3,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key242 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4128, 4160, 6144, 114, 143]
theorem case242 : Sol key242 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(114, [114]),(143, [143])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(2,12),(3,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key243 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4128, 4160, 6144, 114, 1196]
theorem case243 : Sol key243 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(114, [114]),(1196, [1196])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(0,12),(3,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key244 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4128, 4160, 6144, 114, 173]
theorem case244 : Sol key244 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(114, [114]),(173, [173])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(2,12),(3,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key245 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4128, 4160, 6144, 114, 5520]
theorem case245 : Sol key245 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(114, [114]),(5520, [5520])],[(0,10),(1,10),(4,11),(2,11),(3,11),(0,12),(2,12),(3,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key246 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4128, 4160, 6144, 114, 412]
theorem case246 : Sol key246 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(114, [114]),(412, [412])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(0,12),(3,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key247 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4128, 4160, 6144, 114, 405]
theorem case247 : Sol key247 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(114, [114]),(405, [405])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(2,12),(3,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key248 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4128, 4160, 6144, 114, 398]
theorem case248 : Sol key248 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(114, [114]),(398, [398])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(0,12),(3,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key249 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4128, 4160, 6144, 114, 2435]
theorem case249 : Sol key249 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(114, [114]),(2435, [2435])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(2,12),(3,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key250 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4128, 4160, 6144, 114, 391]
theorem case250 : Sol key250 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(114, [114]),(391, [391])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(2,12),(3,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key251 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4128, 4160, 6144, 114, 3488]
theorem case251 : Sol key251 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(114, [114]),(3488, [3488])],[(0,10),(1,10),(2,11),(3,11),(4,11),(5,12),(0,12),(2,12),(3,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key252 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4128, 4160, 6144, 114, 1444]
theorem case252 : Sol key252 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(114, [114]),(1444, [1444])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(0,12),(3,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key253 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4128, 4160, 6144, 114, 428]
theorem case253 : Sol key253 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(114, [114]),(428, [428])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(0,12),(3,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key254 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4128, 4160, 6144, 114, 2465]
theorem case254 : Sol key254 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(114, [114]),(2465, [2465])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(2,12),(3,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key255 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4128, 4160, 6144, 114, 421]
theorem case255 : Sol key255 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(114, [114]),(421, [421])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(2,12),(3,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key256 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4128, 4160, 6144, 114, 5008]
theorem case256 : Sol key256 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(114, [114]),(5008, [5008])],[(0,10),(1,10),(4,11),(2,11),(3,11),(0,12),(2,12),(3,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key257 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4128, 4160, 6144, 114, 4994]
theorem case257 : Sol key257 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(114, [114]),(4994, [4994])],[(0,10),(1,10),(4,11),(2,11),(3,11),(0,12),(2,12),(3,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key258 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4128, 4160, 6144, 114, 2976]
theorem case258 : Sol key258 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(114, [114]),(2976, [2976])],[(0,10),(1,10),(2,11),(3,11),(4,11),(5,12),(0,12),(2,12),(3,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key259 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4128, 4160, 6144, 114, 932]
theorem case259 : Sol key259 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(114, [114]),(932, [932])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(0,12),(3,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key260 : List Nat := [1025, 1026, 2052, 2056, 2064, 4100, 4104, 4112, 4128, 4160, 6144, 99, 1084]
theorem case260 : Sol key260 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(99, [99]),(1084, [1084])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(3,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key261 : List Nat := [1025, 1026, 2052, 2056, 2064, 4100, 4104, 4112, 4128, 4160, 6144, 99, 157]
theorem case261 : Sol key261 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(99, [99]),(157, [157])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(3,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key262 : List Nat := [1025, 1026, 2052, 2056, 2064, 4100, 4104, 4112, 4128, 4160, 6144, 99, 1196]
theorem case262 : Sol key262 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(99, [99]),(1196, [1196])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(3,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key263 : List Nat := [1025, 1026, 2052, 2056, 2064, 4100, 4104, 4112, 4128, 4160, 6144, 99, 188]
theorem case263 : Sol key263 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(99, [99]),(188, [188])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(3,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key264 : List Nat := [1025, 1026, 2052, 2056, 2064, 4100, 4104, 4112, 4128, 4160, 6144, 99, 397]
theorem case264 : Sol key264 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(99, [99]),(397, [397])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(3,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key265 : List Nat := [1025, 1026, 2052, 2056, 2064, 4100, 4104, 4112, 4128, 4160, 6144, 99, 1444]
theorem case265 : Sol key265 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(99, [99]),(1444, [1444])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(3,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key266 : List Nat := [1025, 1026, 2052, 2056, 2064, 4100, 4104, 4112, 4128, 4160, 6144, 99, 428]
theorem case266 : Sol key266 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(99, [99]),(428, [428])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(3,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key267 : List Nat := [1025, 1026, 2052, 2056, 2064, 4100, 4104, 4112, 4128, 4160, 6144, 99, 4993]
theorem case267 : Sol key267 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(99, [99]),(4993, [4993])],[(0,10),(1,10),(5,12),(2,12),(2,11),(3,11),(4,11),(3,12),(4,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key268 : List Nat := [1025, 1026, 2052, 2056, 2064, 4100, 4104, 4112, 4128, 4160, 6144, 99, 932]
theorem case268 : Sol key268 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(99, [99]),(932, [932])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(3,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key269 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4112, 4128, 4160, 2146, 31]
theorem case269 : Sol key269 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2146, [2146]),(31, [31])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key270 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4112, 4128, 4160, 2146, 1084]
theorem case270 : Sol key270 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2146, [2146]),(1084, [1084])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(0,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key271 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4112, 4128, 4160, 2146, 61]
theorem case271 : Sol key271 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2146, [2146]),(61, [61])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key272 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4112, 4128, 4160, 2146, 158]
theorem case272 : Sol key272 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2146, [2146]),(158, [158])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(0,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key273 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4112, 4128, 4160, 2146, 143]
theorem case273 : Sol key273 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2146, [2146]),(143, [143])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key274 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4112, 4128, 4160, 2146, 1196]
theorem case274 : Sol key274 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2146, [2146]),(1196, [1196])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(0,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key275 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4112, 4128, 4160, 2146, 188]
theorem case275 : Sol key275 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2146, [2146]),(188, [188])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(0,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key276 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4112, 4128, 4160, 2146, 173]
theorem case276 : Sol key276 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2146, [2146]),(173, [173])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key277 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4112, 4128, 4160, 2146, 7552]
theorem case277 : Sol key277 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2146, [2146]),(7552, [7552])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key278 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4112, 4128, 4160, 2146, 398]
theorem case278 : Sol key278 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2146, [2146]),(398, [398])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(0,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key279 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4112, 4128, 4160, 2146, 391]
theorem case279 : Sol key279 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2146, [2146]),(391, [391])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key280 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4112, 4128, 4160, 2146, 1444]
theorem case280 : Sol key280 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2146, [2146]),(1444, [1444])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(0,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key281 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4112, 4128, 4160, 2146, 428]
theorem case281 : Sol key281 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2146, [2146]),(428, [428])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(0,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key282 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4112, 4128, 4160, 2146, 421]
theorem case282 : Sol key282 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2146, [2146]),(421, [421])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key283 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4112, 4128, 4160, 2146, 7040]
theorem case283 : Sol key283 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2146, [2146]),(7040, [7040])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key284 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4100, 4104, 4112, 4128, 4160, 2146, 932]
theorem case284 : Sol key284 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2146, [2146]),(932, [932])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(0,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key285 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 5120, 6144, 4148, 2119]
theorem case285 : Sol key285 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4148, [4148]),(2119, [2119])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key286 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 5120, 6144, 4148, 2245]
theorem case286 : Sol key286 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4148, [4148]),(2245, [2245])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key287 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 5120, 6144, 4148, 79]
theorem case287 : Sol key287 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4148, [4148]),(79, [79])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key288 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 5120, 6144, 4148, 205]
theorem case288 : Sol key288 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4148, [4148]),(205, [205])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key289 : List Nat := [1025, 1026, 1028, 2049, 2050, 2052, 2056, 4097, 4112, 4128, 5120, 57, 199]
theorem case289 : Sol key289 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(199, [199])],[(0,10),(1,10),(2,10),(0,11),(1,11),(2,11),(3,11),(0,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key290 : List Nat := [1025, 1026, 1028, 2049, 2050, 2052, 2056, 4097, 4112, 4128, 5120, 57, 3280]
theorem case290 : Sol key290 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(3280, [3280])],[(0,10),(1,10),(2,10),(0,11),(1,11),(2,11),(3,11),(0,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key291 : List Nat := [1025, 1026, 1028, 2049, 2050, 2052, 2056, 4097, 4112, 4128, 5120, 57, 451]
theorem case291 : Sol key291 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(451, [451])],[(0,10),(1,10),(2,10),(0,11),(1,11),(2,11),(3,11),(0,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key292 : List Nat := [1025, 1026, 1028, 2049, 2050, 2052, 2056, 4097, 4112, 4128, 5120, 57, 1480]
theorem case292 : Sol key292 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(1480, [1480])],[(0,10),(1,10),(2,10),(0,11),(1,11),(2,11),(3,11),(0,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key293 : List Nat := [1025, 1026, 1028, 2049, 2050, 2052, 2056, 4097, 4112, 4128, 5120, 57, 961]
theorem case293 : Sol key293 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(961, [961])],[(0,10),(1,10),(2,10),(0,11),(1,11),(2,11),(3,11),(0,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key294 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4104, 4128, 5120, 53, 6340]
theorem case294 : Sol key294 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53, [53]),(6340, [6340])],[(2,10),(0,10),(1,10),(0,11),(1,11),(3,11),(4,11),(0,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key295 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4104, 4128, 5120, 53, 4294]
theorem case295 : Sol key295 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53, [53]),(4294, [4294])],[(1,10),(0,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key296 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4104, 4128, 5120, 53, 4306]
theorem case296 : Sol key296 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53, [53]),(4306, [4306])],[(1,10),(0,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key297 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4104, 4128, 5120, 53, 451]
theorem case297 : Sol key297 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53, [53]),(451, [451])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key298 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4104, 4128, 5120, 53, 1488]
theorem case298 : Sol key298 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53, [53]),(1488, [1488])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key299 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4104, 4128, 5120, 53, 203]
theorem case299 : Sol key299 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53, [53]),(203, [203])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key300 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4104, 4128, 5120, 53, 961]
theorem case300 : Sol key300 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53, [53]),(961, [961])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key301 : List Nat := [1025, 1026, 1028, 2049, 2050, 2052, 2056, 4097, 4112, 4128, 5120, 57, 4174]
theorem case301 : Sol key301 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(4174, [4174])],[(1,10),(0,10),(2,10),(0,11),(1,11),(2,11),(3,11),(0,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key302 : List Nat := [1025, 1026, 1028, 2049, 2050, 2052, 2056, 4097, 4112, 4128, 5120, 57, 4298]
theorem case302 : Sol key302 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(4298, [4298])],[(1,10),(0,10),(2,10),(0,11),(1,11),(2,11),(3,11),(0,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key303 : List Nat := [1025, 1026, 1028, 2049, 2050, 2052, 2056, 4097, 4112, 4128, 5120, 57, 6592]
theorem case303 : Sol key303 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(6592, [6592])],[(0,11),(0,10),(1,10),(2,10),(1,11),(2,11),(3,11),(0,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key304 : List Nat := [1025, 1026, 1028, 2049, 2050, 2052, 2056, 4097, 4112, 4128, 5120, 57, 4552]
theorem case304 : Sol key304 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(4552, [4552])],[(3,11),(0,11),(0,10),(1,10),(2,10),(1,11),(2,11),(0,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key305 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 5120, 6144, 4148, 91]
theorem case305 : Sol key305 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4148, [4148]),(91, [91])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key306 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 5120, 6144, 4148, 211]
theorem case306 : Sol key306 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4148, [4148]),(211, [211])],[(0,10),(1,10),(2,10),(4,11),(3,11),(5,11),(0,12),(1,12),(3,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key307 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4100, 4128, 4160, 5120, 120, 4235]
theorem case307 : Sol key307 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(4235, [4235])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(2,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key308 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4100, 4128, 4160, 5120, 120, 4489]
theorem case308 : Sol key308 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(4489, [4489])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(2,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key309 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4104, 4128, 4160, 5120, 116, 4231]
theorem case309 : Sol key309 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(4231, [4231])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(3,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key310 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4104, 4128, 4160, 5120, 116, 143]
theorem case310 : Sol key310 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(143, [143])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(3,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key311 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4104, 4128, 4160, 5120, 116, 171]
theorem case311 : Sol key311 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(171, [171])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(3,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key312 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4104, 4128, 4160, 5120, 116, 4243]
theorem case312 : Sol key312 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(4243, [4243])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(3,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key313 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4104, 4128, 4160, 5120, 116, 155]
theorem case313 : Sol key313 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(155, [155])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(3,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key314 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4104, 4128, 4160, 5120, 116, 6532]
theorem case314 : Sol key314 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(6532, [6532])],[(2,10),(0,10),(1,10),(0,11),(1,11),(3,11),(4,11),(3,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key315 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4104, 4128, 4160, 5120, 116, 4485]
theorem case315 : Sol key315 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(4485, [4485])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(3,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key316 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4104, 4128, 4160, 5120, 116, 397]
theorem case316 : Sol key316 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(397, [397])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(3,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key317 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4104, 4128, 4160, 5120, 116, 3488]
theorem case317 : Sol key317 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(3488, [3488])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(3,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key318 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4104, 4128, 4160, 5120, 116, 419]
theorem case318 : Sol key318 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(419, [419])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(3,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key319 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4104, 4128, 4160, 5120, 116, 1448]
theorem case319 : Sol key319 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(1448, [1448])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(3,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))
def keysR00224N96 := [key224,key225,key226,key227,key228,key229,key230,key231,key232,key233,key234,key235,key236,key237,key238,key239,key240,key241,key242,key243,key244,key245,key246,key247,key248,key249,key250,key251,key252,key253,key254,key255,key256,key257,key258,key259,key260,key261,key262,key263,key264,key265,key266,key267,key268,key269,key270,key271,key272,key273,key274,key275,key276,key277,key278,key279,key280,key281,key282,key283,key284,key285,key286,key287,key288,key289,key290,key291,key292,key293,key294,key295,key296,key297,key298,key299,key300,key301,key302,key303,key304,key305,key306,key307,key308,key309,key310,key311,key312,key313,key314,key315,key316,key317,key318,key319]
theorem checkedR00224N96 : ∀ k ∈ keysR00224N96, Sol k :=
  cons_solved case224 <| cons_solved case225 <| cons_solved case226 <| cons_solved case227 <| cons_solved case228 <| cons_solved case229 <| cons_solved case230 <| cons_solved case231 <| cons_solved case232 <| cons_solved case233 <| cons_solved case234 <| cons_solved case235 <| cons_solved case236 <| cons_solved case237 <| cons_solved case238 <| cons_solved case239 <| cons_solved case240 <| cons_solved case241 <| cons_solved case242 <| cons_solved case243 <| cons_solved case244 <| cons_solved case245 <| cons_solved case246 <| cons_solved case247 <| cons_solved case248 <| cons_solved case249 <| cons_solved case250 <| cons_solved case251 <| cons_solved case252 <| cons_solved case253 <| cons_solved case254 <| cons_solved case255 <| cons_solved case256 <| cons_solved case257 <| cons_solved case258 <| cons_solved case259 <| cons_solved case260 <| cons_solved case261 <| cons_solved case262 <| cons_solved case263 <| cons_solved case264 <| cons_solved case265 <| cons_solved case266 <| cons_solved case267 <| cons_solved case268 <| cons_solved case269 <| cons_solved case270 <| cons_solved case271 <| cons_solved case272 <| cons_solved case273 <| cons_solved case274 <| cons_solved case275 <| cons_solved case276 <| cons_solved case277 <| cons_solved case278 <| cons_solved case279 <| cons_solved case280 <| cons_solved case281 <| cons_solved case282 <| cons_solved case283 <| cons_solved case284 <| cons_solved case285 <| cons_solved case286 <| cons_solved case287 <| cons_solved case288 <| cons_solved case289 <| cons_solved case290 <| cons_solved case291 <| cons_solved case292 <| cons_solved case293 <| cons_solved case294 <| cons_solved case295 <| cons_solved case296 <| cons_solved case297 <| cons_solved case298 <| cons_solved case299 <| cons_solved case300 <| cons_solved case301 <| cons_solved case302 <| cons_solved case303 <| cons_solved case304 <| cons_solved case305 <| cons_solved case306 <| cons_solved case307 <| cons_solved case308 <| cons_solved case309 <| cons_solved case310 <| cons_solved case311 <| cons_solved case312 <| cons_solved case313 <| cons_solved case314 <| cons_solved case315 <| cons_solved case316 <| cons_solved case317 <| cons_solved case318 <| cons_solved case319 <| by simp
end EFLM30Mixed
