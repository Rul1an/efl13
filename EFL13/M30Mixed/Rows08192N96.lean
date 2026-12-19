module
public import EFL13.Quick.PlanQuick
public import EFL13.M30Mixed.Plan
@[expose] public section
namespace EFLM30Mixed
open Finset EFL13Geometry EFLThreeFivesM25 EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def key8192 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4098, 4100, 4112, 4128, 298, 752]
theorem case8192 : Sol key8192 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(298, [298]),(752, [752])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(1,12),(2,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8193 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4097, 4098, 4112, 4352, 15, 3872]
theorem case8193 : Sol key8193 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(15, [15]),(3872, [3872])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(0,12),(1,12),(4,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8194 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4098, 4112, 4128, 4352, 46, 1585]
theorem case8194 : Sol key8194 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(46, [46]),(1585, [1585])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(1,12),(4,12),(5,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8195 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4098, 4112, 4128, 4352, 46, 1633]
theorem case8195 : Sol key8195 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(46, [46]),(1633, [1633])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(1,12),(4,12),(5,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8196 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4098, 4112, 4128, 4352, 46, 625]
theorem case8196 : Sol key8196 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(46, [46]),(625, [625])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(1,12),(4,12),(5,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8197 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4112, 4128, 4160, 4352, 108, 1585]
theorem case8197 : Sol key8197 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(108, [108]),(1585, [1585])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(4,12),(5,12),(6,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8198 : List Nat := [129, 258, 516, 1032, 2049, 2064, 4098, 4100, 4104, 4112, 4352, 5760, 242]
theorem case8198 : Sol key8198 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5760, [5760]),(242, [242])],[(0,7),(1,8),(2,9),(3,10),(0,11),(4,11),(1,12),(2,12),(3,12),(4,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8199 : List Nat := [129, 258, 516, 1032, 2049, 2050, 2064, 4100, 4104, 4112, 4608, 3456, 309]
theorem case8199 : Sol key8199 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3456, [3456]),(309, [309])],[(0,7),(1,8),(2,9),(3,10),(0,11),(1,11),(4,11),(2,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8200 : List Nat := [129, 258, 516, 1032, 2049, 2050, 2064, 4100, 4104, 4112, 4608, 3456, 369]
theorem case8200 : Sol key8200 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3456, [3456]),(369, [369])],[(0,7),(1,8),(2,9),(3,10),(0,11),(1,11),(4,11),(2,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8201 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4097, 4100, 4224, 4608, 281, 1264]
theorem case8201 : Sol key8201 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(281, [281]),(1264, [1264])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(0,12),(2,12),(7,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8202 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4098, 4112, 4352, 46, 1585]
theorem case8202 : Sol key8202 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(46, [46]),(1585, [1585])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(1,12),(4,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8203 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4098, 4112, 4352, 46, 5728]
theorem case8203 : Sol key8203 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(46, [46]),(5728, [5728])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(1,12),(4,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8204 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4098, 4112, 4352, 46, 1648]
theorem case8204 : Sol key8204 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(46, [46]),(1648, [1648])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(1,12),(4,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8205 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4112, 4160, 4352, 108, 5792]
theorem case8205 : Sol key8205 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(108, [108]),(5792, [5792])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(4,12),(6,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8206 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4112, 4160, 4352, 108, 1712]
theorem case8206 : Sol key8206 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(108, [108]),(1712, [1712])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(4,12),(6,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8207 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4112, 4160, 4352, 108, 3776]
theorem case8207 : Sol key8207 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(108, [108]),(3776, [3776])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(4,12),(6,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8208 : List Nat := [129, 258, 516, 1025, 1032, 2064, 2080, 4098, 4100, 4112, 4352, 680, 91]
theorem case8208 : Sol key8208 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(680, [680]),(91, [91])],[(0,7),(1,8),(2,9),(0,10),(3,10),(4,11),(5,11),(1,12),(2,12),(4,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8209 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4100, 4104, 4128, 4608, 816, 1125]
theorem case8209 : Sol key8209 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(816, [816]),(1125, [1125])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(2,12),(3,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8210 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4098, 4100, 4104, 4128, 306, 1125]
theorem case8210 : Sol key8210 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(306, [306]),(1125, [1125])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(1,12),(2,12),(3,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8211 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4100, 4104, 4128, 4160, 368, 1189]
theorem case8211 : Sol key8211 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(368, [368]),(1189, [1189])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(2,12),(3,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8212 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4097, 4100, 4224, 4608, 281, 234]
theorem case8212 : Sol key8212 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(281, [281]),(234, [234])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(0,12),(2,12),(7,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8213 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4100, 4104, 4128, 4608, 432, 206]
theorem case8213 : Sol key8213 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(432, [432]),(206, [206])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(2,12),(3,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8214 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4098, 4100, 4112, 4128, 298, 3172]
theorem case8214 : Sol key8214 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(298, [298]),(3172, [3172])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(1,12),(2,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8215 : List Nat := [257, 513, 514, 1026, 1028, 2056, 2064, 4098, 4104, 4128, 4352, 54, 1129]
theorem case8215 : Sol key8215 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54, [54]),(1129, [1129])],[(0,8),(0,9),(1,9),(1,10),(2,10),(3,11),(4,11),(1,12),(3,12),(5,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8216 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4098, 4112, 4352, 46, 1236]
theorem case8216 : Sol key8216 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(46, [46]),(1236, [1236])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(1,12),(4,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8217 : List Nat := [257, 258, 513, 516, 1032, 1040, 2080, 2112, 4098, 4104, 4112, 4196, 7936]
theorem case8217 : Sol key8217 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4196, [4196]),(7936, [7936])],[(0,8),(1,8),(0,9),(2,9),(3,10),(4,10),(5,11),(6,11),(1,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8218 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4097, 4100, 4224, 4608, 281, 242]
theorem case8218 : Sol key8218 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(281, [281]),(242, [242])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(0,12),(2,12),(7,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8219 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4100, 4104, 4128, 4608, 432, 94]
theorem case8219 : Sol key8219 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(432, [432]),(94, [94])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(2,12),(3,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8220 : List Nat := [257, 258, 513, 516, 1032, 1040, 2080, 2112, 4098, 4104, 4128, 4180, 6016]
theorem case8220 : Sol key8220 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4180, [4180]),(6016, [6016])],[(0,8),(1,8),(0,9),(2,9),(3,10),(4,10),(5,11),(6,11),(1,12),(3,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8221 : List Nat := [257, 258, 513, 516, 1032, 1040, 2080, 2112, 4098, 4104, 4128, 4180, 2840]
theorem case8221 : Sol key8221 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4180, [4180]),(2840, [2840])],[(0,8),(1,8),(0,9),(2,9),(3,10),(4,10),(5,11),(6,11),(1,12),(3,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8222 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4100, 4352, 4608, 568, 5328]
theorem case8222 : Sol key8222 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(568, [568]),(5328, [5328])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(2,12),(8,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8223 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4098, 4100, 4352, 58, 5328]
theorem case8223 : Sol key8223 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(5328, [5328])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(1,12),(2,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8224 : List Nat := [257, 258, 513, 516, 1032, 1040, 2080, 2112, 4098, 4104, 4128, 4180, 920]
theorem case8224 : Sol key8224 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4180, [4180]),(920, [920])],[(0,8),(1,8),(0,9),(2,9),(3,10),(4,10),(5,11),(6,11),(1,12),(3,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8225 : List Nat := [257, 258, 513, 516, 1032, 1040, 2080, 2112, 4098, 4104, 4112, 4196, 7040]
theorem case8225 : Sol key8225 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4196, [4196]),(7040, [7040])],[(0,8),(1,8),(0,9),(2,9),(3,10),(4,10),(5,11),(6,11),(1,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8226 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4104, 4224, 4400, 6211]
theorem case8226 : Sol key8226 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4400, [4400]),(6211, [6211])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(3,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8227 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4104, 4128, 6144, 54, 5712]
theorem case8227 : Sol key8227 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54, [54]),(5712, [5712])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(3,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8228 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4104, 4128, 6144, 54, 1624]
theorem case8228 : Sol key8228 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54, [54]),(1624, [1624])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(3,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8229 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4104, 4128, 6144, 54, 5328]
theorem case8229 : Sol key8229 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54, [54]),(5328, [5328])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(3,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8230 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4104, 4128, 6144, 54, 4305]
theorem case8230 : Sol key8230 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54, [54]),(4305, [4305])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(3,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8231 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4104, 4128, 6144, 54, 4816]
theorem case8231 : Sol key8231 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54, [54]),(4816, [4816])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(3,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8232 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4104, 4128, 6144, 54, 728]
theorem case8232 : Sol key8232 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54, [54]),(728, [728])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(3,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8233 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4104, 4128, 6144, 54, 2245]
theorem case8233 : Sol key8233 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54, [54]),(2245, [2245])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(3,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8234 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4104, 4128, 6144, 54, 2756]
theorem case8234 : Sol key8234 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54, [54]),(2756, [2756])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(3,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8235 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4104, 4128, 6144, 54, 4560]
theorem case8235 : Sol key8235 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54, [54]),(4560, [4560])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(3,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8236 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4104, 4128, 6144, 54, 2500]
theorem case8236 : Sol key8236 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54, [54]),(2500, [2500])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(3,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8237 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4104, 4128, 6144, 54, 1226]
theorem case8237 : Sol key8237 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54, [54]),(1226, [1226])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(3,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8238 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4104, 4128, 6144, 54, 203]
theorem case8238 : Sol key8238 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54, [54]),(203, [203])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(3,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8239 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4104, 4128, 6144, 54, 716]
theorem case8239 : Sol key8239 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54, [54]),(716, [716])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(3,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8240 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4104, 4128, 6144, 54, 458]
theorem case8240 : Sol key8240 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54, [54]),(458, [458])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(3,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8241 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4104, 4128, 6144, 54, 1474]
theorem case8241 : Sol key8241 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54, [54]),(1474, [1474])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(3,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8242 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4104, 4128, 6144, 54, 451]
theorem case8242 : Sol key8242 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54, [54]),(451, [451])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(3,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8243 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4100, 4112, 4128, 4608, 808, 2500]
theorem case8243 : Sol key8243 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(808, [808]),(2500, [2500])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(2,12),(4,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8244 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4100, 4112, 4128, 4608, 808, 2276]
theorem case8244 : Sol key8244 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(808, [808]),(2276, [2276])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(2,12),(4,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8245 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4098, 4100, 4112, 4128, 298, 2246]
theorem case8245 : Sol key8245 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(298, [298]),(2246, [2246])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(1,12),(2,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8246 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4104, 4112, 4512, 3268]
theorem case8246 : Sol key8246 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(3268, [3268])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8247 : List Nat := [257, 258, 513, 516, 1032, 1040, 2080, 2112, 4098, 4100, 4104, 4208, 7552]
theorem case8247 : Sol key8247 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4208, [4208]),(7552, [7552])],[(0,8),(1,8),(0,9),(2,9),(3,10),(4,10),(5,11),(6,11),(1,12),(2,12),(3,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8248 : List Nat := [257, 514, 1028, 1032, 2049, 2064, 2304, 4098, 4112, 4128, 4608, 2092, 7360]
theorem case8248 : Sol key8248 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2092, [2092]),(7360, [7360])],[(0,8),(1,9),(2,10),(3,10),(0,11),(4,11),(8,11),(1,12),(4,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8249 : List Nat := [257, 514, 1028, 1032, 2049, 2064, 2304, 4098, 4112, 4128, 4608, 2092, 1264]
theorem case8249 : Sol key8249 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2092, [2092]),(1264, [1264])],[(0,8),(1,9),(2,10),(3,10),(0,11),(4,11),(8,11),(1,12),(4,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8250 : List Nat := [257, 513, 514, 1026, 1028, 2056, 2064, 4097, 4100, 4128, 4352, 57, 3424]
theorem case8250 : Sol key8250 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(3424, [3424])],[(0,8),(0,9),(1,9),(1,10),(2,10),(3,11),(4,11),(0,12),(2,12),(5,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8251 : List Nat := [257, 513, 514, 1026, 1028, 2056, 2064, 4097, 4100, 4128, 4352, 57, 3265]
theorem case8251 : Sol key8251 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(3265, [3265])],[(0,8),(0,9),(1,9),(1,10),(2,10),(3,11),(4,11),(0,12),(2,12),(5,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8252 : List Nat := [257, 513, 514, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4352, 27, 3169]
theorem case8252 : Sol key8252 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(3169, [3169])],[(0,8),(0,9),(1,9),(1,10),(2,10),(3,11),(4,11),(0,12),(1,12),(2,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8253 : List Nat := [257, 513, 514, 1026, 1028, 2056, 2064, 4098, 4100, 4128, 4352, 58, 3424]
theorem case8253 : Sol key8253 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(3424, [3424])],[(0,8),(0,9),(1,9),(1,10),(2,10),(3,11),(4,11),(1,12),(2,12),(5,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8254 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4100, 4352, 4608, 568, 2252]
theorem case8254 : Sol key8254 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(568, [568]),(2252, [2252])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(2,12),(8,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8255 : List Nat := [257, 513, 514, 1026, 1028, 2056, 2064, 4100, 4128, 4160, 4352, 120, 2213]
theorem case8255 : Sol key8255 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(2213, [2213])],[(0,8),(0,9),(1,9),(1,10),(2,10),(3,11),(4,11),(2,12),(5,12),(6,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8256 : List Nat := [257, 513, 514, 1026, 1028, 2056, 2064, 4098, 4100, 4128, 4352, 58, 2119]
theorem case8256 : Sol key8256 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(2119, [2119])],[(0,8),(0,9),(1,9),(1,10),(2,10),(3,11),(4,11),(1,12),(2,12),(5,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8257 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4098, 4100, 4352, 58, 2246]
theorem case8257 : Sol key8257 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(2246, [2246])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(1,12),(2,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8258 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4100, 4352, 4608, 568, 6344]
theorem case8258 : Sol key8258 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(568, [568]),(6344, [6344])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(2,12),(8,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8259 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4100, 4160, 4352, 120, 2189]
theorem case8259 : Sol key8259 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(2189, [2189])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(2,12),(6,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8260 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4098, 4100, 4352, 58, 6344]
theorem case8260 : Sol key8260 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(6344, [6344])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(1,12),(2,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8261 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4112, 4160, 4352, 108, 721]
theorem case8261 : Sol key8261 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(108, [108]),(721, [721])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(4,12),(6,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8262 : List Nat := [257, 258, 513, 516, 1032, 1040, 2080, 2112, 4098, 4104, 4128, 4180, 824]
theorem case8262 : Sol key8262 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4180, [4180]),(824, [824])],[(0,8),(1,8),(0,9),(2,9),(3,10),(4,10),(5,11),(6,11),(1,12),(3,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8263 : List Nat := [257, 258, 513, 516, 1032, 1040, 2080, 2112, 4098, 4104, 4112, 4196, 824]
theorem case8263 : Sol key8263 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4196, [4196]),(824, [824])],[(0,8),(1,8),(0,9),(2,9),(3,10),(4,10),(5,11),(6,11),(1,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8264 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4100, 4104, 4128, 4608, 432, 109]
theorem case8264 : Sol key8264 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(432, [432]),(109, [109])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(2,12),(3,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8265 : List Nat := [129, 258, 516, 1032, 2049, 2050, 2064, 4100, 4104, 4112, 4608, 3456, 1077]
theorem case8265 : Sol key8265 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3456, [3456]),(1077, [1077])],[(0,7),(1,8),(2,9),(3,10),(0,11),(1,11),(4,11),(2,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8266 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4104, 4224, 4400, 31]
theorem case8266 : Sol key8266 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4400, [4400]),(31, [31])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(3,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8267 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4104, 4112, 4512, 1301]
theorem case8267 : Sol key8267 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(1301, [1301])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8268 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4104, 4112, 4512, 1077]
theorem case8268 : Sol key8268 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(1077, [1077])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8269 : List Nat := [129, 258, 516, 1025, 1032, 2064, 2080, 4098, 4100, 4104, 4352, 688, 91]
theorem case8269 : Sol key8269 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(688, [688]),(91, [91])],[(0,7),(1,8),(2,9),(0,10),(3,10),(4,11),(5,11),(1,12),(2,12),(3,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8270 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4100, 4104, 4128, 4608, 432, 110]
theorem case8270 : Sol key8270 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(432, [432]),(110, [110])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(2,12),(3,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8271 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4112, 4128, 4488, 690]
theorem case8271 : Sol key8271 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4488, [4488]),(690, [690])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8272 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4112, 4224, 4392, 55]
theorem case8272 : Sol key8272 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4392, [4392]),(55, [55])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(4,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8273 : List Nat := [129, 258, 516, 1025, 1032, 2064, 2080, 4098, 4100, 4104, 4352, 688, 2250]
theorem case8273 : Sol key8273 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(688, [688]),(2250, [2250])],[(0,7),(1,8),(2,9),(0,10),(3,10),(4,11),(5,11),(1,12),(2,12),(3,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8274 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4112, 4128, 4488, 570]
theorem case8274 : Sol key8274 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4488, [4488]),(570, [570])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8275 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4112, 4224, 4392, 31]
theorem case8275 : Sol key8275 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4392, [4392]),(31, [31])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(4,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8276 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4104, 4112, 4512, 1349]
theorem case8276 : Sol key8276 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(1349, [1349])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8277 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4112, 4128, 4488, 722]
theorem case8277 : Sol key8277 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4488, [4488]),(722, [722])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8278 : List Nat := [257, 258, 513, 516, 1032, 1040, 2080, 2112, 4098, 4104, 4128, 4180, 968]
theorem case8278 : Sol key8278 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4180, [4180]),(968, [968])],[(0,8),(1,8),(0,9),(2,9),(3,10),(4,10),(5,11),(6,11),(1,12),(3,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8279 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4104, 4112, 4512, 1125]
theorem case8279 : Sol key8279 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(1125, [1125])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8280 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4112, 4224, 4392, 103]
theorem case8280 : Sol key8280 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4392, [4392]),(103, [103])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(4,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8281 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4104, 4112, 4512, 1140]
theorem case8281 : Sol key8281 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(1140, [1140])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8282 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4112, 4128, 4488, 632]
theorem case8282 : Sol key8282 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4488, [4488]),(632, [632])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8283 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4104, 4112, 4512, 1236]
theorem case8283 : Sol key8283 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(1236, [1236])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8284 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4104, 4224, 4400, 1236]
theorem case8284 : Sol key8284 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4400, [4400]),(1236, [1236])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(3,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8285 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4112, 4224, 4392, 2125]
theorem case8285 : Sol key8285 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4392, [4392]),(2125, [2125])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(4,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8286 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4104, 4112, 4512, 3396]
theorem case8286 : Sol key8286 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(3396, [3396])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8287 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4100, 4160, 4352, 120, 2245]
theorem case8287 : Sol key8287 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(2245, [2245])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(2,12),(6,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))
def keysR08192N96 := [key8192,key8193,key8194,key8195,key8196,key8197,key8198,key8199,key8200,key8201,key8202,key8203,key8204,key8205,key8206,key8207,key8208,key8209,key8210,key8211,key8212,key8213,key8214,key8215,key8216,key8217,key8218,key8219,key8220,key8221,key8222,key8223,key8224,key8225,key8226,key8227,key8228,key8229,key8230,key8231,key8232,key8233,key8234,key8235,key8236,key8237,key8238,key8239,key8240,key8241,key8242,key8243,key8244,key8245,key8246,key8247,key8248,key8249,key8250,key8251,key8252,key8253,key8254,key8255,key8256,key8257,key8258,key8259,key8260,key8261,key8262,key8263,key8264,key8265,key8266,key8267,key8268,key8269,key8270,key8271,key8272,key8273,key8274,key8275,key8276,key8277,key8278,key8279,key8280,key8281,key8282,key8283,key8284,key8285,key8286,key8287]
theorem checkedR08192N96 : ∀ k ∈ keysR08192N96, Sol k :=
  cons_solved case8192 <| cons_solved case8193 <| cons_solved case8194 <| cons_solved case8195 <| cons_solved case8196 <| cons_solved case8197 <| cons_solved case8198 <| cons_solved case8199 <| cons_solved case8200 <| cons_solved case8201 <| cons_solved case8202 <| cons_solved case8203 <| cons_solved case8204 <| cons_solved case8205 <| cons_solved case8206 <| cons_solved case8207 <| cons_solved case8208 <| cons_solved case8209 <| cons_solved case8210 <| cons_solved case8211 <| cons_solved case8212 <| cons_solved case8213 <| cons_solved case8214 <| cons_solved case8215 <| cons_solved case8216 <| cons_solved case8217 <| cons_solved case8218 <| cons_solved case8219 <| cons_solved case8220 <| cons_solved case8221 <| cons_solved case8222 <| cons_solved case8223 <| cons_solved case8224 <| cons_solved case8225 <| cons_solved case8226 <| cons_solved case8227 <| cons_solved case8228 <| cons_solved case8229 <| cons_solved case8230 <| cons_solved case8231 <| cons_solved case8232 <| cons_solved case8233 <| cons_solved case8234 <| cons_solved case8235 <| cons_solved case8236 <| cons_solved case8237 <| cons_solved case8238 <| cons_solved case8239 <| cons_solved case8240 <| cons_solved case8241 <| cons_solved case8242 <| cons_solved case8243 <| cons_solved case8244 <| cons_solved case8245 <| cons_solved case8246 <| cons_solved case8247 <| cons_solved case8248 <| cons_solved case8249 <| cons_solved case8250 <| cons_solved case8251 <| cons_solved case8252 <| cons_solved case8253 <| cons_solved case8254 <| cons_solved case8255 <| cons_solved case8256 <| cons_solved case8257 <| cons_solved case8258 <| cons_solved case8259 <| cons_solved case8260 <| cons_solved case8261 <| cons_solved case8262 <| cons_solved case8263 <| cons_solved case8264 <| cons_solved case8265 <| cons_solved case8266 <| cons_solved case8267 <| cons_solved case8268 <| cons_solved case8269 <| cons_solved case8270 <| cons_solved case8271 <| cons_solved case8272 <| cons_solved case8273 <| cons_solved case8274 <| cons_solved case8275 <| cons_solved case8276 <| cons_solved case8277 <| cons_solved case8278 <| cons_solved case8279 <| cons_solved case8280 <| cons_solved case8281 <| cons_solved case8282 <| cons_solved case8283 <| cons_solved case8284 <| cons_solved case8285 <| cons_solved case8286 <| cons_solved case8287 <| by simp
end EFLM30Mixed
