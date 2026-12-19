module
public import EFL13.Quick.PlanQuick
public import EFL13.M30Mixed.Plan
@[expose] public section
namespace EFLM30Mixed
open Finset EFL13Geometry EFLThreeFivesM25 EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def key4160 : List Nat := [257, 513, 514, 1028, 1032, 2064, 2080, 4098, 4100, 4160, 4352, 120, 2189]
theorem case4160 : Sol key4160 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(2189, [2189])],[(0,8),(0,9),(1,9),(2,10),(3,10),(4,11),(5,11),(1,12),(2,12),(6,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4161 : List Nat := [257, 514, 516, 1032, 1040, 2080, 2112, 4097, 4098, 4104, 4352, 116, 2190]
theorem case4161 : Sol key4161 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(2190, [2190])],[(0,8),(1,9),(2,9),(3,10),(4,10),(5,11),(6,11),(0,12),(1,12),(3,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4162 : List Nat := [257, 514, 1028, 1032, 2064, 2080, 4097, 4098, 4100, 4104, 4352, 4656, 2573]
theorem case4162 : Sol key4162 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4656, [4656]),(2573, [2573])],[(0,8),(1,9),(2,10),(3,10),(4,11),(5,11),(0,12),(1,12),(2,12),(3,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4163 : List Nat := [257, 514, 1028, 1032, 2049, 2064, 2080, 4098, 4112, 4128, 4608, 2316, 496]
theorem case4163 : Sol key4163 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2316, [2316]),(496, [496])],[(0,8),(1,9),(2,10),(3,10),(0,11),(4,11),(5,11),(1,12),(4,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4164 : List Nat := [257, 513, 514, 1028, 1032, 2064, 2080, 4098, 4100, 4104, 4160, 368, 908]
theorem case4164 : Sol key4164 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(368, [368]),(908, [908])],[(0,8),(0,9),(1,9),(2,10),(3,10),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4165 : List Nat := [257, 513, 514, 1028, 1032, 2064, 2080, 4098, 4100, 4104, 4160, 368, 716]
theorem case4165 : Sol key4165 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(368, [368]),(716, [716])],[(0,8),(0,9),(1,9),(2,10),(3,10),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4166 : List Nat := [257, 513, 514, 1026, 1028, 2056, 2064, 2080, 4104, 4112, 4128, 6404, 314]
theorem case4166 : Sol key4166 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6404, [6404]),(314, [314])],[(0,8),(0,9),(1,9),(1,10),(2,10),(3,11),(4,11),(5,11),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4167 : List Nat := [257, 513, 514, 1026, 1028, 2056, 2064, 2080, 4104, 4112, 4128, 6404, 346]
theorem case4167 : Sol key4167 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6404, [6404]),(346, [346])],[(0,8),(0,9),(1,9),(1,10),(2,10),(3,11),(4,11),(5,11),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4168 : List Nat := [257, 513, 514, 1026, 1028, 2056, 2064, 2080, 4104, 4112, 4128, 6404, 458]
theorem case4168 : Sol key4168 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6404, [6404]),(458, [458])],[(0,8),(0,9),(1,9),(1,10),(2,10),(3,11),(4,11),(5,11),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4169 : List Nat := [257, 513, 514, 1028, 1032, 2064, 2080, 4098, 4100, 4112, 4160, 360, 916]
theorem case4169 : Sol key4169 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(360, [360]),(916, [916])],[(0,8),(0,9),(1,9),(2,10),(3,10),(4,11),(5,11),(1,12),(2,12),(4,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4170 : List Nat := [257, 513, 514, 1028, 1032, 2064, 2080, 4098, 4100, 4112, 4160, 360, 724]
theorem case4170 : Sol key4170 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(360, [360]),(724, [724])],[(0,8),(0,9),(1,9),(2,10),(3,10),(4,11),(5,11),(1,12),(2,12),(4,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4171 : List Nat := [257, 513, 514, 1028, 1032, 2064, 2080, 4098, 4100, 4104, 5120, 1328, 844]
theorem case4171 : Sol key4171 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1328, [1328]),(844, [844])],[(0,8),(0,9),(1,9),(2,10),(3,10),(4,11),(5,11),(1,12),(2,12),(3,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4172 : List Nat := [257, 513, 514, 1028, 1032, 2064, 2080, 4098, 4100, 4104, 5120, 1328, 5056]
theorem case4172 : Sol key4172 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1328, [1328]),(5056, [5056])],[(0,8),(0,9),(1,9),(2,10),(3,10),(4,11),(5,11),(1,12),(2,12),(3,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4173 : List Nat := [257, 513, 514, 1028, 1032, 2064, 2080, 4098, 4100, 4104, 5120, 1328, 460]
theorem case4173 : Sol key4173 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1328, [1328]),(460, [460])],[(0,8),(0,9),(1,9),(2,10),(3,10),(4,11),(5,11),(1,12),(2,12),(3,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4174 : List Nat := [257, 513, 514, 1026, 1028, 2056, 2064, 2080, 4104, 4112, 4128, 6404, 1081]
theorem case4174 : Sol key4174 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6404, [6404]),(1081, [1081])],[(0,8),(0,9),(1,9),(1,10),(2,10),(3,11),(4,11),(5,11),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4175 : List Nat := [257, 513, 514, 1026, 1028, 2056, 2064, 2080, 4104, 4112, 4128, 6404, 1113]
theorem case4175 : Sol key4175 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6404, [6404]),(1113, [1113])],[(0,8),(0,9),(1,9),(1,10),(2,10),(3,11),(4,11),(5,11),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4176 : List Nat := [257, 513, 514, 1028, 1032, 2064, 2080, 4098, 4100, 4112, 4160, 360, 2756]
theorem case4176 : Sol key4176 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(360, [360]),(2756, [2756])],[(0,8),(0,9),(1,9),(2,10),(3,10),(4,11),(5,11),(1,12),(2,12),(4,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4177 : List Nat := [257, 513, 514, 1028, 1032, 2064, 2080, 4097, 4098, 4100, 4352, 57, 844]
theorem case4177 : Sol key4177 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(844, [844])],[(0,8),(0,9),(1,9),(2,10),(3,10),(4,11),(5,11),(0,12),(1,12),(2,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4178 : List Nat := [257, 513, 514, 1028, 1032, 2064, 2080, 4097, 4098, 4100, 4352, 57, 460]
theorem case4178 : Sol key4178 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(460, [460])],[(0,8),(0,9),(1,9),(2,10),(3,10),(4,11),(5,11),(0,12),(1,12),(2,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4179 : List Nat := [257, 513, 514, 1028, 1032, 2064, 2080, 4097, 4098, 4100, 4352, 57, 716]
theorem case4179 : Sol key4179 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(716, [716])],[(0,8),(0,9),(1,9),(2,10),(3,10),(4,11),(5,11),(0,12),(1,12),(2,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4180 : List Nat := [257, 514, 1028, 1032, 2049, 2064, 2080, 4098, 4112, 4128, 4608, 2316, 244]
theorem case4180 : Sol key4180 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2316, [2316]),(244, [244])],[(0,8),(1,9),(2,10),(3,10),(0,11),(4,11),(5,11),(1,12),(4,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4181 : List Nat := [257, 513, 514, 1028, 1032, 2064, 2080, 4098, 4100, 4104, 4160, 368, 2636]
theorem case4181 : Sol key4181 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(368, [368]),(2636, [2636])],[(0,8),(0,9),(1,9),(2,10),(3,10),(4,11),(5,11),(1,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4182 : List Nat := [257, 513, 514, 1028, 1032, 2064, 2080, 4098, 4100, 4160, 4352, 120, 2119]
theorem case4182 : Sol key4182 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(2119, [2119])],[(0,8),(0,9),(1,9),(2,10),(3,10),(4,11),(5,11),(1,12),(2,12),(6,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4183 : List Nat := [257, 514, 516, 1032, 1040, 2080, 2112, 4097, 4098, 4100, 4352, 120, 2190]
theorem case4183 : Sol key4183 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(2190, [2190])],[(0,8),(1,9),(2,9),(3,10),(4,10),(5,11),(6,11),(0,12),(1,12),(2,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4184 : List Nat := [513, 1026, 2049, 2052, 2560, 4097, 4098, 4100, 4104, 4112, 6144, 1049, 558]
theorem case4184 : Sol key4184 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(558, [558])],[(0,9),(1,10),(0,11),(2,11),(9,11),(0,12),(1,12),(2,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4185 : List Nat := [513, 1026, 2049, 2052, 2560, 4097, 4098, 4100, 4104, 4112, 6144, 1049, 103]
theorem case4185 : Sol key4185 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(103, [103])],[(0,9),(1,10),(0,11),(2,11),(9,11),(0,12),(1,12),(2,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4186 : List Nat := [513, 1026, 2049, 2052, 2560, 4097, 4098, 4100, 4104, 4112, 6144, 1049, 5728]
theorem case4186 : Sol key4186 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(5728, [5728])],[(0,9),(1,10),(0,11),(2,11),(9,11),(0,12),(1,12),(2,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4187 : List Nat := [513, 1026, 2049, 2052, 2560, 4097, 4098, 4100, 4104, 4112, 6144, 1049, 2154]
theorem case4187 : Sol key4187 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(2154, [2154])],[(0,9),(1,10),(0,11),(2,11),(9,11),(0,12),(1,12),(2,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4188 : List Nat := [513, 1026, 2049, 2052, 2560, 4097, 4098, 4100, 4104, 4112, 6144, 1049, 618]
theorem case4188 : Sol key4188 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(618, [618])],[(0,9),(1,10),(0,11),(2,11),(9,11),(0,12),(1,12),(2,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4189 : List Nat := [513, 1026, 2049, 2052, 2560, 4097, 4098, 4100, 4104, 4112, 6144, 1049, 620]
theorem case4189 : Sol key4189 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(620, [620])],[(0,9),(1,10),(0,11),(2,11),(9,11),(0,12),(1,12),(2,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4190 : List Nat := [513, 1026, 2049, 2052, 2560, 4097, 4098, 4100, 4104, 4112, 6144, 1049, 227]
theorem case4190 : Sol key4190 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(227, [227])],[(0,9),(1,10),(0,11),(2,11),(9,11),(0,12),(1,12),(2,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4191 : List Nat := [513, 1026, 2049, 2052, 2560, 4097, 4098, 4100, 4104, 4112, 6144, 1049, 229]
theorem case4191 : Sol key4191 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(229, [229])],[(0,9),(1,10),(0,11),(2,11),(9,11),(0,12),(1,12),(2,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4192 : List Nat := [513, 1026, 2049, 2052, 2560, 4097, 4098, 4100, 4104, 4112, 6144, 1049, 5344]
theorem case4192 : Sol key4192 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(5344, [5344])],[(0,9),(1,10),(0,11),(2,11),(9,11),(0,12),(1,12),(2,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4193 : List Nat := [513, 1026, 2049, 2052, 2560, 4097, 4098, 4100, 4104, 4112, 6144, 1049, 2280]
theorem case4193 : Sol key4193 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(2280, [2280])],[(0,9),(1,10),(0,11),(2,11),(9,11),(0,12),(1,12),(2,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4194 : List Nat := [513, 1026, 2049, 2052, 2560, 4098, 4100, 4104, 4112, 4128, 5120, 2104, 203]
theorem case4194 : Sol key4194 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2104, [2104]),(203, [203])],[(0,9),(1,10),(0,11),(2,11),(9,11),(1,12),(2,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4195 : List Nat := [513, 1026, 2049, 2052, 2560, 4098, 4100, 4104, 4112, 4128, 5120, 2104, 206]
theorem case4195 : Sol key4195 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2104, [2104]),(206, [206])],[(0,9),(1,10),(0,11),(2,11),(9,11),(1,12),(2,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4196 : List Nat := [513, 1026, 2049, 2052, 2056, 4097, 4098, 4100, 4112, 4608, 6144, 1049, 103]
theorem case4196 : Sol key4196 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(103, [103])],[(0,9),(1,10),(0,11),(2,11),(3,11),(0,12),(1,12),(2,12),(4,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4197 : List Nat := [513, 1026, 2049, 2052, 2056, 4097, 4098, 4100, 4112, 4608, 6144, 1049, 618]
theorem case4197 : Sol key4197 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(618, [618])],[(0,9),(1,10),(0,11),(2,11),(3,11),(0,12),(1,12),(2,12),(4,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4198 : List Nat := [513, 1026, 1028, 1032, 2049, 2050, 2052, 4104, 4112, 4128, 4608, 3120, 218]
theorem case4198 : Sol key4198 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3120, [3120]),(218, [218])],[(0,9),(1,10),(2,10),(3,10),(0,11),(1,11),(2,11),(3,12),(4,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4199 : List Nat := [513, 1026, 1028, 2056, 2064, 3072, 4097, 4098, 4104, 5120, 6144, 4628, 47]
theorem case4199 : Sol key4199 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4628, [4628]),(47, [47])],[(0,9),(1,10),(2,10),(3,11),(4,11),(10,11),(0,12),(1,12),(3,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4200 : List Nat := [513, 1026, 1028, 2056, 2064, 3072, 4097, 4098, 4104, 5120, 6144, 4628, 115]
theorem case4200 : Sol key4200 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4628, [4628]),(115, [115])],[(0,9),(1,10),(2,10),(4,11),(3,11),(10,11),(0,12),(1,12),(3,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4201 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4104, 4160, 4608, 116, 1936]
theorem case4201 : Sol key4201 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(1936, [1936])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(3,12),(6,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4202 : List Nat := [513, 1026, 1028, 1032, 2049, 2050, 2052, 4112, 4128, 5120, 6144, 568, 4171]
theorem case4202 : Sol key4202 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(568, [568]),(4171, [4171])],[(0,9),(1,10),(2,10),(3,10),(0,11),(1,11),(2,11),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4203 : List Nat := [513, 1026, 1028, 1032, 2049, 2050, 2052, 4112, 4128, 5120, 6144, 568, 4802]
theorem case4203 : Sol key4203 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(568, [568]),(4802, [4802])],[(0,9),(1,10),(2,10),(3,10),(0,11),(1,11),(2,11),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4204 : List Nat := [513, 1026, 1028, 1032, 2049, 2050, 2052, 4112, 4128, 5120, 6144, 568, 466]
theorem case4204 : Sol key4204 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(568, [568]),(466, [466])],[(0,9),(1,10),(2,10),(3,10),(0,11),(1,11),(2,11),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4205 : List Nat := [513, 1026, 1028, 1032, 2049, 2064, 2080, 4112, 4128, 5120, 6144, 526, 211]
theorem case4205 : Sol key4205 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(526, [526]),(211, [211])],[(0,9),(1,10),(2,10),(3,10),(0,11),(4,11),(5,11),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4206 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4100, 5120, 6144, 1050, 3680]
theorem case4206 : Sol key4206 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1050, [1050]),(3680, [3680])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(2,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4207 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4100, 5120, 6144, 1050, 103]
theorem case4207 : Sol key4207 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1050, [1050]),(103, [103])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(2,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4208 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4100, 5120, 6144, 1050, 4712]
theorem case4208 : Sol key4208 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1050, [1050]),(4712, [4712])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(2,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4209 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4100, 5120, 6144, 1050, 620]
theorem case4209 : Sol key4209 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1050, [1050]),(620, [620])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(2,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4210 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4100, 5120, 6144, 1050, 4201]
theorem case4210 : Sol key4210 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1050, [1050]),(4201, [4201])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(2,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4211 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4100, 5120, 6144, 1050, 3296]
theorem case4211 : Sol key4211 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1050, [1050]),(3296, [3296])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(2,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4212 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4100, 5120, 6144, 1050, 230]
theorem case4212 : Sol key4212 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1050, [1050]),(230, [230])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(2,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4213 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4100, 5120, 6144, 1050, 227]
theorem case4213 : Sol key4213 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1050, [1050]),(227, [227])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(2,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4214 : List Nat := [513, 514, 1025, 1028, 2050, 2056, 2064, 4098, 4100, 5120, 6144, 1050, 4328]
theorem case4214 : Sol key4214 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1050, [1050]),(4328, [4328])],[(0,9),(1,9),(0,10),(2,10),(1,11),(3,11),(4,11),(1,12),(2,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4215 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4100, 4104, 4160, 624, 5520]
theorem case4215 : Sol key4215 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(624, [624]),(5520, [5520])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4216 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4100, 4104, 4160, 624, 1425]
theorem case4216 : Sol key4216 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(624, [624]),(1425, [1425])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4217 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2560, 4100, 4128, 4608, 6144, 58, 5187]
theorem case4217 : Sol key4217 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(5187, [5187])],[(0,9),(1,9),(2,10),(3,10),(0,11),(4,11),(9,11),(2,12),(5,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4218 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2560, 4100, 4128, 4608, 6144, 58, 716]
theorem case4218 : Sol key4218 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(716, [716])],[(0,9),(1,9),(2,10),(3,10),(0,11),(4,11),(9,11),(2,12),(5,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4219 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2560, 4100, 4128, 4608, 6144, 58, 2246]
theorem case4219 : Sol key4219 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(2246, [2246])],[(1,9),(0,9),(2,10),(3,10),(0,11),(4,11),(9,11),(2,12),(5,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4220 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2560, 4100, 4128, 4608, 6144, 58, 3266]
theorem case4220 : Sol key4220 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(3266, [3266])],[(1,9),(0,9),(2,10),(3,10),(0,11),(4,11),(9,11),(2,12),(5,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4221 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2560, 4100, 4128, 4608, 6144, 58, 5314]
theorem case4221 : Sol key4221 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(5314, [5314])],[(1,9),(0,9),(2,10),(3,10),(0,11),(4,11),(9,11),(2,12),(5,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4222 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2560, 4100, 4128, 4608, 6144, 58, 4291]
theorem case4222 : Sol key4222 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(4291, [4291])],[(0,9),(1,9),(2,10),(3,10),(0,11),(4,11),(9,11),(2,12),(5,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4223 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2560, 4100, 4128, 4608, 6144, 58, 199]
theorem case4223 : Sol key4223 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(199, [199])],[(0,9),(1,9),(2,10),(3,10),(0,11),(4,11),(9,11),(2,12),(5,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4224 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2560, 4100, 4128, 4608, 6144, 58, 740]
theorem case4224 : Sol key4224 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(740, [740])],[(0,9),(1,9),(2,10),(3,10),(0,11),(4,11),(9,11),(2,12),(5,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4225 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2560, 4100, 4128, 4608, 6144, 58, 1760]
theorem case4225 : Sol key4225 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(1760, [1760])],[(0,9),(1,9),(2,10),(3,10),(0,11),(4,11),(9,11),(2,12),(5,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4226 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2560, 4100, 4128, 4608, 6144, 58, 968]
theorem case4226 : Sol key4226 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(968, [968])],[(0,9),(1,9),(2,10),(3,10),(0,11),(4,11),(9,11),(2,12),(5,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4227 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2560, 4100, 4128, 4608, 6144, 58, 2498]
theorem case4227 : Sol key4227 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(2498, [2498])],[(1,9),(0,9),(2,10),(3,10),(0,11),(4,11),(9,11),(2,12),(5,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4228 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2560, 4100, 4128, 4608, 6144, 58, 4546]
theorem case4228 : Sol key4228 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(4546, [4546])],[(1,9),(0,9),(2,10),(3,10),(0,11),(4,11),(9,11),(2,12),(5,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4229 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2560, 4100, 4128, 4608, 6144, 58, 992]
theorem case4229 : Sol key4229 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(992, [992])],[(0,9),(1,9),(2,10),(3,10),(0,11),(4,11),(9,11),(2,12),(5,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4230 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2560, 4100, 4128, 4608, 6144, 58, 4297]
theorem case4230 : Sol key4230 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(4297, [4297])],[(0,9),(1,9),(2,10),(3,10),(0,11),(4,11),(9,11),(2,12),(5,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4231 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2560, 4100, 4128, 4608, 6144, 58, 205]
theorem case4231 : Sol key4231 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(205, [205])],[(0,9),(1,9),(2,10),(3,10),(0,11),(4,11),(9,11),(2,12),(5,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4232 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2560, 4100, 4128, 4608, 6144, 58, 229]
theorem case4232 : Sol key4232 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(229, [229])],[(0,9),(1,9),(2,10),(3,10),(0,11),(4,11),(9,11),(2,12),(5,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4233 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2560, 4100, 4128, 4608, 6144, 58, 1249]
theorem case4233 : Sol key4233 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(1249, [1249])],[(0,9),(1,9),(2,10),(3,10),(0,11),(4,11),(9,11),(2,12),(5,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4234 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2560, 4100, 4128, 4608, 6144, 58, 4552]
theorem case4234 : Sol key4234 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(4552, [4552])],[(1,9),(0,9),(2,10),(3,10),(0,11),(4,11),(9,11),(2,12),(5,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4235 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2560, 4100, 4128, 4608, 6144, 58, 481]
theorem case4235 : Sol key4235 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(481, [481])],[(0,9),(1,9),(2,10),(3,10),(0,11),(4,11),(9,11),(2,12),(5,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4236 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2080, 4098, 4112, 4128, 4160, 2124, 916]
theorem case4236 : Sol key4236 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2124, [2124]),(916, [916])],[(0,9),(1,9),(2,10),(3,10),(0,11),(4,11),(5,11),(1,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4237 : List Nat := [513, 514, 1028, 1032, 2049, 2064, 2080, 4098, 4112, 4128, 4160, 2124, 976]
theorem case4237 : Sol key4237 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2124, [2124]),(976, [976])],[(0,9),(1,9),(2,10),(3,10),(0,11),(4,11),(5,11),(1,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4238 : List Nat := [513, 1025, 1026, 2050, 2052, 4098, 4100, 4104, 4112, 4128, 4608, 58, 6592]
theorem case4238 : Sol key4238 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(6592, [6592])],[(0,9),(0,10),(1,10),(1,11),(2,11),(1,12),(2,12),(3,12),(4,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4239 : List Nat := [257, 514, 1025, 1028, 2049, 2052, 2056, 4097, 4098, 4100, 6144, 780, 55]
theorem case4239 : Sol key4239 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(780, [780]),(55, [55])],[(0,8),(1,9),(0,10),(2,10),(0,11),(2,11),(3,11),(0,12),(1,12),(2,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4240 : List Nat := [257, 514, 1025, 1028, 2049, 2052, 2056, 4097, 4098, 4100, 6144, 780, 5176]
theorem case4240 : Sol key4240 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(780, [780]),(5176, [5176])],[(0,8),(1,9),(0,10),(2,10),(0,11),(2,11),(3,11),(0,12),(1,12),(2,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4241 : List Nat := [257, 514, 1025, 1028, 2049, 2052, 2056, 4097, 4098, 4100, 6144, 780, 1082]
theorem case4241 : Sol key4241 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(780, [780]),(1082, [1082])],[(0,8),(1,9),(0,10),(2,10),(0,11),(2,11),(3,11),(0,12),(1,12),(2,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4242 : List Nat := [257, 514, 1025, 1028, 2049, 2052, 2056, 4097, 4098, 4100, 6144, 780, 5424]
theorem case4242 : Sol key4242 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(780, [780]),(5424, [5424])],[(0,8),(1,9),(0,10),(2,10),(0,11),(2,11),(3,11),(0,12),(1,12),(2,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4243 : List Nat := [257, 514, 1025, 1028, 2049, 2052, 2056, 4097, 4098, 4100, 6144, 780, 117]
theorem case4243 : Sol key4243 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(780, [780]),(117, [117])],[(0,8),(1,9),(0,10),(2,10),(0,11),(2,11),(3,11),(0,12),(1,12),(2,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4244 : List Nat := [257, 514, 1025, 1028, 2049, 2052, 2056, 4097, 4098, 4100, 6144, 780, 4216]
theorem case4244 : Sol key4244 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(780, [780]),(4216, [4216])],[(0,8),(1,9),(0,10),(2,10),(0,11),(2,11),(3,11),(0,12),(1,12),(2,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4245 : List Nat := [257, 514, 1025, 1028, 2049, 2052, 2056, 4097, 4098, 4100, 6144, 780, 4464]
theorem case4245 : Sol key4245 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(780, [780]),(4464, [4464])],[(0,8),(1,9),(0,10),(2,10),(0,11),(2,11),(3,11),(0,12),(1,12),(2,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4246 : List Nat := [513, 514, 1025, 1028, 2050, 2052, 2056, 4097, 4104, 4112, 4128, 2097, 7744]
theorem case4246 : Sol key4246 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2097, [2097]),(7744, [7744])],[(0,9),(1,9),(0,10),(2,10),(1,11),(2,11),(3,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4247 : List Nat := [513, 514, 1025, 1028, 2050, 2052, 2056, 4097, 4104, 4112, 4128, 2097, 79]
theorem case4247 : Sol key4247 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2097, [2097]),(79, [79])],[(0,9),(1,9),(0,10),(2,10),(1,11),(2,11),(3,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4248 : List Nat := [513, 514, 1025, 1028, 2050, 2052, 2056, 4097, 4104, 4112, 4128, 2097, 1624]
theorem case4248 : Sol key4248 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2097, [2097]),(1624, [1624])],[(0,9),(1,9),(0,10),(2,10),(1,11),(2,11),(3,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4249 : List Nat := [513, 514, 1025, 1028, 2050, 2052, 2056, 4097, 4104, 4112, 4128, 2097, 199]
theorem case4249 : Sol key4249 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2097, [2097]),(199, [199])],[(0,9),(1,9),(0,10),(2,10),(1,11),(2,11),(3,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4250 : List Nat := [513, 514, 1025, 1028, 2050, 2052, 2056, 4097, 4104, 4112, 4128, 2097, 6592]
theorem case4250 : Sol key4250 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2097, [2097]),(6592, [6592])],[(0,9),(1,9),(0,10),(2,10),(1,11),(2,11),(3,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4251 : List Nat := [513, 514, 1025, 1028, 2050, 2052, 2056, 4097, 4104, 4112, 4128, 2097, 457]
theorem case4251 : Sol key4251 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2097, [2097]),(457, [457])],[(0,9),(1,9),(0,10),(2,10),(1,11),(2,11),(3,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4252 : List Nat := [513, 1026, 1028, 2050, 2052, 2056, 2064, 4097, 4098, 4100, 4608, 30, 1129]
theorem case4252 : Sol key4252 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(30, [30]),(1129, [1129])],[(0,9),(1,10),(2,10),(1,11),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4253 : List Nat := [257, 514, 1028, 1032, 2049, 2050, 3072, 4097, 4352, 5120, 6144, 525, 1075]
theorem case4253 : Sol key4253 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(525, [525]),(1075, [1075])],[(0,8),(1,9),(2,10),(3,10),(0,11),(1,11),(10,11),(0,12),(8,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4254 : List Nat := [257, 514, 1028, 1032, 2049, 2050, 3072, 4097, 4352, 5120, 6144, 525, 1840]
theorem case4254 : Sol key4254 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(525, [525]),(1840, [1840])],[(0,8),(1,9),(2,10),(3,10),(0,11),(1,11),(10,11),(0,12),(8,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4255 : List Nat := [257, 514, 1028, 1032, 2049, 2050, 3072, 4097, 4352, 5120, 6144, 525, 2864]
theorem case4255 : Sol key4255 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(525, [525]),(2864, [2864])],[(0,8),(1,9),(2,10),(3,10),(0,11),(1,11),(10,11),(0,12),(8,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))
def keysR04160N96 := [key4160,key4161,key4162,key4163,key4164,key4165,key4166,key4167,key4168,key4169,key4170,key4171,key4172,key4173,key4174,key4175,key4176,key4177,key4178,key4179,key4180,key4181,key4182,key4183,key4184,key4185,key4186,key4187,key4188,key4189,key4190,key4191,key4192,key4193,key4194,key4195,key4196,key4197,key4198,key4199,key4200,key4201,key4202,key4203,key4204,key4205,key4206,key4207,key4208,key4209,key4210,key4211,key4212,key4213,key4214,key4215,key4216,key4217,key4218,key4219,key4220,key4221,key4222,key4223,key4224,key4225,key4226,key4227,key4228,key4229,key4230,key4231,key4232,key4233,key4234,key4235,key4236,key4237,key4238,key4239,key4240,key4241,key4242,key4243,key4244,key4245,key4246,key4247,key4248,key4249,key4250,key4251,key4252,key4253,key4254,key4255]
theorem checkedR04160N96 : ∀ k ∈ keysR04160N96, Sol k :=
  cons_solved case4160 <| cons_solved case4161 <| cons_solved case4162 <| cons_solved case4163 <| cons_solved case4164 <| cons_solved case4165 <| cons_solved case4166 <| cons_solved case4167 <| cons_solved case4168 <| cons_solved case4169 <| cons_solved case4170 <| cons_solved case4171 <| cons_solved case4172 <| cons_solved case4173 <| cons_solved case4174 <| cons_solved case4175 <| cons_solved case4176 <| cons_solved case4177 <| cons_solved case4178 <| cons_solved case4179 <| cons_solved case4180 <| cons_solved case4181 <| cons_solved case4182 <| cons_solved case4183 <| cons_solved case4184 <| cons_solved case4185 <| cons_solved case4186 <| cons_solved case4187 <| cons_solved case4188 <| cons_solved case4189 <| cons_solved case4190 <| cons_solved case4191 <| cons_solved case4192 <| cons_solved case4193 <| cons_solved case4194 <| cons_solved case4195 <| cons_solved case4196 <| cons_solved case4197 <| cons_solved case4198 <| cons_solved case4199 <| cons_solved case4200 <| cons_solved case4201 <| cons_solved case4202 <| cons_solved case4203 <| cons_solved case4204 <| cons_solved case4205 <| cons_solved case4206 <| cons_solved case4207 <| cons_solved case4208 <| cons_solved case4209 <| cons_solved case4210 <| cons_solved case4211 <| cons_solved case4212 <| cons_solved case4213 <| cons_solved case4214 <| cons_solved case4215 <| cons_solved case4216 <| cons_solved case4217 <| cons_solved case4218 <| cons_solved case4219 <| cons_solved case4220 <| cons_solved case4221 <| cons_solved case4222 <| cons_solved case4223 <| cons_solved case4224 <| cons_solved case4225 <| cons_solved case4226 <| cons_solved case4227 <| cons_solved case4228 <| cons_solved case4229 <| cons_solved case4230 <| cons_solved case4231 <| cons_solved case4232 <| cons_solved case4233 <| cons_solved case4234 <| cons_solved case4235 <| cons_solved case4236 <| cons_solved case4237 <| cons_solved case4238 <| cons_solved case4239 <| cons_solved case4240 <| cons_solved case4241 <| cons_solved case4242 <| cons_solved case4243 <| cons_solved case4244 <| cons_solved case4245 <| cons_solved case4246 <| cons_solved case4247 <| cons_solved case4248 <| cons_solved case4249 <| cons_solved case4250 <| cons_solved case4251 <| cons_solved case4252 <| cons_solved case4253 <| cons_solved case4254 <| cons_solved case4255 <| by simp
end EFLM30Mixed
