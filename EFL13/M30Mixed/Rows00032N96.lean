module
public import EFL13.Quick.PlanQuick
public import EFL13.M30Mixed.Plan
@[expose] public section
namespace EFLM30Mixed
open Finset EFL13Geometry EFLThreeFivesM25 EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def key32 : List Nat := [1025, 1026, 2049, 2050, 2052, 4100, 4104, 4112, 4128, 5120, 6144, 1080, 4545]
theorem case32 : Sol key32 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(4545, [4545])],[(0,10),(1,10),(0,11),(1,11),(2,11),(2,12),(3,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key33 : List Nat := [1025, 1026, 2049, 2050, 2052, 4100, 4104, 4112, 4128, 5120, 6144, 1080, 1476]
theorem case33 : Sol key33 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(1476, [1476])],[(0,10),(1,10),(0,11),(1,11),(2,11),(2,12),(3,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key34 : List Nat := [1025, 1026, 2049, 2050, 2052, 4100, 4104, 4112, 4128, 4160, 6144, 120, 143]
theorem case34 : Sol key34 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(143, [143])],[(0,10),(1,10),(0,11),(1,11),(2,11),(2,12),(3,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key35 : List Nat := [1025, 1026, 2049, 2050, 2052, 4100, 4104, 4112, 4128, 4160, 6144, 120, 908]
theorem case35 : Sol key35 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(908, [908])],[(0,10),(1,10),(0,11),(1,11),(2,11),(2,12),(3,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key36 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 5120, 3120, 31]
theorem case36 : Sol key36 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3120, [3120]),(31, [31])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key37 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 5120, 3120, 87]
theorem case37 : Sol key37 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3120, [3120]),(87, [87])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key38 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 5120, 3120, 93]
theorem case38 : Sol key38 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3120, [3120]),(93, [93])],[(0,10),(1,10),(0,11),(2,11),(3,11),(2,12),(1,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key39 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 5120, 3120, 94]
theorem case39 : Sol key39 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3120, [3120]),(94, [94])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key40 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 5120, 3120, 1228]
theorem case40 : Sol key40 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3120, [3120]),(1228, [1228])],[(0,10),(1,10),(0,11),(2,11),(3,11),(2,12),(1,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key41 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 5120, 3120, 211]
theorem case41 : Sol key41 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3120, [3120]),(211, [211])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key42 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 5120, 3120, 213]
theorem case42 : Sol key42 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3120, [3120]),(213, [213])],[(0,10),(1,10),(0,11),(2,11),(3,11),(2,12),(1,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key43 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 5120, 3120, 214]
theorem case43 : Sol key43 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3120, [3120]),(214, [214])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key44 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 5120, 3120, 6592]
theorem case44 : Sol key44 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3120, [3120]),(6592, [6592])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key45 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 5120, 3120, 1476]
theorem case45 : Sol key45 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3120, [3120]),(1476, [1476])],[(0,10),(1,10),(0,11),(2,11),(3,11),(2,12),(1,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key46 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 4160, 2160, 157]
theorem case46 : Sol key46 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2160, [2160]),(157, [157])],[(0,10),(1,10),(0,11),(2,11),(3,11),(2,12),(1,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key47 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 5120, 6144, 1080, 1476]
theorem case47 : Sol key47 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(1476, [1476])],[(0,10),(1,10),(2,11),(3,11),(4,11),(2,12),(0,12),(1,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key48 : List Nat := [1025, 2050, 2052, 4097, 4098, 4100, 4104, 4112, 4128, 5120, 6144, 2104, 79]
theorem case48 : Sol key48 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6201, [2104, 4097]),(79, [79])],[(0,10),(1,11),(2,11),(3,12),(1,12),(2,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key49 : List Nat := [1025, 2050, 2052, 4097, 4098, 4100, 4104, 4112, 4128, 5120, 6144, 2104, 203]
theorem case49 : Sol key49 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6201, [2104, 4097]),(203, [203])],[(0,10),(1,11),(2,11),(3,12),(1,12),(2,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key50 : List Nat := [1025, 2049, 2050, 2052, 2056, 4097, 4098, 4100, 4112, 4128, 5120, 57, 1102]
theorem case50 : Sol key50 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(1102, [1102])],[(0,10),(0,11),(1,11),(2,11),(3,11),(0,12),(1,12),(2,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key51 : List Nat := [1025, 2049, 2050, 2052, 2056, 4097, 4098, 4100, 4112, 4128, 5120, 57, 1110]
theorem case51 : Sol key51 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(1110, [1110])],[(0,10),(0,11),(1,11),(2,11),(3,11),(0,12),(1,12),(2,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key52 : List Nat := [1025, 2049, 2050, 2052, 2056, 4097, 4098, 4100, 4112, 4128, 5120, 57, 199]
theorem case52 : Sol key52 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(199, [199])],[(0,10),(0,11),(1,11),(2,11),(3,11),(0,12),(1,12),(2,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key53 : List Nat := [1025, 2049, 2050, 2052, 2056, 4097, 4098, 4100, 4112, 4128, 5120, 57, 1226]
theorem case53 : Sol key53 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(1226, [1226])],[(0,10),(0,11),(1,11),(2,11),(3,11),(0,12),(1,12),(2,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key54 : List Nat := [1025, 2049, 2050, 2052, 2056, 4097, 4098, 4100, 4112, 4128, 5120, 57, 3280]
theorem case54 : Sol key54 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(3280, [3280])],[(0,10),(0,11),(1,11),(2,11),(3,11),(0,12),(1,12),(2,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key55 : List Nat := [1025, 2049, 2050, 2052, 2056, 4097, 4098, 4100, 4112, 4128, 5120, 57, 1234]
theorem case55 : Sol key55 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(1234, [1234])],[(0,10),(0,11),(1,11),(2,11),(3,11),(0,12),(1,12),(2,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key56 : List Nat := [1025, 2049, 2050, 2052, 2056, 4097, 4098, 4100, 4112, 4128, 5120, 57, 6592]
theorem case56 : Sol key56 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(6592, [6592])],[(0,10),(0,11),(1,11),(2,11),(3,11),(0,12),(1,12),(2,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key57 : List Nat := [1025, 2049, 2050, 2052, 2056, 4097, 4098, 4100, 4112, 4128, 5120, 57, 451]
theorem case57 : Sol key57 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(451, [451])],[(0,10),(0,11),(1,11),(2,11),(3,11),(0,12),(1,12),(2,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key58 : List Nat := [1025, 2049, 2050, 2052, 2056, 4097, 4098, 4100, 4112, 4128, 5120, 57, 4552]
theorem case58 : Sol key58 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(4552, [4552])],[(0,10),(0,11),(1,11),(2,11),(3,11),(0,12),(1,12),(2,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key59 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 5120, 120, 143]
theorem case59 : Sol key59 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(143, [143])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key60 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 5120, 120, 1166]
theorem case60 : Sol key60 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(1166, [1166])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key61 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 5120, 120, 151]
theorem case61 : Sol key61 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(151, [151])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key62 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 5120, 120, 1174]
theorem case62 : Sol key62 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(1174, [1174])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key63 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 5120, 120, 4489]
theorem case63 : Sol key63 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(4489, [4489])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key64 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 5120, 120, 398]
theorem case64 : Sol key64 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(398, [398])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key65 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 5120, 120, 1418]
theorem case65 : Sol key65 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(1418, [1418])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key66 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 5120, 120, 403]
theorem case66 : Sol key66 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(403, [403])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key67 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 5120, 120, 406]
theorem case67 : Sol key67 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(406, [406])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key68 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 5120, 120, 3472]
theorem case68 : Sol key68 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(3472, [3472])],[(0,10),(0,11),(1,11),(2,11),(3,11),(4,12),(1,12),(2,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key69 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 5120, 120, 1426]
theorem case69 : Sol key69 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(1426, [1426])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key70 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 5120, 120, 5000]
theorem case70 : Sol key70 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(5000, [5000])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key71 : List Nat := [1025, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 5120, 120, 914]
theorem case71 : Sol key71 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(914, [914])],[(0,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key72 : List Nat := [1025, 2050, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 4160, 5120, 120, 143]
theorem case72 : Sol key72 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(143, [143])],[(0,10),(1,11),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key73 : List Nat := [1025, 2050, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 4160, 5120, 120, 167]
theorem case73 : Sol key73 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(167, [167])],[(0,10),(1,11),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key74 : List Nat := [1025, 2050, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 4160, 5120, 120, 395]
theorem case74 : Sol key74 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(395, [395])],[(0,10),(1,11),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key75 : List Nat := [1025, 2050, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 4160, 5120, 120, 419]
theorem case75 : Sol key75 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(419, [419])],[(0,10),(1,11),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key76 : List Nat := [1025, 1026, 2049, 2052, 3072, 4097, 4098, 4104, 4112, 5120, 6144, 29, 2154]
theorem case76 : Sol key76 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(29, [29]),(2154, [2154])],[(1,10),(0,10),(0,11),(2,11),(10,11),(0,12),(1,12),(3,12),(4,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key77 : List Nat := [1025, 1026, 2049, 2052, 3072, 4097, 4098, 4104, 4112, 5120, 6144, 29, 227]
theorem case77 : Sol key77 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(29, [29]),(227, [227])],[(0,10),(1,10),(0,11),(2,11),(10,11),(0,12),(1,12),(3,12),(4,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key78 : List Nat := [1025, 1026, 2049, 2052, 3072, 4097, 4098, 4104, 4112, 5120, 6144, 29, 4324]
theorem case78 : Sol key78 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(29, [29]),(4324, [4324])],[(2,11),(0,11),(0,10),(1,10),(10,11),(0,12),(1,12),(3,12),(4,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key79 : List Nat := [1025, 1026, 2049, 2052, 3072, 4097, 4098, 4104, 4112, 5120, 6144, 29, 1256]
theorem case79 : Sol key79 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(29, [29]),(1256, [1256])],[(0,10),(1,10),(0,11),(2,11),(10,11),(0,12),(1,12),(3,12),(4,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key80 : List Nat := [1025, 1026, 2049, 2052, 3072, 4097, 4098, 4104, 4112, 5120, 6144, 29, 2280]
theorem case80 : Sol key80 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(29, [29]),(2280, [2280])],[(0,11),(0,10),(1,10),(2,11),(10,11),(0,12),(1,12),(3,12),(4,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key81 : List Nat := [1025, 1026, 2049, 2052, 3072, 4098, 4104, 4112, 4128, 5120, 6144, 60, 4293]
theorem case81 : Sol key81 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60, [60]),(4293, [4293])],[(0,10),(1,10),(0,11),(2,11),(10,11),(1,12),(3,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key82 : List Nat := [1025, 1026, 2049, 2052, 3072, 4098, 4104, 4112, 4128, 5120, 6144, 60, 2250]
theorem case82 : Sol key82 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60, [60]),(2250, [2250])],[(1,10),(0,10),(0,11),(2,11),(10,11),(1,12),(3,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key83 : List Nat := [1025, 1026, 2049, 2052, 3072, 4098, 4104, 4112, 4128, 5120, 6144, 60, 203]
theorem case83 : Sol key83 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60, [60]),(203, [203])],[(0,10),(1,10),(0,11),(2,11),(10,11),(1,12),(3,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key84 : List Nat := [1025, 1026, 2049, 2052, 3072, 4098, 4104, 4112, 4128, 5120, 6144, 60, 4548]
theorem case84 : Sol key84 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60, [60]),(4548, [4548])],[(2,11),(0,11),(0,10),(1,10),(10,11),(1,12),(3,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key85 : List Nat := [1025, 1026, 2049, 2052, 3072, 4098, 4104, 4112, 4128, 5120, 6144, 60, 2504]
theorem case85 : Sol key85 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60, [60]),(2504, [2504])],[(0,11),(0,10),(1,10),(2,11),(10,11),(3,12),(1,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key86 : List Nat := [1025, 1026, 2049, 2052, 3072, 4098, 4100, 4104, 4112, 4128, 5120, 2104, 79]
theorem case86 : Sol key86 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2104, [2104]),(79, [79])],[(0,10),(1,10),(0,11),(2,11),(10,11),(1,12),(2,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key87 : List Nat := [1025, 1026, 2049, 2052, 3072, 4098, 4100, 4104, 4112, 4128, 5120, 2104, 203]
theorem case87 : Sol key87 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2104, [2104]),(203, [203])],[(0,10),(1,10),(0,11),(2,11),(10,11),(1,12),(2,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key88 : List Nat := [1025, 1026, 2049, 2052, 3072, 4098, 4100, 4104, 4112, 4128, 5120, 2104, 1228]
theorem case88 : Sol key88 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2104, [2104]),(1228, [1228])],[(0,10),(1,10),(0,11),(2,11),(10,11),(2,12),(1,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key89 : List Nat := [1025, 1026, 2049, 2052, 3072, 4098, 4100, 4104, 4112, 4128, 5120, 2104, 205]
theorem case89 : Sol key89 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2104, [2104]),(205, [205])],[(0,10),(1,10),(0,11),(2,11),(10,11),(2,12),(1,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key90 : List Nat := [1025, 1026, 2049, 2052, 3072, 4098, 4100, 4104, 4112, 4128, 5120, 2104, 206]
theorem case90 : Sol key90 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2104, [2104]),(206, [206])],[(1,10),(0,10),(0,11),(2,11),(10,11),(1,12),(2,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key91 : List Nat := [1025, 1026, 2049, 2052, 3072, 4098, 4100, 4104, 4112, 4128, 5120, 2104, 6592]
theorem case91 : Sol key91 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2104, [2104]),(6592, [6592])],[(0,11),(0,10),(1,10),(2,11),(10,11),(1,12),(2,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key92 : List Nat := [1025, 1026, 2049, 2052, 3072, 4098, 4100, 4104, 4112, 4128, 5120, 2104, 1480]
theorem case92 : Sol key92 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2104, [2104]),(1480, [1480])],[(0,10),(1,10),(0,11),(2,11),(10,11),(3,12),(1,12),(2,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key93 : List Nat := [1025, 1026, 2052, 2056, 3072, 4097, 4100, 4112, 4128, 5120, 6144, 58, 2243]
theorem case93 : Sol key93 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(2243, [2243])],[(0,10),(1,10),(2,11),(3,11),(10,11),(0,12),(2,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key94 : List Nat := [1025, 1026, 2052, 2056, 3072, 4097, 4100, 4112, 4128, 5120, 6144, 58, 199]
theorem case94 : Sol key94 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(199, [199])],[(0,10),(1,10),(2,11),(3,11),(10,11),(0,12),(2,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key95 : List Nat := [1025, 1026, 2052, 2056, 3072, 4097, 4100, 4112, 4128, 5120, 6144, 58, 2257]
theorem case95 : Sol key95 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(2257, [2257])],[(0,10),(1,10),(2,11),(3,11),(10,11),(0,12),(2,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key96 : List Nat := [1025, 1026, 2052, 2056, 3072, 4097, 4100, 4112, 4128, 5120, 6144, 58, 4546]
theorem case96 : Sol key96 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(4546, [4546])],[(1,10),(0,10),(3,11),(2,11),(10,11),(0,12),(2,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key97 : List Nat := [1025, 1026, 2052, 2056, 3072, 4097, 4100, 4112, 4128, 5120, 6144, 58, 1488]
theorem case97 : Sol key97 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(1488, [1488])],[(0,10),(1,10),(3,11),(2,11),(10,11),(4,12),(0,12),(2,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key98 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 5120, 6144, 1080, 79]
theorem case98 : Sol key98 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(79, [79])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key99 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 5120, 6144, 1080, 87]
theorem case99 : Sol key99 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(87, [87])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key100 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 5120, 6144, 1080, 4297]
theorem case100 : Sol key100 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(4297, [4297])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key101 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 5120, 6144, 1080, 206]
theorem case101 : Sol key101 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(206, [206])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key102 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 5120, 6144, 1080, 213]
theorem case102 : Sol key102 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(213, [213])],[(0,10),(1,10),(0,11),(2,11),(3,11),(2,12),(1,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key103 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 5120, 6144, 1080, 2258]
theorem case103 : Sol key103 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(2258, [2258])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key104 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 5120, 6144, 1080, 211]
theorem case104 : Sol key104 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(211, [211])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key105 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 5120, 6144, 1080, 214]
theorem case105 : Sol key105 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(214, [214])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key106 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 5120, 6144, 1080, 3520]
theorem case106 : Sol key106 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(3520, [3520])],[(0,10),(1,10),(0,11),(2,11),(3,11),(10,12),(1,12),(2,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key107 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 5120, 6144, 1080, 1476]
theorem case107 : Sol key107 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(1476, [1476])],[(0,10),(1,10),(0,11),(2,11),(3,11),(2,12),(1,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key108 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 5120, 6144, 1080, 4552]
theorem case108 : Sol key108 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(4552, [4552])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key109 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 6144, 120, 143]
theorem case109 : Sol key109 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(143, [143])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key110 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 6144, 120, 151]
theorem case110 : Sol key110 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(151, [151])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key111 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 6144, 120, 5512]
theorem case111 : Sol key111 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(5512, [5512])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key112 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 6144, 120, 4489]
theorem case112 : Sol key112 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(4489, [4489])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key113 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 6144, 120, 398]
theorem case113 : Sol key113 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(398, [398])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key114 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 6144, 120, 3472]
theorem case114 : Sol key114 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(3472, [3472])],[(0,10),(1,10),(0,11),(2,11),(3,11),(4,12),(1,12),(2,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key115 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 6144, 120, 1428]
theorem case115 : Sol key115 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(1428, [1428])],[(0,10),(1,10),(0,11),(2,11),(3,11),(2,12),(1,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key116 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 6144, 120, 405]
theorem case116 : Sol key116 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(405, [405])],[(0,10),(1,10),(0,11),(2,11),(3,11),(2,12),(1,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key117 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 6144, 120, 2450]
theorem case117 : Sol key117 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(2450, [2450])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key118 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 6144, 120, 403]
theorem case118 : Sol key118 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(403, [403])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key119 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 6144, 120, 406]
theorem case119 : Sol key119 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(406, [406])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key120 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 6144, 120, 5000]
theorem case120 : Sol key120 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(5000, [5000])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key121 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 6144, 120, 2960]
theorem case121 : Sol key121 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(2960, [2960])],[(0,10),(1,10),(0,11),(2,11),(3,11),(4,12),(1,12),(2,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key122 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4112, 4128, 4160, 6144, 120, 916]
theorem case122 : Sol key122 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(916, [916])],[(0,10),(1,10),(0,11),(2,11),(3,11),(2,12),(1,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key123 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 4160, 2160, 405]
theorem case123 : Sol key123 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2160, [2160]),(405, [405])],[(0,10),(1,10),(0,11),(2,11),(3,11),(2,12),(1,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key124 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 5120, 6144, 1080, 205]
theorem case124 : Sol key124 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(205, [205])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key125 : List Nat := [1025, 1026, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 5120, 6144, 1080, 229]
theorem case125 : Sol key125 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(229, [229])],[(0,10),(1,10),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key126 : List Nat := [1025, 1026, 2052, 2056, 3072, 4097, 4100, 4104, 4112, 4128, 5120, 2098, 79]
theorem case126 : Sol key126 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2098, [2098]),(79, [79])],[(0,10),(1,10),(2,11),(3,11),(10,11),(0,12),(2,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key127 : List Nat := [1025, 1026, 2052, 2056, 3072, 4097, 4100, 4104, 4112, 4128, 5120, 2098, 1116]
theorem case127 : Sol key127 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2098, [2098]),(1116, [1116])],[(0,10),(1,10),(2,11),(3,11),(10,11),(2,12),(0,12),(3,12),(4,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))
def keysR00032N96 := [key32,key33,key34,key35,key36,key37,key38,key39,key40,key41,key42,key43,key44,key45,key46,key47,key48,key49,key50,key51,key52,key53,key54,key55,key56,key57,key58,key59,key60,key61,key62,key63,key64,key65,key66,key67,key68,key69,key70,key71,key72,key73,key74,key75,key76,key77,key78,key79,key80,key81,key82,key83,key84,key85,key86,key87,key88,key89,key90,key91,key92,key93,key94,key95,key96,key97,key98,key99,key100,key101,key102,key103,key104,key105,key106,key107,key108,key109,key110,key111,key112,key113,key114,key115,key116,key117,key118,key119,key120,key121,key122,key123,key124,key125,key126,key127]
theorem checkedR00032N96 : ∀ k ∈ keysR00032N96, Sol k :=
  cons_solved case32 <| cons_solved case33 <| cons_solved case34 <| cons_solved case35 <| cons_solved case36 <| cons_solved case37 <| cons_solved case38 <| cons_solved case39 <| cons_solved case40 <| cons_solved case41 <| cons_solved case42 <| cons_solved case43 <| cons_solved case44 <| cons_solved case45 <| cons_solved case46 <| cons_solved case47 <| cons_solved case48 <| cons_solved case49 <| cons_solved case50 <| cons_solved case51 <| cons_solved case52 <| cons_solved case53 <| cons_solved case54 <| cons_solved case55 <| cons_solved case56 <| cons_solved case57 <| cons_solved case58 <| cons_solved case59 <| cons_solved case60 <| cons_solved case61 <| cons_solved case62 <| cons_solved case63 <| cons_solved case64 <| cons_solved case65 <| cons_solved case66 <| cons_solved case67 <| cons_solved case68 <| cons_solved case69 <| cons_solved case70 <| cons_solved case71 <| cons_solved case72 <| cons_solved case73 <| cons_solved case74 <| cons_solved case75 <| cons_solved case76 <| cons_solved case77 <| cons_solved case78 <| cons_solved case79 <| cons_solved case80 <| cons_solved case81 <| cons_solved case82 <| cons_solved case83 <| cons_solved case84 <| cons_solved case85 <| cons_solved case86 <| cons_solved case87 <| cons_solved case88 <| cons_solved case89 <| cons_solved case90 <| cons_solved case91 <| cons_solved case92 <| cons_solved case93 <| cons_solved case94 <| cons_solved case95 <| cons_solved case96 <| cons_solved case97 <| cons_solved case98 <| cons_solved case99 <| cons_solved case100 <| cons_solved case101 <| cons_solved case102 <| cons_solved case103 <| cons_solved case104 <| cons_solved case105 <| cons_solved case106 <| cons_solved case107 <| cons_solved case108 <| cons_solved case109 <| cons_solved case110 <| cons_solved case111 <| cons_solved case112 <| cons_solved case113 <| cons_solved case114 <| cons_solved case115 <| cons_solved case116 <| cons_solved case117 <| cons_solved case118 <| cons_solved case119 <| cons_solved case120 <| cons_solved case121 <| cons_solved case122 <| cons_solved case123 <| cons_solved case124 <| cons_solved case125 <| cons_solved case126 <| cons_solved case127 <| by simp
end EFLM30Mixed
