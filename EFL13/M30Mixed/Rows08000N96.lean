module
public import EFL13.Quick.PlanQuick
public import EFL13.M30Mixed.Plan
@[expose] public section
namespace EFLM30Mixed
open Finset EFL13Geometry EFLThreeFivesM25 EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def key8000 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4097, 4100, 4128, 4352, 57, 1872]
theorem case8000 : Sol key8000 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(1872, [1872])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(0,12),(2,12),(5,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8001 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4097, 4100, 4128, 4352, 57, 1729]
theorem case8001 : Sol key8001 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(1729, [1729])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(0,12),(2,12),(5,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8002 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4100, 4112, 4128, 4160, 360, 1936]
theorem case8002 : Sol key8002 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(360, [360]),(1936, [1936])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(2,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8003 : List Nat := [257, 514, 1028, 1032, 2052, 2056, 2064, 4097, 4098, 4100, 6144, 788, 47]
theorem case8003 : Sol key8003 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(788, [788]),(47, [47])],[(0,8),(1,9),(2,10),(3,10),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8004 : List Nat := [257, 514, 1028, 1032, 2052, 2056, 2064, 4097, 4098, 4100, 6144, 788, 3107]
theorem case8004 : Sol key8004 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(788, [788]),(3107, [3107])],[(0,8),(1,9),(2,10),(3,10),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8005 : List Nat := [257, 514, 1028, 1032, 2052, 2056, 2064, 4097, 4098, 4100, 6144, 788, 1075]
theorem case8005 : Sol key8005 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(788, [788]),(1075, [1075])],[(0,8),(1,9),(2,10),(3,10),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8006 : List Nat := [257, 514, 1028, 1032, 2052, 2056, 2064, 4097, 4098, 4100, 6144, 788, 103]
theorem case8006 : Sol key8006 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(788, [788]),(103, [103])],[(0,8),(1,9),(2,10),(3,10),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8007 : List Nat := [257, 514, 1028, 1032, 2052, 2056, 2064, 4097, 4098, 4100, 6144, 788, 4216]
theorem case8007 : Sol key8007 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(788, [788]),(4216, [4216])],[(0,8),(1,9),(2,10),(3,10),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8008 : List Nat := [257, 514, 1028, 1032, 2052, 2056, 2064, 4097, 4098, 4100, 6144, 788, 5232]
theorem case8008 : Sol key8008 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(788, [788]),(5232, [5232])],[(0,8),(1,9),(2,10),(3,10),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8009 : List Nat := [257, 514, 1028, 1032, 2052, 2056, 2064, 4097, 4098, 4100, 6144, 788, 236]
theorem case8009 : Sol key8009 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(788, [788]),(236, [236])],[(0,8),(1,9),(2,10),(3,10),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8010 : List Nat := [257, 514, 1028, 1032, 2052, 2056, 2064, 4097, 4098, 4100, 6144, 788, 4336]
theorem case8010 : Sol key8010 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(788, [788]),(4336, [4336])],[(0,8),(1,9),(2,10),(3,10),(2,11),(3,11),(4,11),(0,12),(1,12),(2,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8011 : List Nat := [129, 258, 516, 1032, 2049, 2064, 2176, 4098, 4100, 4104, 6144, 1808, 3110]
theorem case8011 : Sol key8011 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1808, [1808]),(3110, [3110])],[(0,7),(1,8),(2,9),(3,10),(0,11),(4,11),(7,11),(1,12),(2,12),(3,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8012 : List Nat := [129, 258, 516, 1032, 2049, 2064, 2176, 4098, 4100, 4104, 6144, 1808, 1063]
theorem case8012 : Sol key8012 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1808, [1808]),(1063, [1063])],[(0,7),(1,8),(2,9),(3,10),(0,11),(4,11),(7,11),(1,12),(2,12),(3,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8013 : List Nat := [129, 258, 516, 1032, 2049, 2064, 2176, 4098, 4100, 4104, 6144, 1808, 55]
theorem case8013 : Sol key8013 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1808, [1808]),(55, [55])],[(0,7),(1,8),(2,9),(3,10),(0,11),(4,11),(7,11),(1,12),(2,12),(3,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8014 : List Nat := [129, 258, 516, 1032, 2049, 2064, 2176, 4098, 4100, 4104, 6144, 1808, 2658]
theorem case8014 : Sol key8014 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1808, [1808]),(2658, [2658])],[(0,7),(1,8),(2,9),(3,10),(0,11),(4,11),(7,11),(1,12),(2,12),(3,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8015 : List Nat := [129, 258, 516, 1032, 2049, 2064, 2176, 4098, 4100, 4104, 6144, 1808, 611]
theorem case8015 : Sol key8015 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1808, [1808]),(611, [611])],[(0,7),(1,8),(2,9),(3,10),(0,11),(4,11),(7,11),(1,12),(2,12),(3,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8016 : List Nat := [129, 258, 516, 1032, 2049, 2064, 2176, 4098, 4100, 4104, 6144, 1808, 118]
theorem case8016 : Sol key8016 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1808, [1808]),(118, [118])],[(0,7),(1,8),(2,9),(3,10),(0,11),(4,11),(7,11),(1,12),(2,12),(3,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8017 : List Nat := [129, 258, 516, 1032, 2049, 2050, 2052, 4104, 4112, 4224, 5120, 2832, 4643]
theorem case8017 : Sol key8017 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2832, [2832]),(4643, [4643])],[(0,7),(1,8),(2,9),(3,10),(0,11),(1,11),(2,11),(3,12),(4,12),(7,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8018 : List Nat := [129, 258, 516, 1032, 2049, 2050, 2052, 4104, 4112, 4224, 5120, 2832, 738]
theorem case8018 : Sol key8018 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2832, [2832]),(738, [738])],[(0,7),(1,8),(2,9),(3,10),(0,11),(1,11),(2,11),(3,12),(4,12),(7,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8019 : List Nat := [129, 258, 516, 1032, 2049, 2050, 2052, 4104, 4112, 4224, 5120, 2832, 115]
theorem case8019 : Sol key8019 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2832, [2832]),(115, [115])],[(0,7),(1,8),(2,9),(3,10),(0,11),(1,11),(2,11),(3,12),(4,12),(7,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8020 : List Nat := [129, 258, 516, 1032, 2049, 2050, 2052, 4104, 4112, 4224, 5120, 2832, 242]
theorem case8020 : Sol key8020 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2832, [2832]),(242, [242])],[(0,7),(1,8),(2,9),(3,10),(0,11),(1,11),(2,11),(3,12),(4,12),(7,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8021 : List Nat := [129, 258, 516, 1032, 2049, 2050, 2064, 4100, 4104, 4608, 6144, 1424, 31]
theorem case8021 : Sol key8021 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1424, [1424]),(31, [31])],[(0,7),(1,8),(2,9),(3,10),(0,11),(1,11),(4,11),(2,12),(3,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8022 : List Nat := [129, 258, 516, 1032, 2049, 2050, 2064, 4100, 4104, 4608, 6144, 1424, 1063]
theorem case8022 : Sol key8022 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1424, [1424]),(1063, [1063])],[(0,7),(1,8),(2,9),(3,10),(0,11),(1,11),(4,11),(2,12),(3,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8023 : List Nat := [129, 258, 516, 1032, 2049, 2050, 2064, 4100, 4104, 4608, 6144, 1424, 59]
theorem case8023 : Sol key8023 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1424, [1424]),(59, [59])],[(0,7),(1,8),(2,9),(3,10),(0,11),(1,11),(4,11),(2,12),(3,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8024 : List Nat := [129, 258, 516, 1032, 2049, 2050, 2064, 4100, 4104, 4608, 6144, 1424, 55]
theorem case8024 : Sol key8024 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1424, [1424]),(55, [55])],[(0,7),(1,8),(2,9),(3,10),(0,11),(1,11),(4,11),(2,12),(3,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8025 : List Nat := [129, 258, 516, 1032, 2049, 2050, 2064, 4100, 4104, 4608, 6144, 1424, 3172]
theorem case8025 : Sol key8025 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1424, [1424]),(3172, [3172])],[(0,7),(1,8),(2,9),(3,10),(0,11),(1,11),(4,11),(2,12),(3,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8026 : List Nat := [129, 258, 516, 1032, 2049, 2050, 2064, 4100, 4104, 4608, 6144, 1424, 124]
theorem case8026 : Sol key8026 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1424, [1424]),(124, [124])],[(0,7),(1,8),(2,9),(3,10),(0,11),(1,11),(4,11),(2,12),(3,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8027 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4098, 4100, 4112, 4128, 298, 1760]
theorem case8027 : Sol key8027 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(298, [298]),(1760, [1760])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(1,12),(2,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8028 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4098, 4100, 4104, 4128, 306, 737]
theorem case8028 : Sol key8028 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(306, [306]),(737, [737])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(1,12),(2,12),(3,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8029 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4098, 4100, 4112, 4128, 298, 3396]
theorem case8029 : Sol key8029 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(298, [298]),(3396, [3396])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(1,12),(2,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8030 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4098, 4100, 4112, 4128, 298, 3296]
theorem case8030 : Sol key8030 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(298, [298]),(3296, [3296])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(1,12),(2,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8031 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4100, 4104, 4128, 4608, 432, 5314]
theorem case8031 : Sol key8031 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(432, [432]),(5314, [5314])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(2,12),(3,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8032 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4098, 4100, 4352, 58, 5712]
theorem case8032 : Sol key8032 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(5712, [5712])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(1,12),(2,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8033 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4098, 4100, 4352, 58, 1236]
theorem case8033 : Sol key8033 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58, [58]),(1236, [1236])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(1,12),(2,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8034 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4100, 4160, 4352, 120, 3776]
theorem case8034 : Sol key8034 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(3776, [3776])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(2,12),(6,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8035 : List Nat := [129, 258, 516, 1032, 1040, 2049, 2050, 2052, 4224, 4352, 4608, 6168, 5155]
theorem case8035 : Sol key8035 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6168, [6168]),(5155, [5155])],[(0,7),(1,8),(2,9),(3,10),(4,10),(0,11),(1,11),(2,11),(7,12),(8,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8036 : List Nat := [129, 258, 516, 1032, 1040, 2049, 2050, 2052, 4224, 4352, 4608, 6168, 4195]
theorem case8036 : Sol key8036 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6168, [6168]),(4195, [4195])],[(0,7),(1,8),(2,9),(3,10),(4,10),(0,11),(1,11),(2,11),(7,12),(8,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8037 : List Nat := [129, 258, 516, 1032, 1040, 2049, 2050, 2176, 4100, 4352, 4608, 6168, 47]
theorem case8037 : Sol key8037 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6168, [6168]),(47, [47])],[(0,7),(1,8),(2,9),(3,10),(4,10),(0,11),(1,11),(7,11),(2,12),(8,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8038 : List Nat := [129, 258, 516, 1032, 1040, 2049, 2050, 2176, 4100, 4352, 4608, 6168, 109]
theorem case8038 : Sol key8038 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6168, [6168]),(109, [109])],[(0,7),(1,8),(2,9),(3,10),(4,10),(0,11),(1,11),(7,11),(2,12),(8,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8039 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4098, 4100, 4112, 4128, 298, 601]
theorem case8039 : Sol key8039 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(298, [298]),(601, [601])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(1,12),(2,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8040 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4098, 4100, 4112, 4128, 298, 737]
theorem case8040 : Sol key8040 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(298, [298]),(737, [737])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(1,12),(2,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8041 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4100, 4112, 4128, 4160, 360, 665]
theorem case8041 : Sol key8041 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(360, [360]),(665, [665])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(2,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8042 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4098, 4112, 4128, 4352, 46, 737]
theorem case8042 : Sol key8042 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(46, [46]),(737, [737])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(1,12),(4,12),(5,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8043 : List Nat := [257, 514, 1028, 1032, 2049, 2052, 2064, 4098, 4112, 4128, 4608, 2344, 1137]
theorem case8043 : Sol key8043 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2344, [2344]),(1137, [1137])],[(0,8),(1,9),(2,10),(3,10),(0,11),(2,11),(4,11),(1,12),(4,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8044 : List Nat := [257, 514, 1028, 1032, 2049, 2052, 2064, 4098, 4112, 4128, 4608, 2344, 1249]
theorem case8044 : Sol key8044 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2344, [2344]),(1249, [1249])],[(0,8),(1,9),(2,10),(3,10),(0,11),(2,11),(4,11),(1,12),(4,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8045 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4097, 4098, 4112, 4352, 15, 7204]
theorem case8045 : Sol key8045 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(15, [15]),(7204, [7204])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(0,12),(1,12),(4,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8046 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4097, 4098, 4112, 4352, 15, 3364]
theorem case8046 : Sol key8046 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(15, [15]),(3364, [3364])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(0,12),(1,12),(4,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8047 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4097, 4098, 4100, 4352, 27, 7712]
theorem case8047 : Sol key8047 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(7712, [7712])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(0,12),(1,12),(2,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8048 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4097, 4098, 4100, 4352, 27, 3872]
theorem case8048 : Sol key8048 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(3872, [3872])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(0,12),(1,12),(2,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8049 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4097, 4098, 4100, 4352, 27, 872]
theorem case8049 : Sol key8049 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(872, [872])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(0,12),(1,12),(2,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8050 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4097, 4100, 4128, 4352, 57, 2888]
theorem case8050 : Sol key8050 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(2888, [2888])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(0,12),(2,12),(5,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8051 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4100, 4112, 4128, 4160, 360, 1585]
theorem case8051 : Sol key8051 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(360, [360]),(1585, [1585])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(2,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8052 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4100, 4112, 4128, 4160, 360, 1697]
theorem case8052 : Sol key8052 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(360, [360]),(1697, [1697])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(2,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8053 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4098, 4100, 4112, 4128, 298, 1872]
theorem case8053 : Sol key8053 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(298, [298]),(1872, [1872])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(1,12),(2,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8054 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4098, 4100, 4112, 4128, 298, 976]
theorem case8054 : Sol key8054 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(298, [298]),(976, [976])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(1,12),(2,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8055 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4100, 4104, 4128, 4608, 432, 107]
theorem case8055 : Sol key8055 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(432, [432]),(107, [107])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(2,12),(3,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8056 : List Nat := [257, 514, 516, 1026, 1032, 2049, 2064, 4098, 4112, 4128, 4352, 46, 1109]
theorem case8056 : Sol key8056 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(46, [46]),(1109, [1109])],[(0,8),(1,9),(2,9),(1,10),(3,10),(0,11),(4,11),(1,12),(4,12),(5,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8057 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4100, 4104, 4128, 4608, 432, 4179]
theorem case8057 : Sol key8057 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(432, [432]),(4179, [4179])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(2,12),(3,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8058 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4100, 4104, 4128, 4608, 432, 91]
theorem case8058 : Sol key8058 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(432, [432]),(91, [91])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(2,12),(3,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8059 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4097, 4100, 4224, 4608, 281, 5170]
theorem case8059 : Sol key8059 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(281, [281]),(5170, [5170])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(0,12),(2,12),(7,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8060 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4097, 4100, 4224, 4608, 281, 1202]
theorem case8060 : Sol key8060 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(281, [281]),(1202, [1202])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(0,12),(2,12),(7,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8061 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 31]
theorem case8061 : Sol key8061 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(31, [31])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8062 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 285]
theorem case8062 : Sol key8062 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(285, [285])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8063 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 1174]
theorem case8063 : Sol key8063 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(1174, [1174])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8064 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 158]
theorem case8064 : Sol key8064 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(158, [158])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8065 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 55]
theorem case8065 : Sol key8065 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(55, [55])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8066 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 4139]
theorem case8066 : Sol key8066 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(4139, [4139])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8067 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 309]
theorem case8067 : Sol key8067 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(309, [309])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8068 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 1332]
theorem case8068 : Sol key8068 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(1332, [1332])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8069 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 301]
theorem case8069 : Sol key8069 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(301, [301])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8070 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 313]
theorem case8070 : Sol key8070 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(313, [313])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8071 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 316]
theorem case8071 : Sol key8071 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(316, [316])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8072 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 1190]
theorem case8072 : Sol key8072 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(1190, [1190])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8073 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 1202]
theorem case8073 : Sol key8073 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(1202, [1202])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8074 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 182]
theorem case8074 : Sol key8074 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(182, [182])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8075 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 1204]
theorem case8075 : Sol key8075 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(1204, [1204])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8076 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 174]
theorem case8076 : Sol key8076 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(174, [174])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8077 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 186]
theorem case8077 : Sol key8077 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(186, [186])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8078 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 188]
theorem case8078 : Sol key8078 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(188, [188])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8079 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 4195]
theorem case8079 : Sol key8079 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(4195, [4195])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8080 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 5218]
theorem case8080 : Sol key8080 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(5218, [5218])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8081 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 2149]
theorem case8081 : Sol key8081 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(2149, [2149])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8082 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 3172]
theorem case8082 : Sol key8082 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(3172, [3172])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8083 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 4201]
theorem case8083 : Sol key8083 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(4201, [4201])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8084 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 4202]
theorem case8084 : Sol key8084 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(4202, [4202])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8085 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 369]
theorem case8085 : Sol key8085 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(369, [369])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8086 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 1392]
theorem case8086 : Sol key8086 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(1392, [1392])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8087 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 372]
theorem case8087 : Sol key8087 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(372, [372])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8088 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 364]
theorem case8088 : Sol key8088 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(364, [364])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8089 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 376]
theorem case8089 : Sol key8089 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(376, [376])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8090 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 230]
theorem case8090 : Sol key8090 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(230, [230])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8091 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 242]
theorem case8091 : Sol key8091 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(242, [242])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8092 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 1264]
theorem case8092 : Sol key8092 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(1264, [1264])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8093 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 244]
theorem case8093 : Sol key8093 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(244, [244])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8094 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 236]
theorem case8094 : Sol key8094 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(236, [236])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8095 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2056, 2064, 4100, 4112, 4608, 6528, 248]
theorem case8095 : Sol key8095 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6528, [6528]),(248, [248])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(3,11),(4,11),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))
def keysR08000N96 := [key8000,key8001,key8002,key8003,key8004,key8005,key8006,key8007,key8008,key8009,key8010,key8011,key8012,key8013,key8014,key8015,key8016,key8017,key8018,key8019,key8020,key8021,key8022,key8023,key8024,key8025,key8026,key8027,key8028,key8029,key8030,key8031,key8032,key8033,key8034,key8035,key8036,key8037,key8038,key8039,key8040,key8041,key8042,key8043,key8044,key8045,key8046,key8047,key8048,key8049,key8050,key8051,key8052,key8053,key8054,key8055,key8056,key8057,key8058,key8059,key8060,key8061,key8062,key8063,key8064,key8065,key8066,key8067,key8068,key8069,key8070,key8071,key8072,key8073,key8074,key8075,key8076,key8077,key8078,key8079,key8080,key8081,key8082,key8083,key8084,key8085,key8086,key8087,key8088,key8089,key8090,key8091,key8092,key8093,key8094,key8095]
theorem checkedR08000N96 : ∀ k ∈ keysR08000N96, Sol k :=
  cons_solved case8000 <| cons_solved case8001 <| cons_solved case8002 <| cons_solved case8003 <| cons_solved case8004 <| cons_solved case8005 <| cons_solved case8006 <| cons_solved case8007 <| cons_solved case8008 <| cons_solved case8009 <| cons_solved case8010 <| cons_solved case8011 <| cons_solved case8012 <| cons_solved case8013 <| cons_solved case8014 <| cons_solved case8015 <| cons_solved case8016 <| cons_solved case8017 <| cons_solved case8018 <| cons_solved case8019 <| cons_solved case8020 <| cons_solved case8021 <| cons_solved case8022 <| cons_solved case8023 <| cons_solved case8024 <| cons_solved case8025 <| cons_solved case8026 <| cons_solved case8027 <| cons_solved case8028 <| cons_solved case8029 <| cons_solved case8030 <| cons_solved case8031 <| cons_solved case8032 <| cons_solved case8033 <| cons_solved case8034 <| cons_solved case8035 <| cons_solved case8036 <| cons_solved case8037 <| cons_solved case8038 <| cons_solved case8039 <| cons_solved case8040 <| cons_solved case8041 <| cons_solved case8042 <| cons_solved case8043 <| cons_solved case8044 <| cons_solved case8045 <| cons_solved case8046 <| cons_solved case8047 <| cons_solved case8048 <| cons_solved case8049 <| cons_solved case8050 <| cons_solved case8051 <| cons_solved case8052 <| cons_solved case8053 <| cons_solved case8054 <| cons_solved case8055 <| cons_solved case8056 <| cons_solved case8057 <| cons_solved case8058 <| cons_solved case8059 <| cons_solved case8060 <| cons_solved case8061 <| cons_solved case8062 <| cons_solved case8063 <| cons_solved case8064 <| cons_solved case8065 <| cons_solved case8066 <| cons_solved case8067 <| cons_solved case8068 <| cons_solved case8069 <| cons_solved case8070 <| cons_solved case8071 <| cons_solved case8072 <| cons_solved case8073 <| cons_solved case8074 <| cons_solved case8075 <| cons_solved case8076 <| cons_solved case8077 <| cons_solved case8078 <| cons_solved case8079 <| cons_solved case8080 <| cons_solved case8081 <| cons_solved case8082 <| cons_solved case8083 <| cons_solved case8084 <| cons_solved case8085 <| cons_solved case8086 <| cons_solved case8087 <| cons_solved case8088 <| cons_solved case8089 <| cons_solved case8090 <| cons_solved case8091 <| cons_solved case8092 <| cons_solved case8093 <| cons_solved case8094 <| cons_solved case8095 <| by simp
end EFLM30Mixed
