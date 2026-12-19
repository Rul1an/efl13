module
public import EFL13.Quick.PlanQuick
public import EFL13.M30Mixed.Plan
@[expose] public section
namespace EFLM30Mixed
open Finset EFL13Geometry EFLThreeFivesM25 EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def key2048 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4104, 4112, 4160, 612, 391]
theorem case2048 : Sol key2048 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(612, [612]),(391, [391])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2049 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4104, 4112, 4160, 612, 397]
theorem case2049 : Sol key2049 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(612, [612]),(397, [397])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2050 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4104, 4112, 4160, 612, 398]
theorem case2050 : Sol key2050 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(612, [612]),(398, [398])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2051 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4104, 4112, 4160, 612, 412]
theorem case2051 : Sol key2051 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(612, [612]),(412, [412])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2052 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4104, 4112, 4160, 612, 5536]
theorem case2052 : Sol key2052 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(612, [612]),(5536, [5536])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2053 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4104, 4112, 4160, 612, 1441]
theorem case2053 : Sol key2053 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(612, [612]),(1441, [1441])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2054 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4104, 4112, 4160, 612, 4514]
theorem case2054 : Sol key2054 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(612, [612]),(4514, [4514])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2055 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4104, 4112, 4160, 612, 419]
theorem case2055 : Sol key2055 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(612, [612]),(419, [419])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2056 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4104, 4112, 4160, 612, 1448]
theorem case2056 : Sol key2056 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(612, [612]),(1448, [1448])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2057 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4104, 4112, 4160, 612, 425]
theorem case2057 : Sol key2057 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(612, [612]),(425, [425])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2058 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4104, 4112, 4160, 612, 426]
theorem case2058 : Sol key2058 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(612, [612]),(426, [426])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2059 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4104, 4112, 4160, 612, 440]
theorem case2059 : Sol key2059 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(612, [612]),(440, [440])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2060 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4104, 4112, 4160, 612, 3520]
theorem case2060 : Sol key2060 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(612, [612]),(3520, [3520])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2061 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4104, 4112, 4160, 612, 2497]
theorem case2061 : Sol key2061 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(612, [612]),(2497, [2497])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2062 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4104, 4112, 4160, 612, 451]
theorem case2062 : Sol key2062 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(612, [612]),(451, [451])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2063 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4104, 4112, 4160, 612, 1480]
theorem case2063 : Sol key2063 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(612, [612]),(1480, [1480])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2064 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4104, 4112, 4160, 612, 457]
theorem case2064 : Sol key2064 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(612, [612]),(457, [457])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2065 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4104, 4112, 4160, 612, 458]
theorem case2065 : Sol key2065 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(612, [612]),(458, [458])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2066 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4104, 4112, 4160, 612, 472]
theorem case2066 : Sol key2066 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(612, [612]),(472, [472])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(3,12),(4,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2067 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 31]
theorem case2067 : Sol key2067 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(31, [31])],[(0,9),(1,10),(2,10),(3,11),(4,11),(0,12),(1,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2068 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 2087]
theorem case2068 : Sol key2068 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(2087, [2087])],[(0,9),(1,10),(2,10),(3,11),(4,11),(0,12),(1,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2069 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 47]
theorem case2069 : Sol key2069 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(47, [47])],[(0,9),(1,10),(2,10),(3,11),(4,11),(0,12),(1,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2070 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 2630]
theorem case2070 : Sol key2070 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(2630, [2630])],[(0,9),(1,10),(2,10),(3,11),(4,11),(1,12),(0,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2071 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 590]
theorem case2071 : Sol key2071 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(590, [590])],[(0,9),(1,10),(2,10),(3,11),(4,11),(1,12),(0,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2072 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 87]
theorem case2072 : Sol key2072 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(87, [87])],[(0,9),(1,10),(2,10),(3,11),(4,11),(0,12),(1,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2073 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 91]
theorem case2073 : Sol key2073 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(91, [91])],[(0,9),(1,10),(2,10),(3,11),(4,11),(0,12),(1,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2074 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 94]
theorem case2074 : Sol key2074 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(94, [94])],[(0,9),(1,10),(2,10),(3,11),(4,11),(1,12),(0,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2075 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 2147]
theorem case2075 : Sol key2075 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(2147, [2147])],[(0,9),(1,10),(2,10),(3,11),(4,11),(0,12),(1,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2076 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 2150]
theorem case2076 : Sol key2076 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(2150, [2150])],[(0,9),(1,10),(2,10),(3,11),(4,11),(1,12),(0,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2077 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 103]
theorem case2077 : Sol key2077 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(103, [103])],[(0,9),(1,10),(2,10),(3,11),(4,11),(0,12),(1,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2078 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 107]
theorem case2078 : Sol key2078 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(107, [107])],[(0,9),(1,10),(2,10),(3,11),(4,11),(0,12),(1,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2079 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 110]
theorem case2079 : Sol key2079 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(110, [110])],[(0,9),(1,10),(2,10),(3,11),(4,11),(1,12),(0,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2080 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 3265]
theorem case2080 : Sol key2080 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(3265, [3265])],[(0,9),(1,10),(2,10),(3,11),(4,11),(0,12),(1,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2081 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 1225]
theorem case2081 : Sol key2081 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(1225, [1225])],[(0,9),(1,10),(2,10),(3,11),(4,11),(0,12),(1,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2082 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 6848]
theorem case2082 : Sol key2082 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(6848, [6848])],[(0,9),(1,10),(2,10),(3,11),(4,11),(0,12),(1,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2083 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 710]
theorem case2083 : Sol key2083 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(710, [710])],[(0,9),(1,10),(2,10),(3,11),(4,11),(1,12),(0,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2084 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 714]
theorem case2084 : Sol key2084 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(714, [714])],[(0,9),(1,10),(2,10),(3,11),(4,11),(1,12),(0,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2085 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 211]
theorem case2085 : Sol key2085 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(211, [211])],[(0,9),(1,10),(2,10),(3,11),(4,11),(0,12),(1,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2086 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 214]
theorem case2086 : Sol key2086 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(214, [214])],[(0,9),(1,10),(2,10),(3,11),(4,11),(1,12),(0,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2087 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 218]
theorem case2087 : Sol key2087 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(218, [218])],[(0,9),(1,10),(2,10),(3,11),(4,11),(1,12),(0,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2088 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 2274]
theorem case2088 : Sol key2088 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(2274, [2274])],[(0,9),(1,10),(2,10),(3,11),(4,11),(1,12),(0,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2089 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 227]
theorem case2089 : Sol key2089 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(227, [227])],[(0,9),(1,10),(2,10),(3,11),(4,11),(0,12),(1,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2090 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 230]
theorem case2090 : Sol key2090 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(230, [230])],[(0,9),(1,10),(2,10),(3,11),(4,11),(1,12),(0,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2091 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 234]
theorem case2091 : Sol key2091 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(234, [234])],[(0,9),(1,10),(2,10),(3,11),(4,11),(1,12),(0,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2092 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 1473]
theorem case2092 : Sol key2092 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(1473, [1473])],[(0,9),(1,10),(2,10),(3,11),(4,11),(0,12),(1,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2093 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 1480]
theorem case2093 : Sol key2093 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(1480, [1480])],[(0,9),(1,10),(2,10),(3,11),(4,11),(3,12),(0,12),(1,12),(2,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2094 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 5056]
theorem case2094 : Sol key2094 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(5056, [5056])],[(0,9),(1,10),(2,10),(3,11),(4,11),(0,12),(1,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2095 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 4560]
theorem case2095 : Sol key2095 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(4560, [4560])],[(0,9),(1,10),(2,10),(3,11),(4,11),(0,12),(1,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2096 : List Nat := [513, 1026, 1028, 2056, 2064, 4097, 4098, 4100, 4104, 4128, 5120, 1584, 482]
theorem case2096 : Sol key2096 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1584, [1584]),(482, [482])],[(0,9),(1,10),(2,10),(3,11),(4,11),(1,12),(0,12),(2,12),(3,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2097 : List Nat := [513, 1026, 1028, 2056, 2064, 3072, 4097, 4098, 4100, 5120, 6144, 4632, 47]
theorem case2097 : Sol key2097 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4632, [4632]),(47, [47])],[(0,9),(1,10),(2,10),(3,11),(4,11),(10,11),(0,12),(1,12),(2,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2098 : List Nat := [513, 1026, 1028, 2056, 2064, 3072, 4097, 4098, 4100, 5120, 6144, 4632, 110]
theorem case2098 : Sol key2098 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4632, [4632]),(110, [110])],[(0,9),(1,10),(2,10),(3,11),(4,11),(10,11),(0,12),(1,12),(2,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2099 : List Nat := [513, 1026, 2052, 2056, 2064, 2080, 4097, 4098, 4100, 4104, 4112, 5664, 1053]
theorem case2099 : Sol key2099 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5664, [5664]),(1053, [1053])],[(0,9),(1,10),(2,11),(3,11),(4,11),(5,11),(0,12),(1,12),(2,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2100 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 1081]
theorem case2100 : Sol key2100 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(1081, [1081])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2101 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 59]
theorem case2101 : Sol key2101 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(59, [59])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2102 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 31]
theorem case2102 : Sol key2102 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(31, [31])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2103 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 1624]
theorem case2103 : Sol key2103 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(1624, [1624])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2104 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 602]
theorem case2104 : Sol key2104 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(602, [602])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2105 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 1129]
theorem case2105 : Sol key2105 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(1129, [1129])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2106 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 1144]
theorem case2106 : Sol key2106 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(1144, [1144])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2107 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 121]
theorem case2107 : Sol key2107 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(121, [121])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2108 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 107]
theorem case2108 : Sol key2108 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(107, [107])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2109 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 122]
theorem case2109 : Sol key2109 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(122, [122])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2110 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 93]
theorem case2110 : Sol key2110 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(93, [93])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2111 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 2119]
theorem case2111 : Sol key2111 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(2119, [2119])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2112 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 79]
theorem case2112 : Sol key2112 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(79, [79])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2113 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 94]
theorem case2113 : Sol key2113 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(94, [94])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2114 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 728]
theorem case2114 : Sol key2114 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(728, [728])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2115 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 2754]
theorem case2115 : Sol key2115 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(2754, [2754])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2116 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 714]
theorem case2116 : Sol key2116 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(714, [714])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2117 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 233]
theorem case2117 : Sol key2117 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(233, [233])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2118 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 248]
theorem case2118 : Sol key2118 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(248, [248])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2119 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 227]
theorem case2119 : Sol key2119 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(227, [227])],[(0,9),(1,10),(2,10),(5,11),(3,11),(4,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2120 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 234]
theorem case2120 : Sol key2120 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(234, [234])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2121 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 2245]
theorem case2121 : Sol key2121 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(2245, [2245])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2122 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 205]
theorem case2122 : Sol key2122 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(205, [205])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2123 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 220]
theorem case2123 : Sol key2123 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(220, [220])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2124 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 2246]
theorem case2124 : Sol key2124 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(2246, [2246])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2125 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 206]
theorem case2125 : Sol key2125 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(206, [206])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2126 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4104, 4112, 6144, 4644, 5568]
theorem case2126 : Sol key2126 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4644, [4644]),(5568, [5568])],[(0,9),(1,10),(2,10),(5,11),(3,11),(4,11),(0,12),(1,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2127 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4097, 4098, 4104, 4608, 53, 2630]
theorem case2127 : Sol key2127 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53, [53]),(2630, [2630])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2128 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4097, 4098, 4104, 4608, 53, 590]
theorem case2128 : Sol key2128 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53, [53]),(590, [590])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2129 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4097, 4098, 4104, 4608, 53, 1624]
theorem case2129 : Sol key2129 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53, [53]),(1624, [1624])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2130 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4097, 4098, 4104, 4608, 53, 602]
theorem case2130 : Sol key2130 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53, [53]),(602, [602])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2131 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4097, 4098, 4104, 4608, 53, 1225]
theorem case2131 : Sol key2131 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53, [53]),(1225, [1225])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2132 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4097, 4098, 4104, 4608, 53, 203]
theorem case2132 : Sol key2132 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53, [53]),(203, [203])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2133 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4097, 4098, 4104, 4608, 53, 3776]
theorem case2133 : Sol key2133 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53, [53]),(3776, [3776])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2134 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4097, 4098, 4104, 4608, 53, 6340]
theorem case2134 : Sol key2134 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53, [53]),(6340, [6340])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2135 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4097, 4098, 4104, 4608, 53, 2246]
theorem case2135 : Sol key2135 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53, [53]),(2246, [2246])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2136 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4097, 4098, 4104, 4608, 53, 2756]
theorem case2136 : Sol key2136 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53, [53]),(2756, [2756])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2137 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4097, 4098, 4104, 4608, 53, 716]
theorem case2137 : Sol key2137 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53, [53]),(716, [716])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2138 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4097, 4098, 4104, 4608, 53, 5328]
theorem case2138 : Sol key2138 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53, [53]),(5328, [5328])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2139 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4097, 4098, 4104, 4608, 53, 1744]
theorem case2139 : Sol key2139 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53, [53]),(1744, [1744])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2140 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4097, 4098, 4104, 4608, 53, 722]
theorem case2140 : Sol key2140 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53, [53]),(722, [722])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2141 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4097, 4098, 4104, 4608, 53, 728]
theorem case2141 : Sol key2141 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53, [53]),(728, [728])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2142 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4097, 4098, 4104, 4608, 53, 1473]
theorem case2142 : Sol key2142 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53, [53]),(1473, [1473])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2143 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4097, 4098, 4104, 4608, 53, 451]
theorem case2143 : Sol key2143 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53, [53]),(451, [451])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(0,12),(1,12),(3,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))
def keysR02048N96 := [key2048,key2049,key2050,key2051,key2052,key2053,key2054,key2055,key2056,key2057,key2058,key2059,key2060,key2061,key2062,key2063,key2064,key2065,key2066,key2067,key2068,key2069,key2070,key2071,key2072,key2073,key2074,key2075,key2076,key2077,key2078,key2079,key2080,key2081,key2082,key2083,key2084,key2085,key2086,key2087,key2088,key2089,key2090,key2091,key2092,key2093,key2094,key2095,key2096,key2097,key2098,key2099,key2100,key2101,key2102,key2103,key2104,key2105,key2106,key2107,key2108,key2109,key2110,key2111,key2112,key2113,key2114,key2115,key2116,key2117,key2118,key2119,key2120,key2121,key2122,key2123,key2124,key2125,key2126,key2127,key2128,key2129,key2130,key2131,key2132,key2133,key2134,key2135,key2136,key2137,key2138,key2139,key2140,key2141,key2142,key2143]
theorem checkedR02048N96 : ∀ k ∈ keysR02048N96, Sol k :=
  cons_solved case2048 <| cons_solved case2049 <| cons_solved case2050 <| cons_solved case2051 <| cons_solved case2052 <| cons_solved case2053 <| cons_solved case2054 <| cons_solved case2055 <| cons_solved case2056 <| cons_solved case2057 <| cons_solved case2058 <| cons_solved case2059 <| cons_solved case2060 <| cons_solved case2061 <| cons_solved case2062 <| cons_solved case2063 <| cons_solved case2064 <| cons_solved case2065 <| cons_solved case2066 <| cons_solved case2067 <| cons_solved case2068 <| cons_solved case2069 <| cons_solved case2070 <| cons_solved case2071 <| cons_solved case2072 <| cons_solved case2073 <| cons_solved case2074 <| cons_solved case2075 <| cons_solved case2076 <| cons_solved case2077 <| cons_solved case2078 <| cons_solved case2079 <| cons_solved case2080 <| cons_solved case2081 <| cons_solved case2082 <| cons_solved case2083 <| cons_solved case2084 <| cons_solved case2085 <| cons_solved case2086 <| cons_solved case2087 <| cons_solved case2088 <| cons_solved case2089 <| cons_solved case2090 <| cons_solved case2091 <| cons_solved case2092 <| cons_solved case2093 <| cons_solved case2094 <| cons_solved case2095 <| cons_solved case2096 <| cons_solved case2097 <| cons_solved case2098 <| cons_solved case2099 <| cons_solved case2100 <| cons_solved case2101 <| cons_solved case2102 <| cons_solved case2103 <| cons_solved case2104 <| cons_solved case2105 <| cons_solved case2106 <| cons_solved case2107 <| cons_solved case2108 <| cons_solved case2109 <| cons_solved case2110 <| cons_solved case2111 <| cons_solved case2112 <| cons_solved case2113 <| cons_solved case2114 <| cons_solved case2115 <| cons_solved case2116 <| cons_solved case2117 <| cons_solved case2118 <| cons_solved case2119 <| cons_solved case2120 <| cons_solved case2121 <| cons_solved case2122 <| cons_solved case2123 <| cons_solved case2124 <| cons_solved case2125 <| cons_solved case2126 <| cons_solved case2127 <| cons_solved case2128 <| cons_solved case2129 <| cons_solved case2130 <| cons_solved case2131 <| cons_solved case2132 <| cons_solved case2133 <| cons_solved case2134 <| cons_solved case2135 <| cons_solved case2136 <| cons_solved case2137 <| cons_solved case2138 <| cons_solved case2139 <| cons_solved case2140 <| cons_solved case2141 <| cons_solved case2142 <| cons_solved case2143 <| by simp
end EFLM30Mixed
