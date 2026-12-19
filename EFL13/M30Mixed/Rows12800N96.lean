module
public import EFL13.Quick.PlanQuick
public import EFL13.M30Mixed.Plan
@[expose] public section
namespace EFLM30Mixed
open Finset EFL13Geometry EFLThreeFivesM25 EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def key12800 : List Nat := [129, 258, 513, 640, 1028, 1032, 2064, 2080, 4098, 4100, 4104, 4400, 333]
theorem case12800 : Sol key12800 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4400, [4400]),(333, [333])],[(0,7),(1,8),(0,9),(7,9),(2,10),(3,10),(4,11),(5,11),(1,12),(2,12),(3,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12801 : List Nat := [129, 258, 513, 640, 1028, 1032, 2064, 2080, 4098, 4100, 4112, 4392, 341]
theorem case12801 : Sol key12801 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4392, [4392]),(341, [341])],[(0,7),(1,8),(0,9),(7,9),(2,10),(3,10),(4,11),(5,11),(1,12),(2,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12802 : List Nat := [129, 258, 516, 1025, 1032, 2064, 2080, 4098, 4100, 4104, 4352, 688, 2633]
theorem case12802 : Sol key12802 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(688, [688]),(2633, [2633])],[(0,7),(1,8),(2,9),(0,10),(3,10),(4,11),(5,11),(1,12),(2,12),(3,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12803 : List Nat := [129, 258, 516, 1025, 1032, 2064, 2080, 4098, 4100, 4104, 4352, 688, 3650]
theorem case12803 : Sol key12803 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(688, [688]),(3650, [3650])],[(0,7),(1,8),(2,9),(0,10),(3,10),(4,11),(5,11),(1,12),(2,12),(3,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12804 : List Nat := [129, 258, 513, 516, 1028, 1032, 2064, 2080, 4098, 4104, 4224, 4400, 460]
theorem case12804 : Sol key12804 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4400, [4400]),(460, [460])],[(0,7),(1,8),(0,9),(2,9),(2,10),(3,10),(4,11),(5,11),(1,12),(3,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12805 : List Nat := [129, 258, 513, 516, 1028, 1032, 2064, 2080, 4098, 4104, 4112, 4512, 348]
theorem case12805 : Sol key12805 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(348, [348])],[(0,7),(1,8),(0,9),(2,9),(2,10),(3,10),(4,11),(5,11),(1,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12806 : List Nat := [129, 258, 516, 520, 1028, 1040, 2049, 2080, 4098, 4104, 4112, 4512, 348]
theorem case12806 : Sol key12806 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(348, [348])],[(0,7),(1,8),(2,9),(3,9),(2,10),(4,10),(0,11),(5,11),(1,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12807 : List Nat := [129, 258, 513, 516, 1028, 1032, 2064, 2080, 4098, 4104, 4112, 4512, 6213]
theorem case12807 : Sol key12807 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(6213, [6213])],[(0,7),(1,8),(0,9),(2,9),(2,10),(3,10),(4,11),(5,11),(1,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12808 : List Nat := [129, 258, 513, 516, 1028, 1032, 2064, 2080, 4098, 4104, 4112, 4512, 856]
theorem case12808 : Sol key12808 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(856, [856])],[(0,7),(1,8),(0,9),(2,9),(2,10),(3,10),(4,11),(5,11),(1,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12809 : List Nat := [129, 258, 513, 516, 1028, 1032, 2064, 2080, 4098, 4112, 4128, 4488, 372]
theorem case12809 : Sol key12809 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4488, [4488]),(372, [372])],[(0,7),(1,8),(0,9),(2,9),(2,10),(3,10),(4,11),(5,11),(1,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12810 : List Nat := [129, 258, 516, 520, 1028, 1040, 2049, 2080, 4098, 4104, 4128, 4496, 364]
theorem case12810 : Sol key12810 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4496, [4496]),(364, [364])],[(0,7),(1,8),(2,9),(3,9),(2,10),(4,10),(0,11),(5,11),(1,12),(3,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12811 : List Nat := [129, 258, 516, 520, 1028, 1040, 2049, 2080, 4098, 4128, 4224, 4376, 484]
theorem case12811 : Sol key12811 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4376, [4376]),(484, [484])],[(0,7),(1,8),(2,9),(3,9),(2,10),(4,10),(0,11),(5,11),(1,12),(5,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12812 : List Nat := [129, 258, 513, 640, 1028, 1032, 2064, 2080, 4098, 4100, 4112, 4392, 7233]
theorem case12812 : Sol key12812 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4392, [4392]),(7233, [7233])],[(0,7),(1,8),(0,9),(7,9),(2,10),(3,10),(4,11),(5,11),(1,12),(2,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12813 : List Nat := [129, 258, 513, 516, 1028, 1032, 2064, 2080, 4098, 4104, 4224, 4400, 2444]
theorem case12813 : Sol key12813 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4400, [4400]),(2444, [2444])],[(0,7),(1,8),(0,9),(2,9),(2,10),(3,10),(4,11),(5,11),(1,12),(3,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12814 : List Nat := [129, 258, 513, 640, 1028, 1032, 2064, 2080, 4098, 4100, 4104, 4400, 2317]
theorem case12814 : Sol key12814 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4400, [4400]),(2317, [2317])],[(0,7),(1,8),(0,9),(7,9),(2,10),(3,10),(4,11),(5,11),(1,12),(2,12),(3,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12815 : List Nat := [129, 258, 516, 520, 1028, 1040, 2049, 2080, 4098, 4104, 4128, 4496, 5697]
theorem case12815 : Sol key12815 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4496, [4496]),(5697, [5697])],[(0,7),(1,8),(2,9),(3,9),(2,10),(4,10),(0,11),(5,11),(1,12),(3,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12816 : List Nat := [129, 258, 513, 516, 1028, 1032, 2064, 2080, 4098, 4104, 4112, 4512, 7233]
theorem case12816 : Sol key12816 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(7233, [7233])],[(0,7),(1,8),(0,9),(2,9),(2,10),(3,10),(4,11),(5,11),(1,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12817 : List Nat := [129, 258, 516, 520, 1028, 1040, 2049, 2080, 4098, 4128, 4224, 4376, 5697]
theorem case12817 : Sol key12817 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4376, [4376]),(5697, [5697])],[(0,7),(1,8),(2,9),(3,9),(2,10),(4,10),(0,11),(5,11),(1,12),(5,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12818 : List Nat := [129, 258, 513, 516, 1028, 1032, 2064, 2080, 4098, 4112, 4128, 4488, 7233]
theorem case12818 : Sol key12818 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4488, [4488]),(7233, [7233])],[(0,7),(1,8),(0,9),(2,9),(2,10),(3,10),(4,11),(5,11),(1,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12819 : List Nat := [129, 258, 516, 520, 1028, 1040, 2049, 2080, 4098, 4104, 4128, 4496, 301]
theorem case12819 : Sol key12819 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4496, [4496]),(301, [301])],[(0,7),(1,8),(2,9),(3,9),(2,10),(4,10),(0,11),(5,11),(1,12),(3,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12820 : List Nat := [129, 258, 516, 520, 1028, 1040, 2049, 2080, 4098, 4104, 4112, 4512, 285]
theorem case12820 : Sol key12820 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(285, [285])],[(0,7),(1,8),(2,9),(3,9),(2,10),(4,10),(0,11),(5,11),(1,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12821 : List Nat := [129, 258, 513, 516, 1028, 1032, 2064, 2080, 4098, 4112, 4128, 4488, 309]
theorem case12821 : Sol key12821 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4488, [4488]),(309, [309])],[(0,7),(1,8),(0,9),(2,9),(2,10),(3,10),(4,11),(5,11),(1,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12822 : List Nat := [129, 258, 513, 516, 1028, 1032, 2064, 2080, 4098, 4104, 4112, 4512, 285]
theorem case12822 : Sol key12822 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(285, [285])],[(0,7),(1,8),(0,9),(2,9),(2,10),(3,10),(4,11),(5,11),(1,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12823 : List Nat := [129, 258, 516, 520, 1028, 1040, 2049, 2080, 4098, 4104, 4128, 4496, 1067]
theorem case12823 : Sol key12823 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4496, [4496]),(1067, [1067])],[(0,7),(1,8),(2,9),(3,9),(2,10),(4,10),(0,11),(5,11),(1,12),(3,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12824 : List Nat := [129, 258, 516, 520, 1028, 1040, 2049, 2080, 4098, 4104, 4128, 4496, 1321]
theorem case12824 : Sol key12824 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4496, [4496]),(1321, [1321])],[(0,7),(1,8),(2,9),(3,9),(2,10),(4,10),(0,11),(5,11),(1,12),(3,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12825 : List Nat := [129, 258, 513, 516, 1028, 1032, 2064, 2080, 4098, 4104, 4112, 4512, 345]
theorem case12825 : Sol key12825 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(345, [345])],[(0,7),(1,8),(0,9),(2,9),(2,10),(3,10),(4,11),(5,11),(1,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12826 : List Nat := [129, 258, 513, 516, 1028, 1032, 2064, 2080, 4098, 4112, 4128, 4488, 369]
theorem case12826 : Sol key12826 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4488, [4488]),(369, [369])],[(0,7),(1,8),(0,9),(2,9),(2,10),(3,10),(4,11),(5,11),(1,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12827 : List Nat := [129, 258, 516, 520, 1028, 1040, 2049, 2080, 4098, 4104, 4128, 4496, 1384]
theorem case12827 : Sol key12827 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4496, [4496]),(1384, [1384])],[(0,7),(1,8),(2,9),(3,9),(2,10),(4,10),(0,11),(5,11),(1,12),(3,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12828 : List Nat := [129, 258, 516, 520, 1028, 1040, 2049, 2080, 4098, 4128, 4224, 4376, 992]
theorem case12828 : Sol key12828 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4376, [4376]),(992, [992])],[(0,7),(1,8),(2,9),(3,9),(2,10),(4,10),(0,11),(5,11),(1,12),(5,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12829 : List Nat := [129, 258, 516, 1032, 1040, 2056, 2080, 4097, 4098, 4100, 4224, 816, 3393]
theorem case12829 : Sol key12829 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(816, [816]),(3393, [3393])],[(0,7),(1,8),(2,9),(3,10),(4,10),(3,11),(5,11),(0,12),(1,12),(2,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12830 : List Nat := [129, 258, 516, 520, 1028, 1040, 2049, 2080, 4098, 4104, 4128, 4496, 361]
theorem case12830 : Sol key12830 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4496, [4496]),(361, [361])],[(0,7),(1,8),(2,9),(3,9),(2,10),(4,10),(0,11),(5,11),(1,12),(3,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12831 : List Nat := [129, 258, 513, 516, 1028, 1032, 2064, 2080, 4098, 4112, 4128, 4488, 1075]
theorem case12831 : Sol key12831 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4488, [4488]),(1075, [1075])],[(0,7),(1,8),(0,9),(2,9),(2,10),(3,10),(4,11),(5,11),(1,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12832 : List Nat := [129, 258, 516, 520, 1028, 1040, 2049, 2080, 4098, 4128, 4224, 4376, 1698]
theorem case12832 : Sol key12832 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4376, [4376]),(1698, [1698])],[(0,7),(1,8),(2,9),(3,9),(2,10),(4,10),(0,11),(5,11),(1,12),(5,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12833 : List Nat := [129, 258, 516, 520, 1028, 1040, 2049, 2080, 4098, 4128, 4224, 4376, 1952]
theorem case12833 : Sol key12833 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4376, [4376]),(1952, [1952])],[(0,7),(1,8),(2,9),(3,9),(2,10),(4,10),(0,11),(5,11),(1,12),(5,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12834 : List Nat := [129, 258, 513, 516, 1028, 1032, 2064, 2080, 4098, 4112, 4128, 4488, 1329]
theorem case12834 : Sol key12834 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4488, [4488]),(1329, [1329])],[(0,7),(1,8),(0,9),(2,9),(2,10),(3,10),(4,11),(5,11),(1,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12835 : List Nat := [129, 258, 516, 520, 1028, 1040, 2049, 2080, 4098, 4104, 4112, 4512, 345]
theorem case12835 : Sol key12835 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(345, [345])],[(0,7),(1,8),(2,9),(3,9),(2,10),(4,10),(0,11),(5,11),(1,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12836 : List Nat := [129, 258, 513, 640, 1028, 1032, 2064, 2080, 4098, 4100, 4104, 4400, 2380]
theorem case12836 : Sol key12836 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4400, [4400]),(2380, [2380])],[(0,7),(1,8),(0,9),(7,9),(2,10),(3,10),(4,11),(5,11),(1,12),(2,12),(3,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12837 : List Nat := [129, 258, 513, 516, 1028, 1032, 2064, 2080, 4098, 4104, 4224, 4400, 2504]
theorem case12837 : Sol key12837 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4400, [4400]),(2504, [2504])],[(0,7),(1,8),(0,9),(2,9),(2,10),(3,10),(4,11),(5,11),(1,12),(3,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12838 : List Nat := [513, 1026, 1028, 1032, 2050, 2052, 2064, 4097, 4104, 4112, 4128, 3616, 47]
theorem case12838 : Sol key12838 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3616, [3616]),(47, [47])],[(0,9),(1,10),(2,10),(3,10),(1,11),(2,11),(4,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12839 : List Nat := [513, 1026, 1028, 1032, 2050, 2052, 2064, 4097, 4104, 4112, 4128, 3616, 590]
theorem case12839 : Sol key12839 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3616, [3616]),(590, [590])],[(0,9),(1,10),(2,10),(3,10),(1,11),(2,11),(4,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12840 : List Nat := [513, 1026, 1028, 1032, 2050, 2052, 2064, 4097, 4104, 4112, 4128, 3616, 110]
theorem case12840 : Sol key12840 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3616, [3616]),(110, [110])],[(0,9),(1,10),(2,10),(3,10),(1,11),(2,11),(4,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12841 : List Nat := [513, 1026, 1028, 1032, 2050, 2052, 2064, 4097, 4104, 4112, 4128, 3616, 107]
theorem case12841 : Sol key12841 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3616, [3616]),(107, [107])],[(0,9),(1,10),(2,10),(3,10),(1,11),(2,11),(4,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12842 : List Nat := [513, 1026, 1028, 1032, 2050, 2052, 2064, 4097, 4104, 4112, 4128, 3616, 2249]
theorem case12842 : Sol key12842 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3616, [3616]),(2249, [2249])],[(0,9),(1,10),(2,10),(3,10),(1,11),(2,11),(4,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12843 : List Nat := [513, 1026, 1028, 1032, 2050, 2052, 2064, 4097, 4104, 4112, 4128, 3616, 714]
theorem case12843 : Sol key12843 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3616, [3616]),(714, [714])],[(0,9),(1,10),(2,10),(3,10),(1,11),(2,11),(4,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12844 : List Nat := [513, 1026, 1028, 1032, 2050, 2052, 2064, 4097, 4104, 4112, 4128, 3616, 234]
theorem case12844 : Sol key12844 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3616, [3616]),(234, [234])],[(0,9),(1,10),(2,10),(3,10),(1,11),(2,11),(4,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12845 : List Nat := [513, 1026, 1028, 1032, 2050, 2052, 2064, 4097, 4104, 4112, 4128, 3616, 2504]
theorem case12845 : Sol key12845 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3616, [3616]),(2504, [2504])],[(0,9),(1,10),(2,10),(3,10),(1,11),(2,11),(4,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12846 : List Nat := [513, 1026, 1028, 1032, 2050, 2052, 2064, 4097, 4104, 4112, 4128, 3616, 542]
theorem case12846 : Sol key12846 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3616, [3616]),(542, [542])],[(0,9),(1,10),(2,10),(3,10),(1,11),(2,11),(4,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12847 : List Nat := [513, 1026, 1028, 1032, 2050, 2052, 2064, 4097, 4104, 4112, 4128, 3616, 62]
theorem case12847 : Sol key12847 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3616, [3616]),(62, [62])],[(0,9),(1,10),(2,10),(3,10),(1,11),(2,11),(4,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12848 : List Nat := [513, 1026, 1028, 1032, 2050, 2052, 2064, 4097, 4104, 4112, 4128, 3616, 59]
theorem case12848 : Sol key12848 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3616, [3616]),(59, [59])],[(0,9),(1,10),(2,10),(3,10),(1,11),(2,11),(4,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12849 : List Nat := [513, 1026, 1028, 1032, 2050, 2052, 2064, 4097, 4104, 4112, 4128, 3616, 4678]
theorem case12849 : Sol key12849 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3616, [3616]),(4678, [4678])],[(0,9),(1,10),(2,10),(3,10),(1,11),(2,11),(4,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12850 : List Nat := [513, 1026, 1028, 1032, 2050, 2052, 2064, 4097, 4104, 4112, 4128, 3616, 602]
theorem case12850 : Sol key12850 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3616, [3616]),(602, [602])],[(0,9),(1,10),(2,10),(3,10),(1,11),(2,11),(4,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12851 : List Nat := [513, 1026, 1028, 1032, 2050, 2052, 2064, 4097, 4104, 4112, 4128, 3616, 122]
theorem case12851 : Sol key12851 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3616, [3616]),(122, [122])],[(0,9),(1,10),(2,10),(3,10),(1,11),(2,11),(4,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12852 : List Nat := [513, 1026, 1028, 1032, 2050, 2052, 2064, 4097, 4104, 4112, 4128, 3616, 103]
theorem case12852 : Sol key12852 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3616, [3616]),(103, [103])],[(0,9),(1,10),(2,10),(3,10),(1,11),(2,11),(4,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12853 : List Nat := [513, 1026, 1028, 1032, 2050, 2052, 2064, 4097, 4104, 4112, 4128, 3616, 121]
theorem case12853 : Sol key12853 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3616, [3616]),(121, [121])],[(0,9),(1,10),(2,10),(3,10),(1,11),(2,11),(4,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12854 : List Nat := [513, 1026, 1028, 1032, 2050, 2052, 2064, 4097, 4104, 4112, 4128, 3616, 4802]
theorem case12854 : Sol key12854 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3616, [3616]),(4802, [4802])],[(0,9),(1,10),(2,10),(3,10),(1,11),(2,11),(4,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12855 : List Nat := [513, 1026, 1028, 1032, 2050, 2052, 2064, 4097, 4104, 4112, 4128, 3616, 728]
theorem case12855 : Sol key12855 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3616, [3616]),(728, [728])],[(0,9),(1,10),(2,10),(3,10),(1,11),(2,11),(4,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12856 : List Nat := [513, 1026, 1028, 1032, 2050, 2052, 2064, 4097, 4104, 4112, 4128, 3616, 230]
theorem case12856 : Sol key12856 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3616, [3616]),(230, [230])],[(0,9),(1,10),(2,10),(3,10),(1,11),(2,11),(4,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12857 : List Nat := [513, 1026, 1028, 1032, 2050, 2052, 2064, 4097, 4104, 4112, 4128, 3616, 248]
theorem case12857 : Sol key12857 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3616, [3616]),(248, [248])],[(0,9),(1,10),(2,10),(3,10),(1,11),(2,11),(4,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12858 : List Nat := [513, 1026, 1028, 1032, 2050, 2052, 2064, 4097, 4104, 4112, 4128, 3616, 227]
theorem case12858 : Sol key12858 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3616, [3616]),(227, [227])],[(0,9),(1,10),(2,10),(3,10),(1,11),(2,11),(4,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12859 : List Nat := [513, 1026, 1028, 1032, 2050, 2052, 2064, 4097, 4104, 4112, 4128, 3616, 482]
theorem case12859 : Sol key12859 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3616, [3616]),(482, [482])],[(0,9),(1,10),(2,10),(3,10),(1,11),(2,11),(4,11),(0,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12860 : List Nat := [257, 514, 1025, 1028, 2052, 2056, 2304, 4098, 4104, 4112, 4128, 2608, 31]
theorem case12860 : Sol key12860 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2608, [2608]),(31, [31])],[(0,8),(1,9),(0,10),(2,10),(2,11),(3,11),(8,11),(1,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12861 : List Nat := [257, 514, 1025, 1028, 2052, 2056, 2304, 4098, 4104, 4112, 4128, 2608, 4677]
theorem case12861 : Sol key12861 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2608, [2608]),(4677, [4677])],[(0,8),(1,9),(0,10),(2,10),(2,11),(3,11),(8,11),(1,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12862 : List Nat := [257, 514, 1025, 1028, 2052, 2056, 2304, 4098, 4104, 4112, 4128, 2608, 589]
theorem case12862 : Sol key12862 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2608, [2608]),(589, [589])],[(0,8),(1,9),(0,10),(2,10),(2,11),(3,11),(8,11),(1,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12863 : List Nat := [257, 514, 1025, 1028, 2052, 2056, 2304, 4098, 4104, 4112, 4128, 2608, 93]
theorem case12863 : Sol key12863 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2608, [2608]),(93, [93])],[(0,8),(1,9),(0,10),(2,10),(2,11),(3,11),(8,11),(1,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12864 : List Nat := [257, 514, 1025, 1028, 2052, 2056, 2304, 4098, 4104, 4112, 4128, 2608, 87]
theorem case12864 : Sol key12864 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2608, [2608]),(87, [87])],[(0,8),(1,9),(0,10),(2,10),(2,11),(3,11),(8,11),(1,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12865 : List Nat := [257, 514, 1025, 1028, 2052, 2056, 2304, 4098, 4104, 4112, 4128, 2608, 91]
theorem case12865 : Sol key12865 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2608, [2608]),(91, [91])],[(0,8),(1,9),(0,10),(2,10),(2,11),(3,11),(8,11),(1,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12866 : List Nat := [257, 514, 1025, 1028, 2052, 2056, 2304, 4098, 4104, 4112, 4128, 2608, 94]
theorem case12866 : Sol key12866 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2608, [2608]),(94, [94])],[(0,8),(1,9),(0,10),(2,10),(2,11),(3,11),(8,11),(1,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12867 : List Nat := [257, 514, 1025, 1028, 2052, 2056, 2304, 4098, 4104, 4112, 4128, 2608, 6337]
theorem case12867 : Sol key12867 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2608, [2608]),(6337, [6337])],[(0,8),(1,9),(0,10),(2,10),(2,11),(3,11),(8,11),(1,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12868 : List Nat := [257, 514, 1025, 1028, 2052, 2056, 2304, 4098, 4104, 4112, 4128, 2608, 2243]
theorem case12868 : Sol key12868 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2608, [2608]),(2243, [2243])],[(0,8),(1,9),(0,10),(2,10),(2,11),(3,11),(8,11),(1,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12869 : List Nat := [257, 514, 1025, 1028, 2052, 2056, 2304, 4098, 4104, 4112, 4128, 2608, 4804]
theorem case12869 : Sol key12869 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2608, [2608]),(4804, [4804])],[(0,8),(1,9),(0,10),(2,10),(2,11),(3,11),(8,11),(1,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12870 : List Nat := [257, 514, 1025, 1028, 2052, 2056, 2304, 4098, 4104, 4112, 4128, 2608, 713]
theorem case12870 : Sol key12870 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2608, [2608]),(713, [713])],[(0,8),(1,9),(0,10),(2,10),(2,11),(3,11),(8,11),(1,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12871 : List Nat := [257, 514, 1025, 1028, 2052, 2056, 2304, 4098, 4104, 4112, 4128, 2608, 716]
theorem case12871 : Sol key12871 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2608, [2608]),(716, [716])],[(0,8),(1,9),(0,10),(2,10),(2,11),(3,11),(8,11),(1,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12872 : List Nat := [257, 514, 1025, 1028, 2052, 2056, 2304, 4098, 4104, 4112, 4128, 2608, 213]
theorem case12872 : Sol key12872 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2608, [2608]),(213, [213])],[(0,8),(1,9),(0,10),(2,10),(2,11),(3,11),(8,11),(1,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12873 : List Nat := [257, 514, 1025, 1028, 2052, 2056, 2304, 4098, 4104, 4112, 4128, 2608, 217]
theorem case12873 : Sol key12873 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2608, [2608]),(217, [217])],[(0,8),(1,9),(0,10),(2,10),(2,11),(3,11),(8,11),(1,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12874 : List Nat := [257, 514, 1025, 1028, 2052, 2056, 2304, 4098, 4104, 4112, 4128, 2608, 220]
theorem case12874 : Sol key12874 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2608, [2608]),(220, [220])],[(0,8),(1,9),(0,10),(2,10),(2,11),(3,11),(8,11),(1,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12875 : List Nat := [257, 514, 1025, 1028, 2052, 2056, 2304, 4098, 4104, 4112, 4128, 2608, 214]
theorem case12875 : Sol key12875 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2608, [2608]),(214, [214])],[(0,8),(1,9),(0,10),(2,10),(2,11),(3,11),(8,11),(1,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12876 : List Nat := [257, 514, 1028, 1032, 2049, 2052, 2304, 4098, 4104, 4112, 5120, 3600, 2154]
theorem case12876 : Sol key12876 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3600, [3600]),(2154, [2154])],[(0,8),(1,9),(2,10),(3,10),(0,11),(2,11),(8,11),(1,12),(3,12),(4,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12877 : List Nat := [257, 514, 1028, 1032, 2049, 2052, 2304, 4098, 4104, 4112, 5120, 3600, 118]
theorem case12877 : Sol key12877 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3600, [3600]),(118, [118])],[(0,8),(1,9),(2,10),(3,10),(0,11),(2,11),(8,11),(1,12),(3,12),(4,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12878 : List Nat := [257, 514, 1028, 1032, 2049, 2052, 2304, 4098, 4104, 4112, 5120, 3600, 6368]
theorem case12878 : Sol key12878 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3600, [3600]),(6368, [6368])],[(0,8),(1,9),(2,10),(3,10),(0,11),(2,11),(8,11),(1,12),(3,12),(4,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12879 : List Nat := [257, 514, 1028, 2049, 2056, 2064, 4098, 4100, 4104, 4112, 4608, 7424, 31]
theorem case12879 : Sol key12879 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(7424, [7424]),(31, [31])],[(0,8),(1,9),(2,10),(0,11),(3,11),(4,11),(1,12),(2,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12880 : List Nat := [257, 514, 1028, 2049, 2056, 2064, 4098, 4100, 4104, 4112, 4608, 7424, 1051]
theorem case12880 : Sol key12880 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(7424, [7424]),(1051, [1051])],[(0,8),(1,9),(2,10),(0,11),(3,11),(4,11),(1,12),(2,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12881 : List Nat := [257, 514, 1028, 2049, 2056, 2064, 4098, 4100, 4104, 4112, 4608, 7424, 286]
theorem case12881 : Sol key12881 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(7424, [7424]),(286, [286])],[(0,8),(1,9),(2,10),(0,11),(3,11),(4,11),(1,12),(2,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12882 : List Nat := [257, 514, 1028, 2049, 2056, 2064, 4098, 4100, 4104, 4112, 4608, 7424, 47]
theorem case12882 : Sol key12882 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(7424, [7424]),(47, [47])],[(0,8),(1,9),(2,10),(0,11),(3,11),(4,11),(1,12),(2,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12883 : List Nat := [257, 514, 1028, 2049, 2056, 2064, 4098, 4100, 4104, 4112, 4608, 7424, 61]
theorem case12883 : Sol key12883 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(7424, [7424]),(61, [61])],[(0,8),(1,9),(2,10),(0,11),(3,11),(4,11),(1,12),(2,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12884 : List Nat := [257, 514, 1028, 2049, 2056, 2064, 4098, 4100, 4104, 4112, 4608, 7424, 1067]
theorem case12884 : Sol key12884 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(7424, [7424]),(1067, [1067])],[(0,8),(1,9),(2,10),(0,11),(3,11),(4,11),(1,12),(2,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12885 : List Nat := [257, 514, 1028, 2049, 2056, 2064, 4098, 4100, 4104, 4112, 4608, 7424, 1081]
theorem case12885 : Sol key12885 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(7424, [7424]),(1081, [1081])],[(0,8),(1,9),(2,10),(0,11),(3,11),(4,11),(1,12),(2,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12886 : List Nat := [257, 514, 1028, 2049, 2056, 2064, 4098, 4100, 4104, 4112, 4608, 7424, 1082]
theorem case12886 : Sol key12886 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(7424, [7424]),(1082, [1082])],[(0,8),(1,9),(2,10),(0,11),(3,11),(4,11),(1,12),(2,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12887 : List Nat := [257, 514, 1028, 2049, 2056, 2064, 4098, 4100, 4104, 4112, 4608, 7424, 314]
theorem case12887 : Sol key12887 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(7424, [7424]),(314, [314])],[(0,8),(1,9),(2,10),(0,11),(3,11),(4,11),(1,12),(2,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12888 : List Nat := [257, 514, 1028, 2049, 2056, 2064, 4098, 4100, 4104, 4112, 4608, 7424, 302]
theorem case12888 : Sol key12888 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(7424, [7424]),(302, [302])],[(0,8),(1,9),(2,10),(0,11),(3,11),(4,11),(1,12),(2,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12889 : List Nat := [257, 514, 1028, 2049, 2056, 2064, 4098, 4100, 4104, 4112, 4608, 7424, 316]
theorem case12889 : Sol key12889 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(7424, [7424]),(316, [316])],[(0,8),(1,9),(2,10),(0,11),(3,11),(4,11),(1,12),(2,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12890 : List Nat := [257, 514, 1028, 2049, 2056, 2064, 4098, 4100, 4104, 4112, 4608, 7424, 2150]
theorem case12890 : Sol key12890 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(7424, [7424]),(2150, [2150])],[(0,8),(1,9),(2,10),(0,11),(3,11),(4,11),(1,12),(2,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12891 : List Nat := [257, 514, 1028, 2049, 2056, 2064, 4098, 4100, 4104, 4112, 4608, 7424, 1130]
theorem case12891 : Sol key12891 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(7424, [7424]),(1130, [1130])],[(0,8),(1,9),(2,10),(0,11),(3,11),(4,11),(1,12),(2,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12892 : List Nat := [257, 514, 1028, 2049, 2056, 2064, 4098, 4100, 4104, 4112, 4608, 7424, 1144]
theorem case12892 : Sol key12892 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(7424, [7424]),(1144, [1144])],[(0,8),(1,9),(2,10),(0,11),(3,11),(4,11),(1,12),(2,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12893 : List Nat := [257, 514, 1028, 2049, 2056, 2064, 4098, 4100, 4104, 4112, 4608, 7424, 362]
theorem case12893 : Sol key12893 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(7424, [7424]),(362, [362])],[(0,8),(1,9),(2,10),(0,11),(3,11),(4,11),(1,12),(2,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12894 : List Nat := [257, 514, 1028, 2049, 2056, 2064, 4098, 4100, 4104, 4112, 4608, 7424, 376]
theorem case12894 : Sol key12894 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(7424, [7424]),(376, [376])],[(0,8),(1,9),(2,10),(0,11),(3,11),(4,11),(1,12),(2,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12895 : List Nat := [257, 514, 1028, 2049, 2056, 2064, 4098, 4100, 4104, 4112, 4608, 7424, 364]
theorem case12895 : Sol key12895 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(7424, [7424]),(364, [364])],[(0,8),(1,9),(2,10),(0,11),(3,11),(4,11),(1,12),(2,12),(3,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))
def keysR12800N96 := [key12800,key12801,key12802,key12803,key12804,key12805,key12806,key12807,key12808,key12809,key12810,key12811,key12812,key12813,key12814,key12815,key12816,key12817,key12818,key12819,key12820,key12821,key12822,key12823,key12824,key12825,key12826,key12827,key12828,key12829,key12830,key12831,key12832,key12833,key12834,key12835,key12836,key12837,key12838,key12839,key12840,key12841,key12842,key12843,key12844,key12845,key12846,key12847,key12848,key12849,key12850,key12851,key12852,key12853,key12854,key12855,key12856,key12857,key12858,key12859,key12860,key12861,key12862,key12863,key12864,key12865,key12866,key12867,key12868,key12869,key12870,key12871,key12872,key12873,key12874,key12875,key12876,key12877,key12878,key12879,key12880,key12881,key12882,key12883,key12884,key12885,key12886,key12887,key12888,key12889,key12890,key12891,key12892,key12893,key12894,key12895]
theorem checkedR12800N96 : ∀ k ∈ keysR12800N96, Sol k :=
  cons_solved case12800 <| cons_solved case12801 <| cons_solved case12802 <| cons_solved case12803 <| cons_solved case12804 <| cons_solved case12805 <| cons_solved case12806 <| cons_solved case12807 <| cons_solved case12808 <| cons_solved case12809 <| cons_solved case12810 <| cons_solved case12811 <| cons_solved case12812 <| cons_solved case12813 <| cons_solved case12814 <| cons_solved case12815 <| cons_solved case12816 <| cons_solved case12817 <| cons_solved case12818 <| cons_solved case12819 <| cons_solved case12820 <| cons_solved case12821 <| cons_solved case12822 <| cons_solved case12823 <| cons_solved case12824 <| cons_solved case12825 <| cons_solved case12826 <| cons_solved case12827 <| cons_solved case12828 <| cons_solved case12829 <| cons_solved case12830 <| cons_solved case12831 <| cons_solved case12832 <| cons_solved case12833 <| cons_solved case12834 <| cons_solved case12835 <| cons_solved case12836 <| cons_solved case12837 <| cons_solved case12838 <| cons_solved case12839 <| cons_solved case12840 <| cons_solved case12841 <| cons_solved case12842 <| cons_solved case12843 <| cons_solved case12844 <| cons_solved case12845 <| cons_solved case12846 <| cons_solved case12847 <| cons_solved case12848 <| cons_solved case12849 <| cons_solved case12850 <| cons_solved case12851 <| cons_solved case12852 <| cons_solved case12853 <| cons_solved case12854 <| cons_solved case12855 <| cons_solved case12856 <| cons_solved case12857 <| cons_solved case12858 <| cons_solved case12859 <| cons_solved case12860 <| cons_solved case12861 <| cons_solved case12862 <| cons_solved case12863 <| cons_solved case12864 <| cons_solved case12865 <| cons_solved case12866 <| cons_solved case12867 <| cons_solved case12868 <| cons_solved case12869 <| cons_solved case12870 <| cons_solved case12871 <| cons_solved case12872 <| cons_solved case12873 <| cons_solved case12874 <| cons_solved case12875 <| cons_solved case12876 <| cons_solved case12877 <| cons_solved case12878 <| cons_solved case12879 <| cons_solved case12880 <| cons_solved case12881 <| cons_solved case12882 <| cons_solved case12883 <| cons_solved case12884 <| cons_solved case12885 <| cons_solved case12886 <| cons_solved case12887 <| cons_solved case12888 <| cons_solved case12889 <| cons_solved case12890 <| cons_solved case12891 <| cons_solved case12892 <| cons_solved case12893 <| cons_solved case12894 <| cons_solved case12895 <| by simp
end EFLM30Mixed
