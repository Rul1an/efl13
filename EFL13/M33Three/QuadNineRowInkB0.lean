module
public import EFL13.M33Three.QuadNineRowPalette
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
def jobsB0 : List Job := [(3582863648047458, 2, 3582863618564133), (3582863614555428, 2, 3582863666590053), (3582858535994883, 8, 3582842430228033), (3582844863017568, 6, 3582845366329968), (3582853198803288, 1, 3582828299572263), (3582853791175428, 3, 3582850581407553), (3582854008152453, 8, 3582833130369828), (3582845100709488, 0, 3582849139099488), (3582829037847378, 5, 3582841436119128)]
theorem longB0 : longOK 3 jobsB0 = true := by decide +kernel
theorem solvedB0 : Solved 3 ([3, 12], [5, 10], [17, 34]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB1 : Solved 3 ([3, 12], [10, 5], [34, 320]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB2 : Solved 3 ([5, 10], [12, 17], [6, 320]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB3 : Solved 3 ([5, 18], [17, 36], [34, 136]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB4 : Solved 3 ([5, 18], [17, 12], [257, 34]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB5 : Solved 3 ([10, 384], [136, 34], [12, 17]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB6 : Solved 3 ([5, 18], [3, 12], [36, 80]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB7 : Solved 3 ([3, 12], [5, 18], [34, 320]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB8 : Solved 3 ([5, 18], [17, 12], [34, 136]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB9 : Solved 3 ([5, 18], [17, 12], [34, 320]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB10 : Solved 3 ([136, 257], [384, 10], [36, 80]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB11 : Solved 3 ([12, 3], [6, 320], [10, 384]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB12 : Solved 3 ([80, 10], [18, 5], [66, 160]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB13 : Solved 3 ([17, 384], [257, 34], [3, 12]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB14 : Solved 3 ([5, 10], [6, 320], [257, 34]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB15 : Solved 3 ([3, 12], [10, 80], [17, 36]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB16 : Solved 3 ([3, 12], [10, 80], [17, 384]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB17 : Solved 3 ([10, 5], [6, 320], [34, 17]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB18 : Solved 3 ([17, 34], [3, 12], [257, 136]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB19 : Solved 3 ([18, 5], [6, 320], [34, 136]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB20 : Solved 3 ([3, 12], [10, 384], [17, 36]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB21 : Solved 3 ([3, 12], [6, 320], [17, 384]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB22 : Solved 3 ([6, 320], [66, 160], [12, 17]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB23 : Solved 3 ([10, 80], [6, 320], [12, 17]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB24 : Solved 3 ([6, 320], [34, 257], [36, 136]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB25 : Solved 3 ([3, 12], [34, 136], [36, 17]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB26 : Solved 3 ([257, 34], [5, 18], [36, 136]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB27 : Solved 3 ([3, 12], [17, 36], [257, 136]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB28 : Solved 3 ([10, 384], [66, 160], [18, 5]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB29 : Solved 3 ([10, 80], [34, 17], [12, 320]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB30 : Solved 3 ([3, 12], [257, 136], [34, 320]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB31 : Solved 3 ([3, 12], [17, 36], [66, 160]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB32 : Solved 3 ([10, 384], [66, 160], [12, 17]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB33 : Solved 3 ([6, 320], [34, 17], [36, 136]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB34 : Solved 3 ([18, 5], [34, 320], [36, 136]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB35 : Solved 3 ([17, 36], [257, 136], [160, 66]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)
theorem solvedB36 : Solved 3 ([5, 10], [17, 384], [34, 320]) :=
  byPalette _ jobsB0 (by decide) longB0 (by decide +kernel)

def jobsB1 : List Job := [(3582855283364163, 1, 3582858902963238), (3582863648047458, 2, 3582863618564133), (3582863614555428, 2, 3582863666590053), (3582844863017568, 6, 3582845366329968), (3582862828855413, 5, 3582862037571138), (3582853198803288, 1, 3582828299572263), (3582853791175428, 3, 3582850581407553), (3582845100709488, 0, 3582849139099488), (3582846689174133, 1, 3582857742668358), (3582862361391123, 1, 3582862629799698)]
theorem longB1 : longOK 3 jobsB1 = true := by decide +kernel
theorem solvedB37 : Solved 3 ([3, 12], [5, 10], [6, 48]) :=
  byPalette _ jobsB1 (by decide) longB1 (by decide +kernel)
theorem solvedB38 : Solved 3 ([5, 48], [17, 36], [10, 384]) :=
  byPalette _ jobsB1 (by decide) longB1 (by decide +kernel)
theorem solvedB39 : Solved 3 ([5, 18], [3, 12], [6, 48]) :=
  byPalette _ jobsB1 (by decide) longB1 (by decide +kernel)
theorem solvedB40 : Solved 3 ([5, 18], [17, 36], [6, 192]) :=
  byPalette _ jobsB1 (by decide) longB1 (by decide +kernel)
theorem solvedB41 : Solved 3 ([3, 12], [5, 18], [66, 36]) :=
  byPalette _ jobsB1 (by decide) longB1 (by decide +kernel)
theorem solvedB42 : Solved 3 ([3, 12], [5, 18], [66, 48]) :=
  byPalette _ jobsB1 (by decide) longB1 (by decide +kernel)
theorem solvedB43 : Solved 3 ([17, 36], [5, 10], [48, 66]) :=
  byPalette _ jobsB1 (by decide) longB1 (by decide +kernel)
theorem solvedB44 : Solved 3 ([3, 12], [5, 48], [10, 384]) :=
  byPalette _ jobsB1 (by decide) longB1 (by decide +kernel)
theorem solvedB45 : Solved 3 ([3, 12], [5, 192], [17, 36]) :=
  byPalette _ jobsB1 (by decide) longB1 (by decide +kernel)
theorem solvedB46 : Solved 3 ([17, 36], [5, 192], [384, 10]) :=
  byPalette _ jobsB1 (by decide) longB1 (by decide +kernel)

def jobsB2 : List Job := [(3582855283364163, 1, 3582858902963238), (3582863614555428, 2, 3582863666590053), (3582858587342883, 3, 3582838186639683), (3582863098654983, 0, 3582861793113633), (3582844863017568, 6, 3582845366329968), (3582853198803288, 1, 3582828299572263), (3582828034283313, 3, 3582853735847688), (3582845366329458, 6, 3582844863017058), (3582853791175428, 3, 3582850581407553)]
theorem longB2 : longOK 3 jobsB2 = true := by decide +kernel
theorem solvedB47 : Solved 3 ([3, 12], [5, 18], [6, 288]) :=
  byPalette _ jobsB2 (by decide) longB2 (by decide +kernel)
theorem solvedB48 : Solved 3 ([5, 18], [3, 12], [20, 136]) :=
  byPalette _ jobsB2 (by decide) longB2 (by decide +kernel)
theorem solvedB49 : Solved 3 ([36, 257], [288, 6], [3, 12]) :=
  byPalette _ jobsB2 (by decide) longB2 (by decide +kernel)
theorem solvedB50 : Solved 3 ([3, 12], [5, 48], [17, 66]) :=
  byPalette _ jobsB2 (by decide) longB2 (by decide +kernel)
theorem solvedB51 : Solved 3 ([36, 17], [20, 136], [12, 3]) :=
  byPalette _ jobsB2 (by decide) longB2 (by decide +kernel)
theorem solvedB52 : Solved 3 ([17, 66], [3, 12], [20, 136]) :=
  byPalette _ jobsB2 (by decide) longB2 (by decide +kernel)

def jobsB3 : List Job := [(3582855283364163, 1, 3582858902963238), (3582863098654983, 0, 3582861793113633), (3582853198803288, 1, 3582828299572263), (3582845366329458, 6, 3582844863017058), (3582854008152453, 8, 3582833130369828), (3582829037847378, 5, 3582841436119128), (3582855066243588, 4, 3582850849858113), (3582838120141668, 6, 3582858785466468)]
theorem longB3 : longOK 3 jobsB3 = true := by decide +kernel
theorem solvedB53 : Solved 3 ([12, 3], [6, 136], [5, 384]) :=
  byPalette _ jobsB3 (by decide) longB3 (by decide +kernel)
theorem solvedB54 : Solved 3 ([17, 36], [5, 130], [10, 384]) :=
  byPalette _ jobsB3 (by decide) longB3 (by decide +kernel)

def jobsB4 : List Job := [(3582855283364163, 1, 3582858902963238), (3582849714319878, 2, 3582849647538753), (3582858587342883, 3, 3582838186639683), (3582858535994883, 8, 3582842430228033), (3582844863017568, 6, 3582845366329968), (3582862828855413, 5, 3582862037571138), (3582828034283313, 3, 3582853735847688), (3582854008152453, 8, 3582833130369828), (3582858316809768, 2, 3582829546271043)]
theorem longB4 : longOK 3 jobsB4 = true := by decide +kernel
theorem solvedB55 : Solved 3 ([3, 12], [5, 18], [10, 36]) :=
  byPalette _ jobsB4 (by decide) longB4 (by decide +kernel)
theorem solvedB56 : Solved 3 ([5, 18], [3, 12], [257, 36]) :=
  byPalette _ jobsB4 (by decide) longB4 (by decide +kernel)

def jobsB5 : List Job := [(3582863614555428, 2, 3582863666590053), (3582863098654983, 0, 3582861793113633), (3582845366329458, 6, 3582844863017058), (3582853791175428, 3, 3582850581407553), (3582854008152453, 8, 3582833130369828), (3582845100709488, 0, 3582849139099488), (3582829037847378, 5, 3582841436119128), (3582846167971128, 5, 3582828283958628), (3582846689174133, 1, 3582857742668358)]
theorem longB5 : longOK 3 jobsB5 = true := by decide +kernel
theorem solvedB57 : Solved 3 ([3, 12], [17, 36], [18, 40]) :=
  byPalette _ jobsB5 (by decide) longB5 (by decide +kernel)
theorem solvedB58 : Solved 3 ([12, 3], [36, 66], [40, 18]) :=
  byPalette _ jobsB5 (by decide) longB5 (by decide +kernel)
end EFL13M33Three.QuadNine.NineRows
