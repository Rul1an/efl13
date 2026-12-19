module
public import EFL13.Rank5Local.K8Reference
public import EFL13.Rank5Local.K8ColourFast
@[expose] public section
/-! # K₈ met drie ongebruikte ankers: de twee canonieke sleutels (53 lijnen) -/
namespace EFLK8ThreeUnused
open Finset EFLK8Packing EFLK8AnchorAction

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def dstI  : List Nat := [138420225, 33816768, 0, 0]
def dstII : List Nat := [138420225, 75497730, 0, 0]

def witI : List (Nat × Fin 13) := [(31,0),(36,5),(40,4),(48,2),(68,6),(72,3),(80,9),(97,1),(132,1),
  (136,5),(144,7),(160,6),(194,4),(260,4),(264,6),(272,10),(288,9),(320,5),(385,2),(516,7),(520,2),
  (528,4),(544,0),(576,10),(640,8),(770,1),(1028,8),(1032,1),(1040,12),(1056,10),(1088,0),(1152,11),
  (1280,7),(1537,3),(2052,3),(2056,7),(2064,5),(2080,8),(2112,11),(2176,0),(2304,12),(2560,6),
  (3074,2),(4100,2),(4104,8),(4112,11),(4130,3),(4160,7),(4224,12),(4352,0),(4608,9),(5120,5),(6145,4)]

def witII : List (Nat × Fin 13) := [(31,0),(36,2),(40,10),(48,4),(68,3),(72,9),(80,2),(97,1),(132,4),
  (136,12),(144,5),(162,3),(192,6),(260,1),(264,11),(272,6),(288,5),(322,4),(385,2),(516,6),(520,7),
  (528,10),(544,0),(576,12),(640,9),(768,8),(1028,5),(1032,8),(1040,1),(1056,7),(1088,0),(1152,11),
  (1280,10),(1537,3),(2052,7),(2056,2),(2064,11),(2080,9),(2112,8),(2176,0),(2304,12),(2562,1),
  (3072,6),(4100,8),(4104,6),(4112,3),(4128,11),(4160,10),(4224,7),(4352,0),(4608,5),(5122,2),
  (6145,4)]

def look (w : List (Nat × Fin 13)) (m : Nat) : Fin 13 := ((w.find? (·.1 == m)).map Prod.snd).getD 0

/-- Elke lijn van de familie staat in de getuige. Zonder dit zou `look` stil 0 teruggeven. -/
theorem coveredI  : (lines dstI).all (fun m => witI.any (·.1 == m)) = true := by decide +kernel
theorem coveredII : (lines dstII).all (fun m => witII.any (·.1 == m)) = true := by decide +kernel
theorem countI  : (lines dstI).length = 53 := by decide +kernel
theorem countII : (lines dstII).length = 53 := by decide +kernel

theorem colI : EFL13Completion.Colorable (family dstI) :=
  sound dstI ((lines dstI).map (look witI)) (by simp) (by decide +kernel)

theorem colII : EFL13Completion.Colorable (family dstII) :=
  sound dstII ((lines dstII).map (look witII)) (by simp) (by decide +kernel)

/-- De twee doelen in de volgorde van de normaalvorm: lege rijen eerst. -/
def swap02 : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)

theorem colI'  : EFL13Completion.Colorable (family (reorder swap02 dstI)) :=
  color_anchors swap02 (by decide) colI
theorem colII' : EFL13Completion.Colorable (family (reorder swap02 dstII)) :=
  color_anchors swap02 (by decide) colII

end EFLK8ThreeUnused
