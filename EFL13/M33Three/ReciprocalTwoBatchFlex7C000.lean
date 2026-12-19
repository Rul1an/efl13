module
public import EFL13.M33Three.ReciprocalSepJoint
public import EFL13.M33Three.ReciprocalEmpty54
public import EFL13.M33Three.ReciprocalTwoBatchBal001
public import EFL13.M33Three.ReciprocalPoolDoneX7433002
public import EFL13.M33Three.ReciprocalPoolDoneX7433003
public import EFL13.M33Three.ReciprocalPoolDoneX7433004
public import EFL13.M33Three.ReciprocalPoolDoneX7433005
public import EFL13.M33Three.ReciprocalPoolDoneX7433006
public import EFL13.M33Three.ReciprocalTwoBatchBal007
public import EFL13.M33Three.ReciprocalTwoBatchBal008
public import EFL13.M33Three.ReciprocalTwoBatchBal009
public import EFL13.M33Three.ReciprocalTwoBatchBal010
public import EFL13.M33Three.ReciprocalTwoBatchBal011
public import EFL13.M33Three.ReciprocalTwoBatchBal012
public import EFL13.M33Three.ReciprocalTwoBatchBal013
public import EFL13.M33Three.ReciprocalTwoBatchBal014
public import EFL13.M33Three.ReciprocalTwoBatchBal015
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
def portion7C000 : Layer := [[7, 25, 42, 52, 76, 82, 97], [7, 25, 42, 52, 82, 97, 140], [7, 25, 42, 52, 82, 97, 385], [7, 25, 42, 52, 82, 97, 388], [7, 25, 42, 52, 82, 97, 896], [7, 25, 42, 52, 97, 146, 196], [7, 25, 42, 52, 97, 146, 268], [7, 25, 42, 52, 97, 146, 324], [7, 25, 42, 52, 97, 146, 385], [7, 25, 42, 52, 97, 146, 448], [7, 25, 42, 52, 97, 146, 769], [7, 25, 42, 52, 97, 146, 772], [7, 25, 42, 52, 97, 146, 832], [7, 25, 42, 52, 97, 194, 324], [7, 25, 42, 52, 97, 194, 336], [7, 25, 42, 52, 97, 194, 385]]
theorem portion7C000v433 : SepPanel portion7C000 4 3 3 := by
  intro r h
  simp only [portion7C000,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SepEntry.ofEntryAtLeastThree Forbid.Size5.e7433000 (by decide) (by decide)
  · exact BalX001.sep3
  · exact SepEntry.ofEntryAtLeastThree X7433002.verified (by decide) (by decide)
  · exact SepEntry.ofEntryAtLeastThree X7433003.verified (by decide) (by decide)
  · exact SepEntry.ofEntryAtLeastThree X7433004.verified (by decide) (by decide)
  · exact SepEntry.ofEntryAtLeastThree X7433005.verified (by decide) (by decide)
  · exact SepEntry.ofEntryAtLeastThree X7433006.verified (by decide) (by decide)
  · exact BalX007.sep3
  · exact BalX008.sep3
  · exact BalX009.sep3
  · exact BalX010.sep3
  · exact BalX011.sep3
  · exact BalX012.sep3
  · exact BalX013.sep3
  · exact BalX014.sep3
  · exact BalX015.sep3
theorem portion7C000v443 : SepPanel portion7C000 4 4 3 := by
  intro r h
  simp only [portion7C000,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reuseLast Forbid.Size5.e7433000 (by decide)
  · exact BalX001.sep4
  · exact reuseLast X7433002.verified (by decide)
  · exact reuseLast X7433003.verified (by decide)
  · exact reuseLast X7433004.verified (by decide)
  · exact reuseLast X7433005.verified (by decide)
  · exact reuseLast X7433006.verified (by decide)
  · exact BalX007.sep4
  · exact BalX008.sep4
  · exact BalX009.sep4
  · exact BalX010.sep4
  · exact BalX011.sep4
  · exact BalX012.sep4
  · exact BalX013.sep4
  · exact BalX014.sep4
  · exact BalX015.sep4
end EFL13M33Three.QuadNine.Walk10
