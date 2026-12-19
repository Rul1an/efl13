module
public import EFL13.M33Three.ReciprocalSepJoint
public import EFL13.M33Three.ReciprocalPoolDoneX5444000
public import EFL13.M33Three.ReciprocalTwoBatchPair5444001
public import EFL13.M33Three.ReciprocalTwoBatchPair5444002
public import EFL13.M33Three.ReciprocalTwoBatchPair5444003
public import EFL13.M33Three.ReciprocalTwoBatchPair5444004
public import EFL13.M33Three.ReciprocalTwoBatchPair5444005
public import EFL13.M33Three.ReciprocalTwoBatchPair5444006
public import EFL13.M33Three.ReciprocalTwoBatchPair5444007
public import EFL13.M33Three.ReciprocalTwoBatchPair5444008
public import EFL13.M33Three.ReciprocalTwoBatchPair5444009
public import EFL13.M33Three.ReciprocalTwoBatchPair5444010
public import EFL13.M33Three.ReciprocalTwoBatchPair5444011
public import EFL13.M33Three.ReciprocalTwoBatchPair5444012
public import EFL13.M33Three.ReciprocalTwoBatchPair5444013
public import EFL13.M33Three.ReciprocalTwoBatchPair5444014
public import EFL13.M33Three.ReciprocalTwoBatchPair5444015
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
def portion5C000 : Layer := [[7, 25, 42, 52, 97], [7, 25, 42, 52, 193], [7, 25, 42, 52, 448], [7, 25, 42, 84, 97], [7, 25, 42, 84, 146], [7, 25, 42, 84, 161], [7, 25, 42, 84, 194], [7, 25, 42, 84, 224], [7, 25, 42, 84, 385], [7, 25, 42, 84, 386], [7, 25, 42, 84, 416], [7, 25, 42, 84, 896], [7, 25, 42, 97, 385], [7, 25, 42, 97, 386], [7, 25, 42, 97, 388], [7, 25, 42, 97, 896]]
theorem portion5C000v444 : SepPanel portion5C000 4 4 4 := by
  intro r h
  simp only [portion5C000,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SepEntry.ofEntryAtLeastThree X5444000.verified (by decide) (by decide)
  · exact PairX54001.sep
  · exact PairX54002.sep
  · exact PairX54003.sep
  · exact PairX54004.sep
  · exact PairX54005.sep
  · exact PairX54006.sep
  · exact PairX54007.sep
  · exact PairX54008.sep
  · exact PairX54009.sep
  · exact PairX54010.sep
  · exact PairX54011.sep
  · exact PairX54012.sep
  · exact PairX54013.sep
  · exact PairX54014.sep
  · exact PairX54015.sep
end EFL13M33Three.QuadNine.Walk10
