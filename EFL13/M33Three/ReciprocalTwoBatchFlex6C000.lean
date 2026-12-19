module
public import EFL13.M33Three.ReciprocalSepJoint
public import EFL13.M33Three.ReciprocalPoolDoneX6443000
public import EFL13.M33Three.ReciprocalPoolDoneX6443001
public import EFL13.M33Three.ReciprocalTwoBatchPair6443002
public import EFL13.M33Three.ReciprocalTwoBatchPair6444002
public import EFL13.M33Three.ReciprocalTwoBatchPair6443003
public import EFL13.M33Three.ReciprocalTwoBatchPair6444003
public import EFL13.M33Three.ReciprocalTwoBatchPair6443004
public import EFL13.M33Three.ReciprocalTwoBatchPair6444004
public import EFL13.M33Three.ReciprocalTwoBatchPair6443005
public import EFL13.M33Three.ReciprocalTwoBatchPair6444005
public import EFL13.M33Three.ReciprocalTwoBatchPair6443006
public import EFL13.M33Three.ReciprocalTwoBatchPair6444006
public import EFL13.M33Three.ReciprocalTwoBatchPair6443007
public import EFL13.M33Three.ReciprocalTwoBatchPair6444007
public import EFL13.M33Three.ReciprocalTwoBatchPair6443008
public import EFL13.M33Three.ReciprocalTwoBatchPair6444008
public import EFL13.M33Three.ReciprocalTwoBatchPair6443009
public import EFL13.M33Three.ReciprocalTwoBatchPair6444009
public import EFL13.M33Three.ReciprocalTwoBatchPair6443010
public import EFL13.M33Three.ReciprocalTwoBatchPair6444010
public import EFL13.M33Three.ReciprocalTwoBatchPair6443011
public import EFL13.M33Three.ReciprocalTwoBatchPair6444011
public import EFL13.M33Three.ReciprocalTwoBatchPair6443012
public import EFL13.M33Three.ReciprocalTwoBatchPair6444012
public import EFL13.M33Three.ReciprocalTwoBatchPair6443013
public import EFL13.M33Three.ReciprocalTwoBatchPair6444013
public import EFL13.M33Three.ReciprocalPoolDoneX6443014
public import EFL13.M33Three.ReciprocalTwoBatchPair6443015
public import EFL13.M33Three.ReciprocalTwoBatchPair6444015
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
def portion6C000 : Layer := [[7, 25, 42, 52, 82, 97], [7, 25, 42, 52, 97, 146], [7, 25, 42, 52, 97, 194], [7, 25, 42, 52, 97, 385], [7, 25, 42, 52, 97, 386], [7, 25, 42, 52, 97, 448], [7, 25, 42, 52, 97, 896], [7, 25, 42, 52, 193, 322], [7, 25, 42, 52, 193, 352], [7, 25, 42, 52, 193, 769], [7, 25, 42, 52, 193, 770], [7, 25, 42, 52, 193, 800], [7, 25, 42, 52, 193, 832], [7, 25, 42, 84, 97, 146], [7, 25, 42, 84, 97, 385], [7, 25, 42, 84, 97, 386]]
theorem portion6C000v443 : SepPanel portion6C000 4 4 3 := by
  intro r h
  simp only [portion6C000,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SepEntry.ofEntryAtLeastThree X6443000.verified (by decide) (by decide)
  · exact SepEntry.ofEntryAtLeastThree X6443001.verified (by decide) (by decide)
  · exact PairX63002.sep
  · exact PairX63003.sep
  · exact PairX63004.sep
  · exact PairX63005.sep
  · exact PairX63006.sep
  · exact PairX63007.sep
  · exact PairX63008.sep
  · exact PairX63009.sep
  · exact PairX63010.sep
  · exact PairX63011.sep
  · exact PairX63012.sep
  · exact PairX63013.sep
  · exact SepEntry.ofEntryAtLeastThree X6443014.verified (by decide) (by decide)
  · exact PairX63015.sep
theorem portion6C000v444 : SepPanel portion6C000 4 4 4 := by
  intro r h
  simp only [portion6C000,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reuseLast X6443000.verified (by decide)
  · exact reuseLast X6443001.verified (by decide)
  · exact PairX64002.sep
  · exact PairX64003.sep
  · exact PairX64004.sep
  · exact PairX64005.sep
  · exact PairX64006.sep
  · exact PairX64007.sep
  · exact PairX64008.sep
  · exact PairX64009.sep
  · exact PairX64010.sep
  · exact PairX64011.sep
  · exact PairX64012.sep
  · exact PairX64013.sep
  · exact reuseLast X6443014.verified (by decide)
  · exact PairX64015.sep
end EFL13M33Three.QuadNine.Walk10
