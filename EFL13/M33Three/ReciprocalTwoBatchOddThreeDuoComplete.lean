module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoJ5K012
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoJ5K021
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoJ5K102
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoJ5K130
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoJ5K211
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoJ5K220
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoJ5K301
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoJ5K310
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoJ5K400
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoJ9K012
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoJ9K021
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoJ9K102
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoJ9K130
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoJ9K211
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoJ9K220
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoJ9K301
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoJ9K310
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoJ9K400
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo
set_option maxHeartbeats 4800000

theorem done5 : Last w5 8 p5 := by
  intro d q z h
  simp only [Peak,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact J5K012.solved
  · exact J5K021.solved
  · exact J5K102.solved
  · exact J5K130.solved
  · exact J5K211.solved
  · exact J5K220.solved
  · exact J5K301.solved
  · exact J5K310.solved
  · exact J5K400.solved

theorem done9 : Last w9 3 p9 := by
  intro d q z h
  simp only [Peak,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact J9K012.solved
  · exact J9K021.solved
  · exact J9K102.solved
  · exact J9K130.solved
  · exact J9K211.solved
  · exact J9K220.solved
  · exact J9K301.solved
  · exact J9K310.solved
  · exact J9K400.solved

theorem cellsComplete : CellsOK := ofLast done5 done9
end EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo
