module
public import EFL13.M33Three.FiveMoreSheet00
public import EFL13.M33Three.FiveMoreSheet06
public import EFL13.M33Three.FiveMoreSheet12
public import EFL13.M33Three.FiveMoreSheet18
public import EFL13.M33Three.FiveMoreSheet24
public import EFL13.M33Three.FiveMoreSheet30
public import EFL13.M33Three.FiveMoreSheet36
public import EFL13.M33Three.FiveMoreSheet42
public import EFL13.M33Three.FiveMoreSheet48
public import EFL13.M33Three.FiveMoreSheet54
public import EFL13.M33Three.FiveMoreSheet60
public import EFL13.M33Three.FiveMoreSheet66
public import EFL13.M33Three.FiveMoreSheet72

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.More
open EFLOuter8 EFLMask Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem allSheets (k : ℕ) (live : ∃ a ∈ tags, a.2.testBit k) :
    Equipped (sys F67.input) tags gates k := by
  obtain ⟨a,ha,bit⟩ := live
  have bound : ∀ a ∈ tags, a.2 < 2^78 := by decide +kernel
  have hi := below (bound _ ha) bit
  by_cases h0 : k < 6
  · exact block0 k (by omega) h0
  by_cases h6 : k < 12
  · exact block6 k (by omega) h6
  by_cases h12 : k < 18
  · exact block12 k (by omega) h12
  by_cases h18 : k < 24
  · exact block18 k (by omega) h18
  by_cases h24 : k < 30
  · exact block24 k (by omega) h24
  by_cases h30 : k < 36
  · exact block30 k (by omega) h30
  by_cases h36 : k < 42
  · exact block36 k (by omega) h36
  by_cases h42 : k < 48
  · exact block42 k (by omega) h42
  by_cases h48 : k < 54
  · exact block48 k (by omega) h48
  by_cases h54 : k < 60
  · exact block54 k (by omega) h54
  by_cases h60 : k < 66
  · exact block60 k (by omega) h60
  by_cases h66 : k < 72
  · exact block66 k (by omega) h66
  exact block72 k (by omega) hi
end EFL13M33Three.Vacancy.Flex.More
