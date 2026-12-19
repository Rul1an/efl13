module
public import EFL13.M33Three.QuadNineDone6Y00
public import EFL13.M33Three.QuadNineDone6Y01
public import EFL13.M33Three.QuadNineDone6Y02
public import EFL13.M33Three.QuadNineDone6Y03
public import EFL13.M33Three.QuadNineDone6Y04
public import EFL13.M33Three.QuadNineDone6Y05
public import EFL13.M33Three.QuadNineDone6Y06
public import EFL13.M33Three.QuadNineDone6Y07
public import EFL13.M33Three.QuadNineDone6Y08
public import EFL13.M33Three.QuadNineDone6Y09
public import EFL13.M33Three.QuadNineDone6Y10
public import EFL13.M33Three.QuadNineDone6Y11
public import EFL13.M33Three.QuadNineDone6Y12
public import EFL13.M33Three.QuadNineDone6Y13
public import EFL13.M33Three.QuadNineDone6Y14
public import EFL13.M33Three.QuadNineDone6Y15
public import EFL13.M33Three.QuadNineDone6Y16
public import EFL13.M33Three.QuadNineDone6Y17
public import EFL13.M33Three.QuadNineDone6Y18
public import EFL13.M33Three.QuadNineDone6Y19
public import EFL13.M33Three.QuadNineDone6Y20
public import EFL13.M33Three.QuadNineDone6Y21
public import EFL13.M33Three.QuadNineDone6Y22
public import EFL13.M33Three.QuadNineDone6Y23
public import EFL13.M33Three.QuadNineDone6Y24
public import EFL13.M33Three.QuadNineDone6Y25
public import EFL13.M33Three.QuadNineDone6Y26
public import EFL13.M33Three.QuadNineDone6Y27
public import EFL13.M33Three.QuadNineDone6Y28
public import EFL13.M33Three.QuadNineDone6Y29
public import EFL13.M33Three.QuadNineDone6Y30
public import EFL13.M33Three.QuadNineDone6Y31
public import EFL13.M33Three.QuadNineDone6Y32
public import EFL13.M33Three.QuadNineDone6Y33
public import EFL13.M33Three.QuadNineDone6Y34
public import EFL13.M33Three.QuadNineDone6Y35
public import EFL13.M33Three.QuadNineDone6Y36
public import EFL13.M33Three.QuadNineDone6Y37
public import EFL13.M33Three.QuadNineDone6Y38
public import EFL13.M33Three.QuadNineDone6Y39
public import EFL13.M33Three.QuadNineDone6Y40
public import EFL13.M33Three.QuadNineStage7Y
@[expose] public section
namespace EFL13M33Three.QuadNine
open LL Walk8 EFL13Completion
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192
theorem Quad.allSeven {F : Finset Line} {L : Line} (S : Quad F L)
    (n : (outer F L).card = 7) : Colorable F := by
  apply S.viaFlex n (stage7 S)
  intro t g
  simp only [lev7,List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Pack6.Y00.solved.toFlex
  · exact Pack6.Y01.solved.toFlex
  · exact Pack6.Y02.solved.toFlex
  · exact Pack6.Y03.solved.toFlex
  · exact Pack6.Y04.solved.toFlex
  · exact Pack6.Y05.solved.toFlex
  · exact Pack6.Y06.solved.toFlex
  · exact Pack6.Y07.solved.toFlex
  · exact Pack6.Y08.solved.toFlex
  · exact Pack6.Y09.solved.toFlex
  · exact Pack6.Y10.solved.toFlex
  · exact Pack6.Y11.solved.toFlex
  · exact Pack6.Y12.solved.toFlex
  · exact Pack6.Y13.solved
  · exact Pack6.Y14.solved.toFlex
  · exact Pack6.Y15.solved.toFlex
  · exact Pack6.Y16.solved.toFlex
  · exact Pack6.Y17.solved.toFlex
  · exact Pack6.Y18.solved.toFlex
  · exact Pack6.Y19.solved.toFlex
  · exact Pack6.Y20.solved.toFlex
  · exact Pack6.Y21.solved.toFlex
  · exact Pack6.Y22.solved.toFlex
  · exact Pack6.Y23.solved.toFlex
  · exact Pack6.Y24.solved.toFlex
  · exact Pack6.Y25.solved.toFlex
  · exact Pack6.Y26.solved.toFlex
  · exact Pack6.Y27.solved.toFlex
  · exact Pack6.Y28.solved.toFlex
  · exact Pack6.Y29.solved.toFlex
  · exact Pack6.Y30.solved.toFlex
  · exact Pack6.Y31.solved.toFlex
  · exact Pack6.Y32.solved.toFlex
  · exact Pack6.Y33.solved.toFlex
  · exact Pack6.Y34.solved.toFlex
  · exact Pack6.Y35.solved.toFlex
  · exact Pack6.Y36.solved.toFlex
  · exact Pack6.Y37.solved.toFlex
  · exact Pack6.Y38.solved.toFlex
  · exact Pack6.Y39.solved.toFlex
  · exact Pack6.Y40.solved.toFlex
end EFL13M33Three.QuadNine
