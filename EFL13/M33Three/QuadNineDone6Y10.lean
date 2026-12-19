module
public import EFL13.M33Three.QuadNinePal6Y10B00
public import EFL13.M33Three.QuadNinePal6Y10B01
public import EFL13.M33Three.QuadNinePal6Y10B02
public import EFL13.M33Three.QuadNinePal6Y10B03
public import EFL13.M33Three.QuadNineBound6Y10
@[expose] public section
namespace EFL13M33Three.QuadNine.Pack6.Y10
open Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 16384
theorem solved : UniversalSix [26, 104, 176, 196, 292, 336, 392] := by
  apply universal covered
  intro B h
  simp only [words,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,_,ok0⟩
  · exact ⟨_,_,ok1⟩
  · exact ⟨_,_,ok2⟩
  · exact ⟨_,_,ok3⟩
  · exact ⟨_,_,ok4⟩
  · exact ⟨_,_,ok5⟩
  · exact ⟨_,_,ok6⟩
  · exact ⟨_,_,ok7⟩
  · exact ⟨_,_,ok8⟩
  · exact ⟨_,_,ok9⟩
  · exact ⟨_,_,ok10⟩
  · exact ⟨_,_,ok11⟩
  · exact ⟨_,_,ok12⟩
  · exact ⟨_,_,ok13⟩
  · exact ⟨_,_,ok14⟩
  · exact ⟨_,_,ok15⟩
  · exact ⟨_,_,ok16⟩
  · exact ⟨_,_,ok17⟩
  · exact ⟨_,_,ok18⟩
  · exact ⟨_,_,ok19⟩
end EFL13M33Three.QuadNine.Pack6.Y10
