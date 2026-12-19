module
public import EFL13.M33Three.QuadNinePal6Y36B00
public import EFL13.M33Three.QuadNinePal6Y36B01
public import EFL13.M33Three.QuadNinePal6Y36B02
public import EFL13.M33Three.QuadNinePal6Y36B03
public import EFL13.M33Three.QuadNinePal6Y36B04
public import EFL13.M33Three.QuadNinePal6Y36B05
public import EFL13.M33Three.QuadNineBound6Y36
@[expose] public section
namespace EFL13M33Three.QuadNine.Pack6.Y36
open Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 16384
theorem solved : UniversalSix [112, 148, 168, 193, 280, 292, 322] := by
  apply universal covered
  intro B h
  simp only [words,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact ⟨_,_,ok20⟩
  · exact ⟨_,_,ok21⟩
  · exact ⟨_,_,ok22⟩
  · exact ⟨_,_,ok23⟩
  · exact ⟨_,_,ok24⟩
  · exact ⟨_,_,ok25⟩
  · exact ⟨_,_,ok26⟩
  · exact ⟨_,_,ok27⟩
end EFL13M33Three.QuadNine.Pack6.Y36
