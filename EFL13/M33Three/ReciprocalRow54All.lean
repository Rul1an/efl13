module
public import EFL13.M33Three.ReciprocalRow54B00
public import EFL13.M33Three.ReciprocalRow54B01
public import EFL13.M33Three.ReciprocalRow54B02
public import EFL13.M33Three.ReciprocalRow54B03
public import EFL13.M33Three.ReciprocalRow54B04
public import EFL13.M33Three.ReciprocalRow54B05
public import EFL13.M33Three.ReciprocalRow54B06
public import EFL13.M33Three.ReciprocalRow54B07
public import EFL13.M33Three.ReciprocalRow54B08
public import EFL13.M33Three.ReciprocalRow54B09
public import EFL13.M33Three.ReciprocalRow54B10
public import EFL13.M33Three.ReciprocalRow54B11
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook.Seven
theorem layerList : seconds = [(10, 80), (10, 96), (18, 40), (18, 72), (18, 96), (24, 34), (24, 66), (24, 96), (34, 72), (34, 80), (40, 66), (40, 80)] := by decide +kernel
theorem full : Layers := by
  intro r m
  rw [layerList] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact zip_ok row0
  · exact zip_ok row1
  · exact zip_ok row2
  · exact zip_ok row3
  · exact zip_ok row4
  · exact zip_ok row5
  · exact zip_ok row6
  · exact zip_ok row7
  · exact zip_ok row8
  · exact zip_ok row9
  · exact zip_ok row10
  · exact zip_ok row11
end EFL13M33Three.Outside.SmallBook.Seven
