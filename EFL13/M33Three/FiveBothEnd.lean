module
public import EFL13.M33Three.FiveBothRoute
public import EFL13.M33Three.FourD5K00G00
public import EFL13.M33Three.FourD5K01G00
public import EFL13.M33Three.FourD5K02G00
public import EFL13.M33Three.FourD5K03G00
public import EFL13.M33Three.FourD5K04G00
public import EFL13.M33Three.FourD5K05G00
public import EFL13.M33Three.FourD5K06G00
public import EFL13.M33Three.FourD5K07G00
public import EFL13.M33Three.FourD5K08G00
public import EFL13.M33Three.FourD5K09G00
public import EFL13.M33Three.FourD5K10G00
public import EFL13.M33Three.FourD5K11G00
public import EFL13.M33Three.FourD5K12G00
public import EFL13.M33Three.FourD5K13G00
public import EFL13.M33Three.FourD5K14G00

@[expose] public section
namespace EFL13M33Three.FiveBoth
open EFL13Geometry EFL13Completion Outside Outside.Regular TenLinkedGrowth
theorem books : AllBooks := by
  intro s hs
  simp only [layer5_4,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨FourD5K00.core,by decide +kernel,FourD5K00.colour⟩
  · exact ⟨FourD5K01.core,by decide +kernel,FourD5K01.colour⟩
  · exact ⟨FourD5K02.core,by decide +kernel,FourD5K02.colour⟩
  · exact ⟨FourD5K03.core,by decide +kernel,FourD5K03.colour⟩
  · exact ⟨FourD5K04.core,by decide +kernel,FourD5K04.colour⟩
  · exact ⟨FourD5K05.core,by decide +kernel,FourD5K05.colour⟩
  · exact ⟨FourD5K06.core,by decide +kernel,FourD5K06.colour⟩
  · exact ⟨FourD5K07.core,by decide +kernel,FourD5K07.colour⟩
  · exact ⟨FourD5K08.core,by decide +kernel,FourD5K08.colour⟩
  · exact ⟨FourD5K09.core,by decide +kernel,FourD5K09.colour⟩
  · exact ⟨FourD5K10.core,by decide +kernel,FourD5K10.colour⟩
  · exact ⟨FourD5K11.core,by decide +kernel,FourD5K11.colour⟩
  · exact ⟨FourD5K12.core,by decide +kernel,FourD5K12.colour⟩
  · exact ⟨FourD5K13.core,by decide +kernel,FourD5K13.colour⟩
  · exact ⟨FourD5K14.core,by decide +kernel,FourD5K14.colour⟩
theorem cut {Q : Family} (lin : Linear Q) (t : count Q 3 = 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (r : Last.Remainder Q) (no : ¬ Colorable Q) : Rest Q :=
  seven_of_books books lin t sz cap r no
end EFL13M33Three.FiveBoth
