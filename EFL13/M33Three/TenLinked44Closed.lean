module
public import EFL13.M33Three.TenLinkedThreeRoute
public import EFL13.M33Three.TenTriangle44R02.FastConclusion
public import EFL13.M33Three.TenTriangle44R00.FastConclusion
public import EFL13.M33Three.TenTriangle44R01.FastConclusion
public import EFL13.M33Three.TenTriangle44R04.FastConclusion
public import EFL13.M33Three.TenTriangle44R09.FastConclusion
public import EFL13.M33Three.TenTriangle44R06.FastConclusion
public import EFL13.M33Three.TenTriangle44R11.FastConclusion
public import EFL13.M33Three.TenTriangle44R03.FastConclusion
public import EFL13.M33Three.TenTriangle44R07.FastConclusion
public import EFL13.M33Three.TenTriangle44R05.FastConclusion
public import EFL13.M33Three.TenTriangle44R10.FastConclusion
public import EFL13.M33Three.TenTriangle44R08.FastConclusion
public import EFL13.M33Three.TenTriangle44R12.FastConclusion
public import EFL13.M33Three.TenTriangle44R14.FastConclusion
public import EFL13.M33Three.TenTriangle44R13.FastConclusion

@[expose] public section

namespace EFL13M33Three.TenLinkedGrowth
open EFL13Geometry EFL13Completion EFL13M33Stars Outside TenTwo
theorem books44 (s : State) (hs : s ∈ roots 4 4) : ThreeBook s := by
  change s ∈ layer4_3 at hs
  simp only [layer4_3,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨TenTriangle44R02.core,by decide +kernel,TenTriangle44R02.colourFast⟩
  · exact ⟨TenTriangle44R06.core,by decide +kernel,TenTriangle44R06.colourFast⟩
  · exact ⟨TenTriangle44R05.core,by decide +kernel,TenTriangle44R05.colourFast⟩
  · exact ⟨TenTriangle44R11.core,by decide +kernel,TenTriangle44R11.colourFast⟩
  · exact ⟨TenTriangle44R10.core,by decide +kernel,TenTriangle44R10.colourFast⟩
  · exact ⟨TenTriangle44R07.core,by decide +kernel,TenTriangle44R07.colourFast⟩
  · exact ⟨TenTriangle44R08.core,by decide +kernel,TenTriangle44R08.colourFast⟩
  · exact ⟨TenTriangle44R12.core,by decide +kernel,TenTriangle44R12.colourFast⟩
  · exact ⟨TenTriangle44R13.core,by decide +kernel,TenTriangle44R13.colourFast⟩
  · exact ⟨TenTriangle44R09.core,by decide +kernel,TenTriangle44R09.colourFast⟩
  · exact ⟨TenTriangle44R14.core,by decide +kernel,TenTriangle44R14.colourFast⟩
  · exact ⟨TenTriangle44R01.core,by decide +kernel,TenTriangle44R01.colourFast⟩
  · exact ⟨TenTriangle44R00.core,by decide +kernel,TenTriangle44R00.colourFast⟩
  · exact ⟨TenTriangle44R03.core,by decide +kernel,TenTriangle44R03.colourFast⟩
  · exact ⟨TenTriangle44R04.core,by decide +kernel,TenTriangle44R04.colourFast⟩

theorem physical44 {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    {a b : Fin 13} (h : OrderedHubs Q a b) (da : degree Q a=4) (db : degree Q b=4) : Colorable Q := by
  have mem : (degree Q a,degree Q b) ∈ linkedDegrees := by rw [da,db]; decide
  obtain ⟨s,hs,frame⟩ := normalized lin t h mem
  rw [da,db] at hs
  exact three_book_physical lin t sz cap h (by omega) frame (books44 s hs)
end EFL13M33Three.TenLinkedGrowth
