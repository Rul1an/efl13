module
public import EFL13.M33Three.TenLinkedThreeRoute
public import EFL13.M33Three.TenTriangle53R02.FastConclusion
public import EFL13.M33Three.TenTriangle53R00.FastConclusion
public import EFL13.M33Three.TenTriangle53R01.FastConclusion
public import EFL13.M33Three.TenTriangle53R04.FastConclusion
public import EFL13.M33Three.TenTriangle53R03.FastConclusion
public import EFL13.M33Three.TenTriangle53R07.FastConclusion
public import EFL13.M33Three.TenTriangle53R06.FastConclusion
public import EFL13.M33Three.TenTriangle53R05.FastConclusion

@[expose] public section

namespace EFL13M33Three.TenLinkedGrowth
open EFL13Geometry EFL13Completion EFL13M33Stars Outside TenTwo
theorem books53 (s : State) (hs : s ∈ roots 5 3) : ThreeBook s := by
  change s ∈ layer5_2 at hs
  simp only [layer5_2,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨TenTriangle53R02.core,by decide +kernel,TenTriangle53R02.colourFast⟩
  · exact ⟨TenTriangle53R03.core,by decide +kernel,TenTriangle53R03.colourFast⟩
  · exact ⟨TenTriangle53R04.core,by decide +kernel,TenTriangle53R04.colourFast⟩
  · exact ⟨TenTriangle53R05.core,by decide +kernel,TenTriangle53R05.colourFast⟩
  · exact ⟨TenTriangle53R06.core,by decide +kernel,TenTriangle53R06.colourFast⟩
  · exact ⟨TenTriangle53R07.core,by decide +kernel,TenTriangle53R07.colourFast⟩
  · exact ⟨TenTriangle53R00.core,by decide +kernel,TenTriangle53R00.colourFast⟩
  · exact ⟨TenTriangle53R01.core,by decide +kernel,TenTriangle53R01.colourFast⟩

theorem physical53 {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    {a b : Fin 13} (h : OrderedHubs Q a b) (da : degree Q a=5) (db : degree Q b=3) : Colorable Q := by
  have mem : (degree Q a,degree Q b) ∈ linkedDegrees := by rw [da,db]; decide
  obtain ⟨s,hs,frame⟩ := normalized lin t h mem
  rw [da,db] at hs
  exact three_book_physical lin t sz cap h (by omega) frame (books53 s hs)
end EFL13M33Three.TenLinkedGrowth
