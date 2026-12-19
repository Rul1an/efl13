module
public import EFL13.M33Three.ReciprocalTwoBatchDropSolve
public import EFL13.M33Three.ReciprocalTwoBatchDropPanel
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000
variable {Q : Family} {T : Line} {a b c : Fin 13}


/-- Only three of the shorter panels are required in addition to two known full ones. -/
theorem twentyMix (p443 : SepPanel lev7 4 4 3) (v444 : SepPanel lev6 4 4 4)
    (w444 : SepPanel lev5 4 4 4) (p553 : Panel lev6 5 5 3) (p555 : Panel lev4 5 5 5)
    (lin : Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 20) : Colorable Q := by
  obtain ⟨_,u,li,sm,top⟩ := full20 lin sz cap t
  apply of_completion
  rcases window20 li sm top u with done|⟨D,x,y,z,h,m,_,no⟩
  · exact done
  have q : LL.Space (completion Q) := ⟨sm,li,covers_completion _⟩
  have ca := (rowLaw60 q h.mem (show x ∈ D by simp [h.shape])).2
  have cb := (rowLaw60 q h.mem (show y ∈ D by simp [h.shape])).2
  have cc := (rowLaw60 q h.mem (show z ∈ D by simp [h.shape])).2
  simp only [remaining60,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  rcases m with m|m|m|m|m|m
  · obtain ⟨i,j,k,r⟩ := m
    exact finishSep q top h (by omega) (by omega) (by omega : 4 ≤ _) stage7 p443 r (by omega) (by omega)
  · obtain ⟨i,j,k,r⟩ := m
    exact (no (fullTwentyAt q top h stage6 p553 r i j k)).elim
  · obtain ⟨i,j,k,r⟩ := m
    obtain ⟨N,n,g,w,b',c',e⟩ := dropPanel q top h stage7 p443 r (by omega) j k
    exact dropSolve q top h (by omega) (by omega) n g w b' c' e
  · obtain ⟨i,j,k,r⟩ := m
    exact finishSep q top h (by omega) (by omega) (by omega : 4 ≤ _) stage6 v444 r (by omega) (by omega)
  · obtain ⟨i,j,k,r⟩ := m
    obtain ⟨N,n,g,w,b',c',e⟩ := dropPanel q top h stage5 w444 r (by omega) j k
    exact dropSolve q top h (by omega) (by omega) n g w b' c' e
  obtain ⟨i,j,k,r⟩ := m
  exact (no (fullTwentyAt q top h stage4 p555 r i j k)).elim

end EFL13M33Three.QuadNine.Walk10
