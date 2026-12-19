module
public import EFL13.M33Three.ReciprocalTwoBatchReuse22
public import EFL13.M33Three.QuadNineTapeFinishX25
public import EFL13.M33Three.QuadNineTapeFinishX27
@[expose] public section
namespace EFL13M33Three.QuadNine
open Walk8 Mono39
open EFL13Completion
open EFL13Geometry (Family count)
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
def tapeRows : Layer := [[100, 168, 208, 304, 328, 388],[104, 176, 194, 292, 336, 392]]
def leftSix := leftCore.filter fun r => decide (r ∉ tapeRows)
def readySix := fromCore ++ tapeRows
theorem sizes24 : readySix.Nodup ∧ readySix.length = 24 ∧ leftSix.length = 10 ∧
    leftSix = lev6.filter (fun r => decide (r ∉ readySix)) ∧
    (readySix.all fun r => decide (r ∈ lev6)) = true ∧
    c2.length + c3.length + lev4.length + lev5.length + leftSix.length = 45 := by
  decide +kernel

theorem solved24 : ∀ t ∈ readySix, UniversalShort t := by
  intro t h
  rcases List.mem_append.mp h with h | h
  · exact solvedCore t h
  simp only [tapeRows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact ShortPack.X25.solved
  exact ShortPack.X27.solved

theorem reuse24 (rest : MaxBank 6 leftSix) : MaxBank 6 lev6 := by
  intro t mem
  by_cases known : t ∈ readySix
  · intro T ls tri U valid _ _ _
    obtain ⟨c,W,work,fits,G,ready⟩ :=
      solved24 t known T ls tri U valid.rows valid.sub valid.apart
    exact ofShort work fits G ready
  apply rest t
  rw [sizes24.2.2.2.1]
  exact List.mem_filter.mpr ⟨mem,decide_eq_true known⟩

structure StillNeeded : Prop where
  two : MaxBank 2 c2
  three : MaxBank 3 c3
  four : MaxBank 4 lev4
  five : MaxBank 5 lev5
  six : MaxBank 6 leftSix

theorem unifiedOdd (d : StillNeeded) {F : Family} {L : LL.Line}
    (S : Quad F L) (bound : count F 3 ≤ 17) : Colorable F :=
  fiveBanks d.two d.three ⟨d.four,d.five,reuse24 d.six⟩ S bound

end EFL13M33Three.QuadNine
