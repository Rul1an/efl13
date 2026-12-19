module
public import EFL13.M33Three.ReciprocalTwoBatchCoreStep
public import EFL13.M33Three.QuadNineLeanCoreFinishX06
public import EFL13.M33Three.QuadNineLeanCoreFinishX07
public import EFL13.M33Three.QuadNineLeanCoreFinishX08
public import EFL13.M33Three.QuadNineLeanCoreFinishX13
@[expose] public section

namespace EFL13M33Three.QuadNine.Step29
open Walk8 Mono39 EFL13Completion
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
def fresh : Layer := [[28, 131, 224, 296, 336, 388], [28, 134, 224, 296, 336, 385], [28, 161, 208, 266, 352, 388], [38, 88, 97, 138, 276, 385]]

theorem checked : ∀ t ∈ fresh, UniversalShort t := by
  intro t h
  simp only [fresh,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ShortPack.C06.solved
  · exact ShortPack.C07.solved
  · exact ShortPack.C08.solved
  · exact ShortPack.C13.solved

def known := universal25 ++ fresh
def tail6 := dropSolved left25 fresh
def tail39 := dropSolved left39 fresh

theorem sizes : known.Nodup ∧ known.length = 29 ∧
    tail6 = dropSolved lev6 known ∧ tail6.length = 5 ∧
    tail39 = dropSolved tail6 [extra39] ∧ tail39.length = 5 ∧
    (known.all fun t => decide (t ∈ lev6)) = true ∧
    c2.length + c3.length + lev4.length + lev5.length + tail6.length = 40 := by
  decide +kernel

theorem mass11 (h : ∀ t ∈ tail39, Entry39 t) : MaximalEleven :=
  massEleven (restore39 checked h)

theorem restore (h : MaxBank 6 tail6) : MaxBank 6 left25 :=
  restoreBank checked h

theorem allSix (h : MaxBank 6 tail6) : MaxBank 6 lev6 :=
  remainingSix (restore h)
end EFL13M33Three.QuadNine.Step29
