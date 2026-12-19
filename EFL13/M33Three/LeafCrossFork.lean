module
public import EFL13.M33Three.LeafCrossTwin
@[expose] public section
namespace EFL13M33Three.Cross.Norm
open Finset EFL13Geometry EFL13Completion EFLFan Grid Outside
open Outside.Regular.Leaf

def cores : List (List Nat) := [
  [37, 25, 22, 42, 76, 112],
  [1153, 25, 22, 42, 76, 112],
  [1089, 25, 22, 42, 76, 112],
  [1216, 35, 21, 26, 44, 304],
  [1120, 35, 21, 26, 44, 176],
  [1096, 35, 21, 26, 44, 176],
  [1030, 35, 21, 26, 44, 112],
  [1029, 1034, 19, 28, 112, 400],
  [1029, 1034, 19, 52, 88, 400],
  [1029, 1042, 11, 44, 200, 776],
  [1027, 1156, 25, 42, 76, 112],
  [1027, 1060, 25, 42, 76, 112],
  [1027, 1036, 49, 82, 148, 280],
  [1027, 1044, 41, 74, 140, 776],
  [1027, 1216, 21, 26, 44, 304],
  [1027, 1120, 21, 26, 44, 176],
  [1027, 1104, 21, 26, 44, 176],
  [1027, 1096, 21, 26, 44, 176],
  [1089, 1154, 21, 26, 44, 304],
  [1057, 1090, 21, 26, 44, 176],
  [1033, 1090, 21, 26, 44, 176],
  [1033, 1058, 21, 26, 44, 112],
  [1033, 1030, 21, 26, 44, 112],
  [1057, 1216, 19, 14, 276, 536],
  [1057, 1104, 19, 14, 148, 280],
  [1033, 1120, 19, 14, 148, 280],
  [1033, 1072, 19, 14, 84, 152],
  [1057, 1096, 19, 14, 148, 280],
  [1029, 1064, 19, 14, 84, 152],
  [1057, 1090, 19, 14, 148, 280],
  [1033, 1058, 19, 14, 84, 152],
  [1216, 1792, 11, 21, 38, 56],
  [1120, 1408, 11, 21, 38, 56],
  [1104, 1184, 11, 21, 38, 56],
  [1036, 1216, 11, 21, 38, 56],
  [1036, 1120, 11, 21, 38, 56],
  [1092, 1160, 11, 21, 38, 56],
  [1048, 1120, 7, 137, 266, 524],
  [1044, 1120, 7, 137, 266, 524],
  [1044, 1064, 7, 73, 138, 268],
  [1042, 1036, 11, 21, 38, 56],
  [1042, 1060, 7, 73, 138, 268]]

def CoreTables := ∀ t ∈ cores, Frame.Cert 3 2 t

/-- Only geometric normalization, without any colouring assumption. -/
def CoreNF := ∀ (Q : Family) (x y z : P), Linear Q → x ≠ y → x ≠ z → y ≠ z →
  ({x,y,z} : Line) ∈ tri Q → (rest Q x y).card = 6 →
  (∀ p, degree Q p ≤ 4) → degree Q z ≤ 3 → ¬ Companions Q x y z →
  ∃ g : Frame, g.x = x ∧ g.y = y ∧ g.z = z ∧ ∃ t ∈ cores, g.Models Q t

variable {Q : Family}

theorem twelveViaCores (rect : RectCatalog) (double : DoubleTables)
    (tables : CoreTables) (nf : CoreNF) (lin : Linear Q)
    (lo : ∀ L ∈ Q, 2 ≤ L.card) (hi : ∀ L ∈ Q, L.card ≤ 3)
    (t : count Q 3 = 12) : Colorable Q := by
  by_contra no
  obtain ⟨x,y,hub,ls,top,best,n⟩ := twelve rect lin lo hi t no
  apply no
  rcases List.mem_cons.mp ls with eq | tail
  · obtain ⟨a,b⟩ := Prod.mk.inj eq
    exact fiveThree double lin lo hi hub.1 hub.2.1 a b top best (by omega)
  rcases List.mem_cons.mp tail with eq | last
  · obtain ⟨a,b⟩ := Prod.mk.inj eq
    exact fourFour lin lo hi hub.1 hub.2.1 a b top (by omega)
  obtain ⟨dx,dy⟩ := Prod.mk.inj (List.mem_singleton.mp last)
  obtain ⟨xy,⟨T,m,i,j⟩,_⟩ := hub
  obtain ⟨z,xz,yz,rfl⟩ := third (mem_filter.mp m).2 i j xy
  have cap : degree Q z ≤ 3 := by
    by_contra! h
    have hz : OrderedHubs Q x z := ⟨xz,⟨_,m,by simp,by simp⟩,by omega,top z⟩
    have := best x z hz rfl
    omega
  have six : (rest Q x y).card = 6 := by omega
  by_cases both : Companions Q x y z
  · exact twoExtra double lin lo hi xy xz yz m dx dy cap six both
  obtain ⟨g,gx,gy,gz,ts,h,modl⟩ :=
    nf Q x y z lin xy xz yz m six (fun v => (top v).trans dx.le) cap both
  have pivot : g.pivot ∈ tri Q := by rw [Frame.pivot,gx,gy,gz];exact m
  have sp : g.Space Q := ⟨lin,lo,hi,(mem_filter.mp pivot).1⟩
  apply sp.rectModel modl (tables ts h)
  intro k
  apply limbN pivot
  cases k
  · change degree Q g.x = 4
    rw [gx,dx]
  · change degree Q g.y = 3
    rw [gy,dy]

end EFL13M33Three.Cross.Norm
