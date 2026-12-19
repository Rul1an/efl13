module
public import EFL13.M33Three.FourRepairPick
public import EFL13.M33Three.FourRepairFinish
@[expose] public section
namespace EFL13M33Three.FourRepair
open EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular
variable {Q : Family} {T : Line} {a b c x y : Fin 13}

variable {u v : Fin 13} {L : Line}
theorem safe_three (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (eq : T = {a,b,c}) (xt : x ∉ T) (ut : u ∉ T) (vt : v ∉ T)
    (ux : u ≠ x) (vx : v ≠ x) (uv : u ≠ v) :
    SeparateLines {({a,x} : Line),({b,u} : Line),({c,v} : Line)} := by
  intro M hm N hn ne
  simp only [eq,mem_insert,mem_singleton] at xt ut vt hm hn
  rw [disjoint_left]
  intro z zm zn
  grind

theorem safe_four (lin : Linear Q) (ht : T ∈ tri Q)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (eq : T = {a,b,c}) (xa : x ∈ adj Q a) (yt : y ∉ T) (ut : u ∉ T) (vt : v ∉ T)
    (ux : u ≠ x) (vx : v ≠ x) (yu : y ≠ u) (yv : y ≠ v) (uv : u ≠ v)
    (l : L ∈ through (core Q T) a)
    (yl : y ∉ L.erase a) (ul : u ∉ L.erase a) (vl : v ∉ L.erase a) :
    SeparateLines {L,({x,y} : Line),({b,u} : Line),({c,v} : Line)} := by
  have atT : a ∈ T := by simp [eq]
  have bt : b ∈ T := by simp [eq]
  have ct : c ∈ T := by simp [eq]
  obtain ⟨t,al,ne⟩ := row_mem atT l
  have xt := excluded lin xa ht atT
  have xl := excluded lin xa t al
  have d := punctured_disjoint lin a (mem_filter.mp t).1 (mem_filter.mp ht).1 al atT ne
  have bl : b ∉ L := fun m => disjoint_left.mp d (mem_erase.mpr ⟨ab.symm,m⟩)
    (mem_erase.mpr ⟨ab.symm,bt⟩)
  have cl : c ∉ L := fun m => disjoint_left.mp d (mem_erase.mpr ⟨ac.symm,m⟩)
    (mem_erase.mpr ⟨ac.symm,ct⟩)
  intro M hm N hn diff
  simp only [mem_insert,mem_singleton] at hm hn
  simp only [mem_erase] at yl ul vl
  rw [disjoint_left]
  intro z zm zn
  grind
end EFL13M33Three.FourRepair
