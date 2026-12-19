module
public import EFL13.M33Three.QuadNineHidden
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
structure Wheel (D M : Line) (p : Lab) (u : Shade) (f : Point → Line) : Prop where
  edge : ∀ x ∈ M, x ∈ f x ∧ f x ⊆ M ∧ (f x).card = 2
  inj : Set.InjOn f (↑M : Set Point)
  safe : ∀ x ∈ M, x ∈ D → middle p (f x) ≠ u

theorem turn {D : Line} (x y z : Point) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : x ∈ D → middle p {x,y} ≠ u)
    (b : y ∈ D → middle p {y,z} ≠ u)
    (c : z ∈ D → middle p {z,x} ≠ u) :
    ∃ f, Wheel D {x,y,z} p u f := by
  let f (i : Point) : Line := if i=x then {x,y} else if i=y then {y,z} else {z,x}
  have fx : f x = {x,y} := by simp [f]
  have fy : f y = {y,z} := by simp [f,xy.symm]
  have fz : f z = {z,x} := by simp [f,xz.symm,yz.symm]
  have nxy : f x ≠ f y := by
    intro eq
    have m : x ∈ f y := eq ▸ (show x ∈ f x by simp [fx])
    simp [fy,xy,xz] at m
  have nyz : f y ≠ f z := by
    intro eq
    have m : y ∈ f z := eq ▸ (show y ∈ f y by simp [fy])
    simp [fz,yz,xy.symm] at m
  have nzx : f z ≠ f x := by
    intro eq
    have m : z ∈ f x := eq ▸ (show z ∈ f z by simp [fz])
    simp [fx,xz.symm,yz.symm] at m
  refine ⟨f,?_,?_,?_⟩
  · simp [fx,fy,fz,xy,xz.symm,yz,insert_subset_iff]
  · intro i hi j hj
    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | exact fun _ => rfl | exact fun e => (nxy e).elim | exact fun e => (nyz e).elim |
        exact fun e => (nzx e).elim | exact fun e => (nxy e.symm).elim |
        exact fun e => (nyz e.symm).elim | exact fun e => (nzx e.symm).elim
  · simpa [fx,fy,fz] using And.intro a (And.intro b c)

theorem spin {D : Line} (lab : Set.InjOn p (↑(outside L) : Set Point))
    (protect : ∀ e : Line, e ⊆ D → e.card = 2 → middle p e ≠ u)
    (sub : M ⊆ outside L) (size : M.card = 3) : ∃ f, Wheel D M p u f := by
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp size
  have one {i j k : Point} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (si : i ∈ outside L) (sj : j ∈ outside L) (sk : k ∈ outside L)
      (a : middle p {i,j} = u) : middle p {j,k} ≠ u := by
    intro b
    have eq := mid_separate lab (show ({i,j} : Line) ⊆ outside L by simp [insert_subset_iff,si,sj])
      (show ({j,k} : Line) ⊆ outside L by simp [insert_subset_iff,sj,sk]) (card_pair ij) (card_pair jk)
      (show j ∈ ({i,j} : Line) by simp) (by simp) (a.trans b.symm)
    have m : i ∈ ({j,k} : Line) := eq ▸ (show i ∈ ({i,j} : Line) by simp)
    simp [ij,ik] at m
  have miss {i j : Point} (ne : i ≠ j) (mi : i ∈ D) (mj : j ∈ D) :
      middle p {i,j} ≠ u := protect _ (by simp [insert_subset_iff,mi,mj]) (card_pair ne)
  have sx := sub (show x ∈ ({x,y,z} : Line) by simp)
  have sy := sub (show y ∈ ({x,y,z} : Line) by simp)
  have sz := sub (show z ∈ ({x,y,z} : Line) by simp)
  by_cases good : (x ∈ D → middle p {x,y} ≠ u) ∧ (y ∈ D → middle p {y,z} ≠ u) ∧
      (z ∈ D → middle p {z,x} ≠ u)
  · exact turn x y z xy xz yz good.1 good.2.1 good.2.2
  rw [show ({x,y,z} : Line) = {x,z,y} by ext; simp [or_comm]]
  apply turn x z y xz xy yz.symm
  · rw [pair_comm x z]
    intro hx h
    exact good ⟨fun _ => one xz.symm yz.symm xy sz sx sy h, fun _ g =>
      one yz xy.symm xz.symm sy sz sx g h,fun hz => miss xz.symm hz hx⟩
  · rw [pair_comm z y]
    intro hz h
    exact good ⟨fun _ g => one xy xz yz sx sy sz g h,fun hy => miss yz hy hz,
      fun _ => one yz xy.symm xz.symm sy sz sx h⟩
  · rw [pair_comm y x]
    intro hy h
    exact good ⟨fun hx => miss xy hx hy, fun _ => one xy xz yz sx sy sz h,
      fun _ g => one xz.symm yz.symm xy sz sx sy g h⟩

end EFL13M33Three.QuadNine
