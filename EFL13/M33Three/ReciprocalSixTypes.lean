module
public import EFL13.M33Three.ReciprocalSixShape
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook.Six
open EFL13Geometry EFL13Completion EFLMask Finset
variable {Q : Family}
set_option maxHeartbeats 6400000

theorem matchShape {A B C : Line} (a : A.card = 2) (b : B.card = 2) (c : C.card = 2)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) : Shape A B C := by
  obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp a
  obtain ⟨z,t,zt,rfl⟩ := card_eq_two.mp b
  obtain ⟨u,v,uv,rfl⟩ := card_eq_two.mp c
  simp only [disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton,not_or]
    at ab ac bc
  exact .inr (.inr (.inr (.inr ⟨x,y,z,t,u,v,by simp [xy,zt,uv,ab,ac,bc],rfl,rfl,rfl⟩)))

def Listed (r : Special Q) := ∃ i j k, [i,j,k].Nodup ∧ Shape (r.e i) (r.e j) (r.e k)
theorem ifTouch (r : Special Q) (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (h : ¬Disjoint (r.e i) (r.e j)) : Listed r := by
  obtain ⟨_,p,q⟩ := not_disjoint_iff.mp h
  rcases touching (r.two i) (r.two j) (r.two k) (r.injE.ne ij) (r.injE.ne ik) (r.injE.ne jk)
    p q with m|m
  · exact ⟨i,j,k,by simp [ij,ik,jk],m⟩
  exact ⟨j,i,k,by simp [Ne.symm ij,ik,jk],m⟩

theorem fiveShapes (r : Special Q) : Listed r := by
  by_cases a : Disjoint (r.e 0) (r.e 1)
  · by_cases b : Disjoint (r.e 0) (r.e 2)
    · by_cases c : Disjoint (r.e 1) (r.e 2)
      · exact ⟨0,1,2,by decide,matchShape (r.two _) (r.two _) (r.two _) a b c⟩
      exact ifTouch r 1 2 0 (by decide) (by decide) (by decide) c
    exact ifTouch r 0 2 1 (by decide) (by decide) (by decide) b
  exact ifTouch r 0 1 2 (by decide) (by decide) (by decide) a
end EFL13M33Three.Outside.SmallBook.Six
