module
public import EFL13.M33Three.ReciprocalSixGraph
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook.Six
open EFL13Geometry EFL13Completion EFLMask Finset
variable {Q : Family}
set_option maxHeartbeats 6400000

abbrev Pt := Fin 13
def Shape (A B C : Line) : Prop :=
  (∃ x y z : Pt, [x,y,z].Nodup ∧ A = {x,y} ∧ B = {y,z} ∧ C = {x,z}) ∨
  (∃ x y z t : Pt, [x,y,z,t].Nodup ∧ A = {x,y} ∧ B = {y,z} ∧ C = {z,t}) ∨
  (∃ x y z t : Pt, [x,y,z,t].Nodup ∧ A = {x,y} ∧ B = {x,z} ∧ C = {x,t}) ∨
  (∃ x y z t u : Pt, [x,y,z,t,u].Nodup ∧ A = {x,y} ∧ B = {y,z} ∧ C = {t,u}) ∨
  (∃ x y z t u v : Pt, [x,y,z,t,u,v].Nodup ∧ A = {x,y} ∧ B = {z,t} ∧ C = {u,v})

theorem other {E : Line} (two : E.card = 2) {y : Pt} (m : y ∈ E) :
    ∃ x, x ≠ y ∧ E = {y,x} := by
  obtain ⟨x,h⟩ := card_eq_one.mp (show (E.erase y).card = 1 by rw [card_erase_of_mem m,two])
  have ne := (mem_erase.mp (show x ∈ E.erase y by rw [h];simp)).1
  exact ⟨x,ne,by rw [← h,insert_erase m]⟩

theorem touching {A B C : Line} (a : A.card = 2) (b : B.card = 2) (c : C.card = 2)
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) {y} (p : y ∈ A) (q : y ∈ B) :
    Shape A B C ∨ Shape B A C := by
  obtain ⟨x,xy,rfl⟩ := other a p
  obtain ⟨z,zy,rfl⟩ := other b q
  have xz : x ≠ z := by rintro rfl;exact ab rfl
  by_cases my : y ∈ C
  · obtain ⟨t,ty,rfl⟩ := other c my
    have xt : x ≠ t := by rintro rfl;exact ac rfl
    have zt : z ≠ t := by rintro rfl;exact bc rfl
    exact .inl (.inr (.inr (.inl ⟨y,x,z,t,by simp [Ne.symm xy,Ne.symm zy,Ne.symm ty,xz,xt,zt],
      rfl,rfl,rfl⟩)))
  by_cases mz : z ∈ C
  · obtain ⟨t,tz,rfl⟩ := other c mz
    have yt : y ≠ t := by rintro rfl;exact my (by simp)
    by_cases xt : x = t
    · subst t
      exact .inl (.inl ⟨x,y,z,by simp [xy,xz,Ne.symm zy],pair_comm _ _,rfl,pair_comm _ _⟩)
    exact .inl (.inr (.inl ⟨x,y,z,t,by simp [xy,xz,xt,Ne.symm zy,yt,Ne.symm tz],
      pair_comm _ _,rfl,rfl⟩))
  by_cases mx : x ∈ C
  · obtain ⟨t,tx,rfl⟩ := other c mx
    have yt : y ≠ t := by rintro rfl;exact my (by simp)
    have zt : z ≠ t := by rintro rfl;exact mz (by simp)
    exact .inr (.inr (.inl ⟨z,y,x,t,by simp [zy,Ne.symm xz,zt,Ne.symm xy,yt,Ne.symm tx],
      pair_comm _ _,rfl,rfl⟩))
  obtain ⟨t,u,tu,rfl⟩ := card_eq_two.mp c
  simp at mx my mz
  exact .inl (.inr (.inr (.inr (.inl ⟨x,y,z,t,u,by simp [xy,xz,Ne.symm zy,mx,my,mz,tu],
    pair_comm _ _,rfl,rfl⟩))))
end EFL13M33Three.Outside.SmallBook.Six
