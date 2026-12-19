module
public import EFL13.M33Three.LeafTableJobReal
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}
namespace Job
variable {n k : ℕ} {S : Scheme n k} {D : Fin n → ℕ} {A : Fin n → Finset C} {E : Fin n → Fin n → Prop}

def openAt (X : Finset C) (a b w : C) := w ∈ Table.pale ∧ w ∉ X ∧ a ≠ w ∧ b ≠ w

theorem room {X : Finset C} (s : X.card = 1) (a b : C) : ∃ w, openAt X a b w := by
  have large := le_card_sdiff (s:=X) (t:=Table.pale)
  rw [show Table.pale.card = 4 by decide] at large
  obtain ⟨w,m,n⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset C).card < (Table.pale \ X).card by
      have := card_le_two (a:=a) (b:=b)
      omega)
  exact ⟨w,(mem_sdiff.mp m).1,(mem_sdiff.mp m).2,fun e => n (by simp [e]),fun e => n (by simp [e])⟩

theorem slots {X : Finset C} (s : X.card = 1) {a b c d e f : C}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ r t u, openAt X a d r ∧ openAt X b e t ∧ openAt X c f u ∧ (r ≠ t ∨ t ≠ u) := by
  obtain ⟨r,i⟩ := room s a d
  obtain ⟨t,j⟩ := room s b e
  obtain ⟨u,l⟩ := room s c f
  by_cases rt : r = t
  case neg => exact ⟨r,t,u,i,j,l,.inl rt⟩
  subst t
  by_cases ru : r = u
  case neg => exact ⟨r,r,u,i,j,l,.inr ru⟩
  subst u
  have large := le_card_sdiff (s:=X) (t:=Table.pale)
  rw [show Table.pale.card = 4 by decide] at large
  let L := (Table.pale \ X).erase r
  by_contra no
  have forced (x y : C) (p : ∀ w, openAt X x y w → w ≠ r → False) :
      x ∈ L ∧ L.card ≤ 2 := by
    have sub : L ⊆ {x,y} := by
      intro w hw
      obtain ⟨ne,m⟩ := mem_erase.mp hw
      by_contra n
      simp only [mem_insert,mem_singleton,not_or] at n
      exact p w ⟨(mem_sdiff.mp m).1,(mem_sdiff.mp m).2,Ne.symm n.1,Ne.symm n.2⟩ ne
    have le : ({x,y} : Finset C).card ≤ 2 := card_le_two
    have eq := eq_of_subset_of_card_le sub (by
      unfold L
      rw [card_erase_of_mem (mem_sdiff.mpr ⟨i.1,i.2.1⟩)]
      omega)
    rw [eq]
    exact ⟨by simp,le⟩
  obtain ⟨ma,cap⟩ := forced a d (fun w h n => no ⟨w,r,r,h,j,l,.inl n⟩)
  have mb := (forced b e (fun w h n => no ⟨r,w,r,i,h,l,.inr n⟩)).1
  have mc := (forced c f (fun w h n => no ⟨r,r,w,i,j,h,.inr n.symm⟩)).1
  have bound := card_le_card (show ({a,b,c} : Finset C) ⊆ L by
    intro x h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> assumption)
  rw [card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩] at bound
  omega

end Job
end Table
end EFL13M33Three.Outside.Regular.Leaf
