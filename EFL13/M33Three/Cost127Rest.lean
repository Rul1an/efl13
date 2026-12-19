module
public import EFL13.M33Three.Cost127Core
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

namespace Frame
variable (f : Frame Q)
theorem outside (d : Data Q) (extra : Bool) (ht : T ∈ tri Q) (out : T ∉ f.base extra) :
    (T ∩ {f.x,f.y}).card = 0 ∧
    (((T ∩ normal Q).card = 0 ∧ (T ∩ low Q 4).card = 2) ∨
     ((f.base extra).length = 9 ∧ (T ∩ normal Q).card = 1 ∧
        (T ∩ {f.k}).card = 1 ∧ (T ∩ low Q 4).card = 1)) := by
  have unseen : T ∉ f.core := fun m => out (List.mem_append.mpr (.inl m))
  have small := f.regular_small d ht unseen
  have x : f.x ∉ T := Cost129.free ht f.first
    (by rintro rfl; exact unseen (by simp [core])) (by rintro rfl; exact unseen (by simp [core]))
  have y : f.y ∉ T := Cost129.free ht f.second
    (by rintro rfl; exact unseen (by simp [core])) (by rintro rfl; exact unseen (by simp [core]))
  refine ⟨card_eq_zero.mpr (by ext; simp; grind),?_⟩
  rw [inter_comm T (normal Q),inter_comm T (low Q 4)]
  rcases classify d ht with h|h|h
  · omega
  · have m : T ∈ mixed Q := mem_filter.mpr ⟨ht,h.1⟩
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (normal Q ∩ T).card by omega)
    obtain ⟨np,pt⟩ := mem_inter.mp hp
    have pos := np
    simp only [← f.ns,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at pos
    rcases pos with e|e|e
    · have eq := single_normal d m f.iv np pt (by simp [e])
      exact (unseen (by rw [eq]; simp [core])).elim
    · have eq := single_normal d m f.jw np pt (by simp [e])
      exact (unseen (by rw [eq]; simp [core])).elim
    cases extra
    · exact .inr ⟨rfl,h.1,by rw [inter_eq_right.mpr (singleton_subset_iff.mpr (e ▸ pt)),card_singleton],h.2⟩
    have eq := single_normal d m f.kl np pt (by simp [e])
    exact (out (by rw [eq]; simp [base])).elim
  exact .inl h
end Frame
end EFL13M33Three.Outside.Regular.Cost127
