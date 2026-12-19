module
public import EFL13.SevenPalette.All
public import EFL13.SevenPalette.Select
public import EFL13.Rainbow8.Actions
@[expose] public section

namespace EFLSeven
open Finset EFLRainbow8

theorem two_matchings (A B D : Finset Nat) (small : D.card ≤ 3)
    (ea : ∀ e ∈ A, e ∈ edges) (eb : ∀ e ∈ B, e ∈ edges) (ed : ∀ e ∈ D, e ∈ edges)
    (ma : ∀ a ∈ A, ∀ b ∈ A, compatible a b = true)
    (mb : ∀ a ∈ B, ∀ b ∈ B, compatible a b = true) :
    ∃ f : Nat → Fin 7,
      (∀ a ∈ edges, ∀ b ∈ edges, a ≠ b → incident a b = true → f a ≠ f b) ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → f a ≠ f b) ∧
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → f a ≠ f b) ∧ (∀ e ∈ A ∪ B ∪ D, f e ≠ 0) := by
  obtain ⟨first,hfirst,cfirst⟩ := extend A ea ma
  obtain ⟨g,baseFirst,into,action⟩ := move hfirst
  obtain ⟨second,hs,useB⟩ := extend (B.image g) (by
    intro x h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact into e (eb e he)) (by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    have ⟨inj,inc⟩ := action a (eb a ha) b (eb b hb)
    by_cases eq : a=b
    · simp [eq,compatible]
    · simpa [compatible,inc,eq,show g a ≠ g b from fun h => eq (inj.mp h)] using mb a ha b hb)
  obtain ⟨cs,hcs⟩ := all_packs _ (List.mem_map_of_mem (f:=Prod.snd) hs)
  obtain ⟨c,_,ok,ra,rb,no,d⟩ := select hcs (D.image g) (card_image_le.trans small) (by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact into e (ed e he))
  have liftStar (T : Finset Nat) (row : List Nat) (bounds : ∀ e ∈ T, e ∈ edges)
      (inRow : ∀ e ∈ T, g e ∈ row) (rs : star c row) :
      ∀ a ∈ T, ∀ b ∈ T, a ≠ b → color c (g a) ≠ color c (g b) := by
    intro a ha b hb ne
    have inj := (action a (bounds a ha) b (bounds b hb)).1
    rcases lt_or_gt_of_ne (fun h => ne (inj.mp h)) with lt | gt
    · exact rs _ (inRow a ha) _ (inRow b hb) lt
    · exact (rs _ (inRow b hb) _ (inRow a ha) gt).symm
  have inA := fun a ha => baseFirst a (cfirst a ha)
  have inB := fun b hb => useB (g b) (mem_image_of_mem g hb)
  refine ⟨color c ∘ g,?_,liftStar A _ ea inA ra,liftStar B _ eb inB rb,?_⟩
  · intro a ha b hb ne meet
    have ⟨inj,inc⟩ := action a ha b hb
    rcases lt_or_gt_of_ne (fun h => ne (inj.mp h)) with lt | gt
    · exact ok _ (into a ha) _ (into b hb) lt (inc.trans meet)
    · apply Ne.symm (ok _ (into b hb) _ (into a ha) gt _)
      rwa [incident,Nat.land_comm,← incident,inc]
  · intro e he
    rcases mem_union.mp he with ab | hd
    · rcases mem_union.mp ab with ha | hb
      · exact no _ (List.mem_append_left _ (inA e ha))
      · exact no _ (List.mem_append_right _ (inB e hb))
    · exact d _ (mem_image_of_mem g hd)
end EFLSeven
