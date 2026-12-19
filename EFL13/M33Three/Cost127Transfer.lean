module
public import EFL13.M33Three.Cost127Rest
public import EFL13.M33Three.Cost127Test
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

open EFLTree EFLMask EFL13RankSixCatalogue
namespace Frame
variable (f : Frame Q)
def masks (extra : Bool) (σ : Equiv.Perm (Fin 13)) :=
  (f.base extra).map (fun L => mask (L.map σ.toEmbedding))

theorem transfer (d : Data Q) (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (extra : Bool) (σ : Equiv.Perm (Fin 13))
    (mn : mask ((normal Q).map σ.toEmbedding) = 7)
    (mh : mask ((low Q 4).map σ.toEmbedding) = 248)
    (ml : mask (({f.x,f.y} : Line).map σ.toEmbedding) = 768)
    (mk : mask (({f.k} : Line).map σ.toEmbedding) = 4)
    (ok : Solves (f.masks extra σ)) : Colorable Q := by
  apply colorable_of_permFamily σ
  apply ok
  · intro A ha B hb ne
    obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hb
    rw [← map_inter,card_map]
    exact d.lin _ hx _ hy (fun eq => ne (eq ▸ rfl))
  · intro L hl
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hl
    rw [card_map]
    exact sizes _ hx
  intro L hl
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hl
  unfold fits
  apply Bool.or_eq_true_iff.mpr
  by_cases hit : X ∈ f.base extra
  · exact .inl (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨X,hit,rfl⟩))
  right
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,?_⟩
  · intro a ha
    obtain ⟨Y,m,rfl⟩ := List.mem_map.mp ha
    apply decide_eq_true
    rw [overlap_mask,← map_inter,card_map]
    exact d.lin _ hx _ (mem_filter.mp (f.known extra m)).1 (fun e => hit (e.symm ▸ m))
  rw [← mk,← ml,← mn,← mh]
  simp only [masks,List.length_map,overlap_mask,inter_self,← map_inter,card_map,
    Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,and_assoc]
  rcases sizes X hx with two|three
  · exact .inl two
  exact .inr (f.outside d extra (mem_filter.mpr ⟨hx,three⟩) hit)
end Frame
end EFL13M33Three.Outside.Regular.Cost127
