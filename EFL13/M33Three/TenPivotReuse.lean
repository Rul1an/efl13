module
public import EFL13.M33Three.TenPivotTable

@[expose] public section
namespace EFL13M33Three.TenPivot
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Finset

private theorem lin_map {F : Family} (e : Equiv.Perm (Fin 13)) (lin : Linear F) : Linear (permFamily e F) := by
  intro A ha B hb ne
  obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hb
  rw [← map_inter,card_map]
  exact lin _ hx _ hy (fun eq => ne (eq ▸ rfl))

def fits (w : Nat) (C U B V : List Nat) : Bool :=
  image w 8191 == 8191 && C.all (fun m => B.contains (image w m)) &&
    B.all (fun m => (C.map (image w)).contains m) &&
    U.all (fun m => V.contains (image w m))

private theorem into {w : Nat} {e : Equiv.Perm (Fin 13)} {C B : List Nat}
    (he : ∀ m, (line m).map e.toEmbedding = line (image w m))
    (ok : C.all (fun m => B.contains (image w m))=true) :
    permFamily e (decoded C) ⊆ decoded B := by
  intro L hl
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hl
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
  rw [he]
  exact mem_image_of_mem _ (List.mem_toFinset.mpr (List.contains_iff_mem.mp
    (List.all_eq_true.mp ok _ (List.mem_toFinset.mp hm))))

theorem reuse {k p q : Nat} {C U B V : List Nat} (w : Nat)
    (test : fits w (p::C) U (q::B) V = true)
    (target : Sol k (insert (line q) (decoded B)) (decoded V)) :
    Sol k (insert (line p) (decoded C)) (decoded U) := by
  simp only [fits,Bool.and_eq_true,beq_iff_eq] at test
  obtain ⟨⟨⟨full,fwd⟩,rev⟩,sub⟩ := test
  obtain ⟨e,he⟩ := permutation_of_full w full
  have eq : permFamily e (decoded (p::C)) = decoded (q::B) := by
    refine Subset.antisymm (into he fwd) ?_
    intro L hl
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hl
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp
      (List.all_eq_true.mp rev _ (List.mem_toFinset.mp hm)))
    rw [← he]
    exact mem_image_of_mem _ (mem_image_of_mem _ (List.mem_toFinset.mpr hn))
  have cons (a : Nat) (s : List Nat) : decoded (a::s) = insert (line a) (decoded s) := by
    simp [decoded]
  rw [cons,cons] at eq
  intro D num du ld P lin sz fixed present cover
  apply colorable_of_permFamily e
  apply target (permFamily e D)
  · simpa only [permFamily,card_image_of_injective _ (map_injective _)] using num
  · exact (image_subset_image du).trans (into he sub)
  · exact lin_map e ld
  · exact lin_map e lin
  · intro L hl
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hl
    simpa using sz X hx
  · rw [← eq]
    exact image_subset_image fixed
  · exact image_subset_image present
  · intro L hl big
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hl
    rw [← eq]
    rcases mem_union.mp (cover X hx (by simpa using big)) with hc|hd
    · exact mem_union_left _ (mem_image_of_mem _ hc)
    · exact mem_union_right _ (mem_image_of_mem _ hd)
end EFL13M33Three.TenPivot
