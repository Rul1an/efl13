module
public import EFL13.M33Three.TenPivotMatrix
public import EFL13.M33Three.TenPivotTable
@[expose] public section
namespace EFL13M33Three.Triangle.Packed.Least
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Finset

abbrev pt (xs : Array Nat) (i : Nat) := line xs[i]!

def Bad (core : List Nat) (xs : Array Nat) (a b : Nat) : Prop :=
  ∃ D : Family, D.card=4 ∧ D ⊆ decoded xs.toList ∧ Linear D ∧
    pt xs a ∈ D ∧ pt xs b ∈ D ∧ pt xs a ≠ pt xs b ∧
    ∃ P : Family, Linear P ∧ (∀ L ∈ P, 2≤L.card) ∧ decoded core ⊆ P ∧
      (∀ L ∈ P, 3≤L.card → L ∈ decoded core ∪ D) ∧ ¬ Colorable P

def First (core : List Nat) (xs : Array Nat) (a b : Nat) : Prop :=
  Bad core xs a b ∧ ∀ i j : Fin xs.size, Bad core xs i j → a≤i.val ∧ (a=i.val → b≤j.val)

theorem least {core : List Nat} {xs : Array Nat} (cov : potential core=xs.toList)
    (fail : ¬ FamilySol 4 core) : ∃ a b : Fin xs.size, First core xs a b := by
  classical
  unfold FamilySol at fail
  push Not at fail
  obtain ⟨D,num,sub,ld,P,lin,sz,inc,cover,h⟩ := fail
  rw [cov] at sub
  have indexed (X : Line) (hx : X ∈ D) : ∃ i : Fin xs.size, pt xs i = X := by
    obtain ⟨t,ht,eq⟩ := mem_image.mp (sub hx)
    obtain ⟨i,hi,et⟩ := List.getElem_of_mem (List.mem_toFinset.mp ht)
    have bound : i<xs.size := by simpa using hi
    exact ⟨⟨i,bound⟩,by simpa [pt,getElem!_pos xs i bound] using (congrArg line et).trans eq⟩
  obtain ⟨X,hx,Y,hy,ne⟩ := one_lt_card.mp (show 1<D.card by omega)
  obtain ⟨i,ei⟩ := indexed X hx
  obtain ⟨j,ej⟩ := indexed Y hy
  have init : Bad core xs i j := ⟨D,num,sub,ld,ei.symm ▸ hx,ej.symm ▸ hy,
    by rw [ei,ej];exact ne,P,lin,sz,inc,cover,h⟩
  let A := univ.filter (fun x : Fin xs.size => ∃ y : Fin xs.size, Bad core xs x y)
  obtain ⟨a,ha,ma⟩ := exists_min_image A Fin.val ⟨i,mem_filter.mpr ⟨mem_univ _,j,init⟩⟩
  obtain ⟨v,hv⟩ := (mem_filter.mp ha).2
  let B := univ.filter (fun y : Fin xs.size => Bad core xs a y)
  obtain ⟨b,hb,mb⟩ := exists_min_image B Fin.val ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  refine ⟨a,b,(mem_filter.mp hb).2,fun x y bad => ⟨ma x (mem_filter.mpr ⟨mem_univ _,y,bad⟩),?_⟩⟩
  intro eq
  rw [← eq] at bad
  exact mb y (mem_filter.mpr ⟨mem_univ _,bad⟩)

private theorem mapped {F : Family} (e : Equiv.Perm (Fin 13)) (lin : Linear F) : Linear (permFamily e F) := by
  intro A ha B hb ne
  obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hb
  rw [← map_inter,card_map]
  exact lin _ hx _ hy (fun eq => ne (eq ▸ rfl))

theorem move {core : List Nat} {xs : Array Nat} {a b u v : Nat}
    (bad : Bad core xs a b) (e : Equiv.Perm (Fin 13))
    (fixC : permFamily e (decoded core)=decoded core)
    (fixU : permFamily e (decoded xs.toList) ⊆ decoded xs.toList)
    (left : (pt xs a).map e.toEmbedding=pt xs u)
    (right : (pt xs b).map e.toEmbedding=pt xs v) : Bad core xs u v := by
  obtain ⟨D,num,sub,ld,ha,hb,ne,P,lin,sz,inc,cover,h⟩ := bad
  refine ⟨permFamily e D,?_,(image_subset_image sub).trans fixU,mapped e ld,?_,?_,?_,
    permFamily e P,mapped e lin,?_,?_,?_,fun ok => h (colorable_of_permFamily e ok)⟩
  · simpa only [permFamily,card_image_of_injective _ (map_injective _)] using num
  · exact mem_image.mpr ⟨_,ha,left⟩
  · exact mem_image.mpr ⟨_,hb,right⟩
  · rw [← left,← right]
    exact fun eq => ne (map_injective _ eq)
  · intro L hl
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hl
    simpa using sz Y hy
  · rw [← fixC]
    exact image_subset_image inc
  · intro L hl big
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hl
    rw [card_map] at big
    rcases mem_union.mp (cover Y hy big) with hc|hd
    · exact mem_union_left _ (show Y.map e.toEmbedding ∈ decoded core by rw [← fixC];exact mem_image_of_mem _ hc)
    · exact mem_union_right _ (mem_image_of_mem _ hd)

theorem swap {core : List Nat} {xs : Array Nat} {a b : Nat}
    (bad : Bad core xs a b) : Bad core xs b a := by
  obtain ⟨D,n,s,l,ha,hb,ne,h⟩ := bad
  exact ⟨D,n,s,l,hb,ha,ne.symm,h⟩
end EFL13M33Three.Triangle.Packed.Least
