module
public import EFL13.M34Low.Cover4Base
@[expose] public section

namespace EFLM34Low
open Finset

def relabel {n : ℕ} (e : Equiv.Perm (Fin n)) (G : Graph n) : Graph n := G.image (Finset.map e.toEmbedding)

theorem relabel_card {n : ℕ} (e : Equiv.Perm (Fin n)) (G : Graph n) :
    (relabel e G).card = G.card := card_image_of_injective _ (map_injective _)

theorem relabel_degree {n : ℕ} (e : Equiv.Perm (Fin n)) (G : Graph n) (x : Fin n) :
    (incidentOn (relabel e G) (e x)).card = (incidentOn G x).card := by
  have eq : incidentOn (relabel e G) (e x) = relabel e (incidentOn G x) := by
    ext L
    constructor
    · intro l
      obtain ⟨K,k,rfl⟩ := mem_image.mp (mem_filter.mp l).1
      have xm : x ∈ K := by simpa using (mem_filter.mp l).2
      exact mem_image.mpr ⟨K,mem_filter.mpr ⟨k,xm⟩,rfl⟩
    · intro l
      obtain ⟨K,k,rfl⟩ := mem_image.mp l
      have mem : e x ∈ K.map e.toEmbedding := mem_map.mpr ⟨x,(mem_filter.mp k).2,rfl⟩
      exact mem_filter.mpr ⟨mem_image.mpr ⟨K,(mem_filter.mp k).1,rfl⟩,mem⟩
  rw [eq,relabel_card]

theorem relabel_inside {n : ℕ} (e : Equiv.Perm (Fin n)) (G : Graph n) (B : Finset (Fin n)) :
    inside (relabel e G) (B.map e.toEmbedding) = relabel e (inside G B) := by
  ext L
  constructor
  · intro l
    obtain ⟨lr,s⟩ := mem_filter.mp l
    obtain ⟨K,k,rfl⟩ := mem_image.mp lr
    exact mem_image.mpr ⟨K,mem_filter.mpr ⟨k,map_subset_map.mp s⟩,rfl⟩
  · intro l
    obtain ⟨K,k,rfl⟩ := mem_image.mp l
    exact mem_filter.mpr ⟨mem_image.mpr ⟨K,(mem_filter.mp k).1,rfl⟩,map_subset_map.mpr (mem_filter.mp k).2⟩

theorem relabel_links {n : ℕ} (e : Equiv.Perm (Fin n)) (G : Graph n) (B : Finset (Fin n)) (x : Fin n) :
    links (relabel e G) (B.map e.toEmbedding) (e x) = (links G B x).map e.toEmbedding := by
  ext z
  obtain ⟨y,rfl⟩ := e.surjective z
  have iff1 : ({e x,e y} : Finset (Fin n)) ∈ relabel e G ↔ ({x,y} : Finset (Fin n)) ∈ G := by
    have eq : ({e x,e y} : Finset (Fin n)) = ({x,y} : Finset (Fin n)).map e.toEmbedding := by simp
    rw [eq]
    constructor
    · intro l
      obtain ⟨K,k,h⟩ := mem_image.mp l
      obtain rfl := map_injective e.toEmbedding h
      exact k
    · intro l
      exact mem_image.mpr ⟨_,l,rfl⟩
  simp [links,iff1]

theorem relabel_support {n : ℕ} (e : Equiv.Perm (Fin n)) {G : Graph n}
    (sub : G ⊆ allEdges n) : relabel e G ⊆ allEdges n := by
  intro L l
  obtain ⟨K,k,rfl⟩ := mem_image.mp l
  exact mem_powersetCard.mpr ⟨subset_univ _,(card_map _).trans (mem_powersetCard.mp (sub k)).2⟩

theorem relabel_cancel {n : ℕ} (e : Equiv.Perm (Fin n)) (G : Graph n) :
    relabel e.symm (relabel e G) = G := by
  unfold relabel
  rw [image_image]
  have eq : (Finset.map e.symm.toEmbedding ∘ Finset.map e.toEmbedding) = id := by
    funext L
    simp only [Function.comp_apply,id_eq,map_map]
    ext x
    simp
  rw [eq,image_id]

theorem valid4_backward (e : Equiv.Perm (Fin 8)) (side : low4.map e.toEmbedding = low4)
    {G R S : Graph4} {X : Finset (Fin 8)} (v : valid4 (relabel e G) R S X) :
    valid4 G (relabel e.symm R) (relabel e.symm S) (X.map e.symm.toEmbedding) := by
  obtain ⟨r,s,dis,limits,cross⟩ := v
  have rG : relabel e.symm R ⊆ G := by rw [← relabel_cancel e G]; exact image_subset_image r
  have sG : relabel e.symm S ⊆ G := by rw [← relabel_cancel e G]; exact image_subset_image s
  have dis' : Disjoint (relabel e.symm R) (relabel e.symm S) := by
    apply disjoint_left.mpr
    intro L l m
    obtain ⟨K,k,rfl⟩ := mem_image.mp l
    obtain ⟨J,j,eq⟩ := mem_image.mp m
    obtain rfl := map_injective e.symm.toEmbedding eq
    exact disjoint_left.mp dis k j
  have side' : low4.map e.symm.toEmbedding = low4 := by
    calc
      _ = (low4.map e.toEmbedding).map e.symm.toEmbedding :=
        congrArg (Finset.map e.symm.toEmbedding) side.symm
      _ = _ := by rw [map_map]; ext x; simp
  have inside' : relabel e.symm (inside (relabel e G) low4) = inside G low4 := by
    calc
      _ = inside (relabel e.symm (relabel e G)) (low4.map e.symm.toEmbedding) :=
        (relabel_inside e.symm (relabel e G) low4).symm
      _ = _ := by rw [relabel_cancel,side']
  have rest :
      relabel e.symm (relabel e G \ (inside (relabel e G) low4 ∪ (R ∪ S))) =
      G \ (inside G low4 ∪ (relabel e.symm R ∪ relabel e.symm S)) := by
    calc
      _ = relabel e.symm (relabel e G) \
        (relabel e.symm (inside (relabel e G) low4) ∪ (relabel e.symm R ∪ relabel e.symm S)) := by
          unfold relabel
          rw [image_sdiff _ _ (map_injective _),image_union,image_union]
      _ = _ := by rw [inside',relabel_cancel]
  refine ⟨rG,sG,dis',?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := e.symm.surjective x
    rw [← rest, relabel_degree, relabel_degree, relabel_degree]
    exact limits y
  · intro L l
    rw [← rest] at l
    obtain ⟨K,k,rfl⟩ := mem_image.mp l
    rw [← map_inter,card_map]
    exact cross K k

end EFLM34Low
