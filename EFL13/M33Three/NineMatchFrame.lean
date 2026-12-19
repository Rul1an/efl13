module
public import EFL13.M33Three.NineMatchAnchors
public import EFL13.M33Three.NineMatchCover
@[expose] public section

namespace EFL13M33Three.NineMatch
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Finset

private theorem quads : ∀ j ∈ SixAB.reps, (decoded (SixAB.anchors j)).filter (·.card = 4) =
    {line 15,line 120} := by decide +kernel

/-- Identify the exterior after renumbering. The two quads may have been exchanged. -/
theorem exterior_map {A B : Line} (ne : A ≠ B) (a : A.card = 4) (b : B.card = 4)
    {G : Family} (ha : A ∈ G) (hb : B ∈ G) {j : Nat} (rep : j ∈ SixAB.reps)
    (σ : Equiv.Perm (Fin 13)) (normal : permFamily σ G = decoded (SixAB.anchors j)) :
    ((A ∪ B)ᶜ : Line).map σ.toEmbedding = exterior := by
  let f := σ.toEmbedding
  have two {L : Line} (h : L ∈ G) (four : L.card = 4) : L.map f = line 15 ∨ L.map f = line 120 := by
    have mapped : L.map f ∈ permFamily σ G := mem_image_of_mem _ h
    rw [normal] at mapped
    have h4 : L.map f ∈ (decoded (SixAB.anchors j)).filter (·.card = 4) :=
      mem_filter.mpr ⟨mapped,by simpa using four⟩
    rw [quads j rep] at h4
    simpa only [mem_insert,mem_singleton] using h4
  have diff : A.map f ≠ B.map f := fun eq => ne (map_injective f eq)
  have both : (A ∪ B).map f = line 15 ∪ line 120 := by
    rw [map_union]
    rcases two ha a with e | e <;> rcases two hb b with d | d
    · exact False.elim (diff (e.trans d.symm))
    · rw [e,d]
    · rw [e,d,union_comm]
    · exact False.elim (diff (e.trans d.symm))
  change ((A ∪ B)ᶜ : Line).map f = (line 15 ∪ line 120)ᶜ
  rw [← both]
  ext z
  obtain ⟨x,rfl⟩ := σ.surjective z
  simp [f]

private theorem renumber_hits (σ : Equiv.Perm (Fin 13)) (M : Family) (x : Fin 13) :
    hits (permFamily σ M) (σ x) = hits M x := by
  have eq : (permFamily σ M).filter (σ x ∈ ·) = permFamily σ (M.filter (x ∈ ·)) := by
    ext L
    constructor
    · rintro h
      obtain ⟨mem,point⟩ := mem_filter.mp h
      obtain ⟨T,ht,rfl⟩ := mem_image.mp mem
      exact mem_image.mpr ⟨T,mem_filter.mpr ⟨ht,by simpa using point⟩,rfl⟩
    · rintro h
      obtain ⟨T,ht,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp ht).1,by simpa using (mem_filter.mp ht).2⟩
  unfold hits
  rw [eq,permFamily,card_image_of_injective _ (map_injective _)]

/-- Extract both the admissible matching and the exact list of normalized long lines
from the original nine-triple equality branch. -/
theorem physical_catalogue {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (many : 9 ≤ count Q 3)
    (low : ∀ p ∈ (A ∪ B)ᶜ, degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p ≤ 3)
    (small : ∀ p ∈ (A ∪ B)ᶜ, degree Q p ≤ 2) :
    ∃ j ∈ SixAB.reps, ∃ p ∈ pairings (List.range 6), ∃ add ∈ choices j p,
      ∃ σ : Equiv.Perm (Fin 13), permFamily σ (insert A (insert B (tri Q))) =
        decoded (SixAB.anchors j ++ add) := by
  let O := (A ∪ B)ᶜ
  let L := layer Q O 1
  let M := layer Q O 2
  let G := insert A (insert B L)
  have gsub : G ⊆ Q := insert_subset ha (insert_subset hb ((filter_subset _ _).trans (filter_subset _ _)))
  have msub : M ⊆ Q := (filter_subset _ _).trans (filter_subset _ _)
  have ne : A ≠ B := by intro eq; rw [eq,inter_self,b] at meet; contradiction
  obtain ⟨partition,_,_,one⟩ := nine_matching_geometry lin ha hb a b meet many low small
  obtain ⟨j,hj,σ,norm⟩ := normalize_anchors lin ha hb a b meet many low small
  have extEq : O.map σ.toEmbedding = exterior :=
    exterior_map ne a b (G := G) (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) hj σ norm
  let H := permFamily σ Q
  have linH : Linear H := by
    intro S hs T ht diff
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hs
    obtain ⟨V,hv,rfl⟩ := mem_image.mp ht
    simpa only [← map_inter,card_map] using lin U hu V hv (fun eq => diff (eq ▸ rfl))
  have base : decoded (SixAB.anchors j) ⊆ H := norm ▸ image_mono _ gsub
  have oneH (p) (hp : p ∈ exterior) : hits (permFamily σ M) p = 1 := by
    obtain ⟨x,rfl⟩ := σ.surjective p
    rw [← extEq] at hp
    have ox : x ∈ O := by simpa using hp
    exact (renumber_hits σ M x).trans ((one x ox).2)
  obtain ⟨p,hp,add,hadd,eq⟩ := matching_cover linH hj base (image_mono _ msub)
    (fun T ht => by
      obtain ⟨S,hS,rfl⟩ := mem_image.mp ht
      simpa using (mem_filter.mp (mem_filter.mp hS).1).2)
    (fun T ht => by
      obtain ⟨S,hS,rfl⟩ := mem_image.mp ht
      rw [← extEq,← map_inter,card_map]
      exact (mem_filter.mp hS).2) oneH
  refine ⟨j,hj,p,hp,add,hadd,σ,?_⟩
  have geom : insert A (insert B (tri Q)) = G ∪ M := by
    rw [partition]
    ext T
    simp [G,L,M,O]
  have append : decoded (SixAB.anchors j ++ add) = decoded (SixAB.anchors j) ∪ decoded add := by
    simp [decoded,Finset.image_union]
  rw [geom,append,eq,← norm]
  exact image_union ..

end EFL13M33Three.NineMatch
