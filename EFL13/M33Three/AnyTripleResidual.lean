module
public import EFL13.M33Three.AnyTripleSplit
public import EFL13.M33Three.ExtraPalettePairs
@[expose] public section
namespace EFL13M33Three.Padding
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Finset

private theorem low_cover : decoded TenTwo.lowMasks =
    ((univ : Line).powersetCard 3).filter (fun L => (0 : Fin 13) ∉ L ∧ 1 ∉ L) := by decide +kernel

theorem potentialSize (core : List Nat) (L : Line) (m : L ∈ decoded (potential core)) :
    L.card ≤ 3 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp m
  have lp : line x ∈ decoded TenTwo.lowMasks :=
    mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hx)).1)
  rw [low_cover] at lp
  exact (mem_powersetCard.mp (mem_filter.mp lp).1).2.le

/-- A terminal checker may work solely on the normalized residual family.
Its size, membership in the potential list, and linearity all follow from the physical input. -/
theorem residual_physical {Q : Family} (lin : Linear Q)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    {a b : Fin 13} (h : OrderedHubs Q a b)
    (core : List Nat) (σ : Equiv.Perm (Fin 13)) (sa : σ a=0) (sb : σ b=1)
    (pin : permFamily σ (fan Q a ∪ fan Q b)=decoded core)
    (paint : ∀ D : Family, D.card + degree Q a + degree Q b=count Q 3 + 1 →
      D ⊆ decoded (potential core) → Linear D →
      ∀ P : Family, Linear P → (∀ L ∈ P, 2≤L.card) → decoded core ⊆ P →
      (∀ L ∈ P, 3≤L.card → L ∈ decoded core ∪ D) → Colorable P) : Colorable Q := by
  classical
  let F := fan Q a ∪ fan Q b
  let D := tri Q \ F
  obtain ⟨_,_,_,_,_,_,_,_,_,num,away⟩ := linked_split_any lin h
  change D.card + degree Q a + degree Q b=count Q 3 + 1 at num
  have inc : F ⊆ Q := union_subset
    ((filter_subset _ _).trans (filter_subset _ _)) ((filter_subset _ _).trans (filter_subset _ _))
  have pick (L : Line) (ld : L ∈ D) : ∃ u ∈ potential core, line u=L.map σ.toEmbedding := by
    obtain ⟨lt,notOld⟩ := mem_sdiff.mp ld
    obtain ⟨lq,three⟩ := mem_filter.mp lt
    have none := away L ld
    let M := L.map σ.toEmbedding
    have low : M ∈ decoded TenTwo.lowMasks := by
      rw [low_cover]
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simpa [M] using three⟩,?_,?_⟩
      · rw [← sa]; exact fun v => none.1 ((mem_map' σ.toEmbedding).mp v)
      · rw [← sb]; exact fun v => none.2 ((mem_map' σ.toEmbedding).mp v)
    obtain ⟨u,hu,eu⟩ := mem_image.mp low
    have candidate : u ∈ potential core := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_toFinset.mp hu,List.all_eq_true.mpr (fun k hk => decide_eq_true ?_)⟩
      have old : line k ∈ decoded core := mem_image_of_mem _ (List.mem_toFinset.mpr hk)
      rw [← pin] at old
      obtain ⟨A,ha,eq⟩ := mem_image.mp old
      rw [eu,← eq]
      change (L.map σ.toEmbedding ∩ A.map σ.toEmbedding).card≤1
      rw [← map_inter,card_map]
      exact lin _ lq _ (inc ha) (fun e => notOld (e ▸ ha))
    exact ⟨u,candidate,eu⟩
  have transport {S : Family} (ok : Linear S) : Linear (permFamily σ S) := by
    intro A ha B hb ne
    obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hb
    rw [← map_inter,card_map]
    exact ok _ hx _ hy (fun e => ne (e ▸ rfl))
  have sub : D ⊆ Q := fun _ hL => (mem_filter.mp (mem_sdiff.mp hL).1).1
  apply colorable_of_permFamily σ
  refine paint (permFamily σ D) ?_ ?_ ?_ _ (transport lin) ?_ ?_ ?_
  · simpa [permFamily,card_image_of_injective _ (map_injective σ.toEmbedding)] using num
  · intro A ha
    obtain ⟨L,hl,rfl⟩ := mem_image.mp ha
    obtain ⟨u,hu,eu⟩ := pick L hl
    exact eu ▸ mem_image_of_mem _ (List.mem_toFinset.mpr hu)
  · exact transport (fun L l M m => lin L (sub l) M (sub m))
  · intro A ha
    obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
    simpa using sz X hx
  · rw [← pin]
    exact image_subset_image inc
  · intro A ha big
    obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
    rw [card_map] at big
    have triX : X ∈ tri Q := mem_filter.mpr ⟨hx,Nat.le_antisymm (cap _ hx) big⟩
    by_cases inF : X ∈ F
    · exact mem_union_left _ (pin ▸ mem_image_of_mem _ inF)
    · have inD : X ∈ D := mem_sdiff.mpr ⟨triX,inF⟩
      exact mem_union_right _ (mem_image_of_mem _ inD)
end EFL13M33Three.Padding
