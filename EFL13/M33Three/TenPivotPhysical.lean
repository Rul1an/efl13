module
public import EFL13.M33Three.TenPivotStep
public import EFL13.M33Three.TenLinkedThreeRoute

@[expose] public section
namespace EFL13M33Three.TenPivot
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside TenTwo TenLinkedGrowth ExtraPalette Finset

/-- On the original 13 points a linked frame with degree sum six has five actual residual lines.
Membership of the pivot in the space is retained for promotion to the fixed core. -/
theorem five_physical {Q : Family} (lin : Linear Q) (t : count Q 3=10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    {a b : Fin 13} (h : OrderedHubs Q a b) (sum : degree Q a+degree Q b=6)
    {s : State} (frame : Frame Q a b s) {core : List Nat} (same : decoded (s.1++s.2)=decoded core)
    (book : Sol 5 (decoded core) (decoded (potential core))) : Colorable Q := by
  classical
  obtain ⟨e,sa,sb,pin⟩ := frame
  have fixed := pin.trans same
  let C := fan Q a ∪ fan Q b
  let D := tri Q \ C
  have old : C ⊆ Q := union_subset ((filter_subset _ _).trans (filter_subset _ _))
    ((filter_subset _ _).trans (filter_subset _ _))
  have present : D ⊆ Q := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).1
  obtain ⟨_,_,_,_,_,_,_,_,_,num,away⟩ := linked_split lin t h
  change D.card + degree Q a + degree Q b=11 at num
  have size : (permFamily e D).card=5 := by
    rw [permFamily,card_image_of_injective _ (map_injective _)]
    omega
  have lin' : Linear (permFamily e Q) := by
    intro L hl M hm ne
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hl
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hm
    rw [← map_inter,card_map]
    exact lin _ ha _ hb (fun eq => ne (eq ▸ rfl))
  have sub : permFamily e D ⊆ permFamily e Q := image_subset_image present
  have old' : decoded core ⊆ permFamily e Q := fixed ▸ image_subset_image (f:=fun L : Line => L.map e.toEmbedding) old
  apply colorable_of_permFamily e
  refine book (permFamily e D) size ?_ (fun A ha B hb => lin' A (sub ha) B (sub hb)) _ lin' ?_ old' sub ?_
  · intro M hm
    obtain ⟨L,hl,rfl⟩ := mem_image.mp hm
    obtain ⟨ht,outside⟩ := mem_sdiff.mp hl
    have d := away L hl
    have low : decoded lowMasks=((univ : Line).powersetCard 3).filter (fun T => (0 : Fin 13) ∉ T ∧ 1 ∉ T) := by decide +kernel
    have lm : L.map e.toEmbedding ∈ decoded lowMasks := by
      rw [low]
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simpa using (mem_filter.mp ht).2⟩,?_,?_⟩
      · rw [← sa]; exact fun v => d.1 ((mem_map' e.toEmbedding).mp v)
      · rw [← sb]; exact fun v => d.2 ((mem_map' e.toEmbedding).mp v)
    obtain ⟨m,hm,eq⟩ := mem_image.mp lm
    apply mem_image.mpr
    refine ⟨m,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp hm,?_⟩),eq⟩
    apply List.all_eq_true.mpr
    intro x hx
    apply decide_eq_true
    have xc : line x ∈ decoded core := mem_image_of_mem _ (List.mem_toFinset.mpr hx)
    rw [← fixed] at xc
    obtain ⟨A,ha,ex⟩ := mem_image.mp xc
    rw [eq,← ex,← map_inter,card_map]
    exact lin _ (present hl) _ (old ha) (fun v => outside (v ▸ ha))
  · intro M hm
    obtain ⟨L,hl,rfl⟩ := mem_image.mp hm
    simpa using sz L hl
  · intro M hm big
    obtain ⟨L,hl,rfl⟩ := mem_image.mp hm
    rw [card_map] at big
    by_cases oc : L ∈ C
    · exact mem_union_left _ (fixed ▸ mem_image_of_mem _ oc)
    · exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨hl,Nat.le_antisymm (cap _ hl) big⟩,oc⟩))
end EFL13M33Three.TenPivot
