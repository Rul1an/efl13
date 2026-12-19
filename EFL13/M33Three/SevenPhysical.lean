module
public import EFL13.M33Three.SevenGrow
public import EFL13.M33Three.TenFanWord
@[expose] public section
namespace EFL13M33Three.Seven
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Outside.Regular Finset
open TenSlots NineMatch
def Solves (s : List Nat) := ∀ p ∈ pairings (List.range 12),
  ∀ P : Family, Linear P → (∀ L ∈ P, 2 ≤ L.card) →
    decoded s ⊆ P → decoded (fanMasks 12 p) ⊆ P →
    (∀ L ∈ P, 3 ≤ L.card → L ∈ decoded s ∪ decoded (fanMasks 12 p)) →
    (∀ L ∈ P, 12 ∈ L → L ∈ decoded (fanMasks 12 p)) → Colorable P

theorem physical {Q : Family} (lin : Linear Q) (t : count Q 3 = 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {a : Fin 13} (da : degree Q a = 6) (other : ∀ x, a ≠ x → degree Q x ≤ 3)
    {layer : Layer} (nf : Normal 7 layer) (paint : ∀ s ∈ layer, Solves s) : Colorable Q := by
  classical
  have full : support Q a = univ := eq_univ_of_card _ (by
    rw [support_size lin a (by omega),da,Fintype.card_fin])
  have through (x : Fin 13) : ∃ T ∈ fan Q a, x ∈ T :=
    mem_biUnion.mp (show x ∈ support Q a by rw [full];simp)
  let E := tri Q \ fan Q a
  have tr : E ⊆ tri Q := sdiff_subset
  have inc : E ⊆ Q := tr.trans (filter_subset _ _)
  have old : fan Q a ⊆ Q := (filter_subset _ _).trans (filter_subset _ _)
  have size : E.card = 7 := by
    rw [show E = tri Q \ fan Q a from rfl,card_sdiff_of_subset (filter_subset _ _)]
    change count Q 3 - degree Q a = 7
    rw [t,da]
  have away (L) (hl : L ∈ E) : a ∉ L := fun ha =>
    (mem_sdiff.mp hl).2 (mem_filter.mpr ⟨tr hl,ha⟩)
  have ok : OutsideSet a E := by
    refine ⟨fun X hx Y hy => lin X (inc hx) Y (inc hy),fun L hl => (mem_filter.mp (tr hl)).2,away,?_⟩
    intro x
    by_cases e : a = x
    · subst x
      rw [filter_false_of_mem away]
      simp
    obtain ⟨T,ht,xt⟩ := through x
    have lt : (E.filter (x ∈ ·)).card < degree Q x := by
      apply card_lt_card
      exact ⟨filter_subset_filter _ tr,fun back =>
        (mem_sdiff.mp (mem_filter.mp (back (mem_filter.mpr ⟨(mem_filter.mp ht).1,xt⟩))).1).2 ht⟩
    have := other x e
    omega
  obtain ⟨s,hs,σ,sa,es⟩ := nf a E ok size
  have supp : (fanSupport Q a).map (coord σ) = (List.range 12).toFinset := by
    ext n
    rw [List.mem_toFinset,List.mem_range]
    constructor
    · intro hn
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hn
      obtain ⟨T,_,hit⟩ := mem_biUnion.mp hx
      have ne : σ x ≠ 12 := fun e => (mem_erase.mp hit).1 (σ.injective (e.trans sa.symm))
      change (σ x).val < 12
      omega
    intro hn
    let x := σ.symm (⟨n,by omega⟩ : Fin 13)
    have valx : (σ x).val = n := by simp [x]
    have ne : x ≠ a := by intro e; rw [e,sa] at valx; omega
    obtain ⟨T,ht,xt⟩ := through x
    exact mem_map.mpr ⟨x,mem_biUnion.mpr ⟨T,ht,mem_erase.mpr ⟨ne,xt⟩⟩,valx⟩
  obtain ⟨p,hp,ef⟩ := fan_word lin a σ _ List.nodup_range supp
  rw [sa] at ef
  change permFamily σ (fan Q a) = decoded (fanMasks 12 p) at ef
  apply colorable_of_permFamily σ
  apply paint s hs p hp (permFamily σ Q)
  · intro X h Y g ne
    obtain ⟨L,l,rfl⟩ := mem_image.mp h
    obtain ⟨M,m,rfl⟩ := mem_image.mp g
    rw [← map_inter,card_map]
    exact lin L l M m (fun e => ne (e ▸ rfl))
  · intro X h
    obtain ⟨L,l,rfl⟩ := mem_image.mp h
    simpa using sz L l
  · rw [← es]; exact image_subset_image inc
  · rw [← ef]; exact image_subset_image old
  · intro X h big
    obtain ⟨L,l,rfl⟩ := mem_image.mp h
    rw [card_map] at big
    rw [← es,← ef]
    by_cases ha : L ∈ fan Q a
    · exact mem_union_right _ (mem_image_of_mem _ ha)
    have he : L ∈ E := mem_sdiff.mpr ⟨mem_filter.mpr ⟨l,le_antisymm (cap _ l) big⟩,ha⟩
    exact mem_union_left _ (mem_image_of_mem _ he)
  intro X h hit
  obtain ⟨L,l,rfl⟩ := mem_image.mp h
  rw [← sa] at hit
  have ha := (mem_map' σ.toEmbedding).mp hit
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (L.erase a).card by
    rw [card_erase_of_mem ha]; have := sz L l; omega)
  obtain ⟨T,ht,xt⟩ := through x
  have eq : L = T := by
    by_contra ne
    have two : 1 < (L ∩ T).card := one_lt_card.mpr
      ⟨x,mem_inter.mpr ⟨(mem_erase.mp hx).2,xt⟩,a,mem_inter.mpr ⟨ha,(mem_filter.mp ht).2⟩,(mem_erase.mp hx).1⟩
    exact (not_lt.mpr (lin L l T (old ht) ne)) two
  rw [← ef,eq]
  exact mem_image_of_mem _ ht
end EFL13M33Three.Seven
