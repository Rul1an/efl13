module
public import EFL13.M33Three.TenFanWord

@[expose] public section
namespace EFL13M33Three.TenSlots
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Three.Outside EFL13M33Three.NineMatch EFL13M33Stars Finset
def xsA : List Nat := [7,8,9,10,11,12]
def xsB : List Nat := [3,4,5,6,11,12]
def xsC : List Nat := [3,4,5,6,7,8,9,10]
def whole (p q r : Pairing) := fanMasks 0 p ++ fanMasks 1 q ++ fanMasks 2 r

private theorem fan_compl {Q : Family} (apart : ¬ Linked Q 2) {h : Fin 13}
    (hi : h ∈ highPoints Q 2) : fanSupport Q h = (highPoints Q 2)ᶜ \ missedAt Q h := by
  have sub : fanSupport Q h ⊆ (highPoints Q 2)ᶜ := by
    intro x hx
    obtain ⟨L,hl,xl⟩ := mem_biUnion.mp hx
    obtain ⟨lt,pL⟩ := mem_filter.mp hl
    have high {p} (hp : p ∈ highPoints Q 2) : 2 < degree Q p := (mem_filter.mp hp).2
    exact mem_compl.mpr (fun xh => apart ⟨L,lt,h,pL,x,(mem_erase.mp xl).2,
      (mem_erase.mp xl).1.symm,high hi,high xh⟩)
  ext x
  change x ∈ fanSupport Q h ↔ x ∈ (highPoints Q 2)ᶜ \ ((highPoints Q 2)ᶜ \ fanSupport Q h)
  simp only [mem_sdiff]
  exact ⟨fun hx => ⟨sub hx,fun pair => pair.2 hx⟩,fun ⟨hx,no⟩ => by
    by_contra v
    exact no ⟨hx,v⟩⟩

theorem append_decode (x y : List Nat) : decoded (x++y) = decoded x ∪ decoded y := by
  simp [decoded,Finset.image_union]

def thirdZone : Line := ({0,1,2} : Line)ᶜ \ zoneC

theorem three_frame {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (apart : ¬ Linked Q 2) (three : (highPoints Q 2).card=3) :
    ∃ p ∈ pairings xsA, ∃ q ∈ pairings xsB, ∃ σ : Equiv.Perm (Fin 13),
    ∃ K : Family, ∃ c : Fin 13, σ c=2 ∧ tri Q = K ∪ fan Q c ∧
      permFamily σ K = decoded (fanMasks 0 p ++ fanMasks 1 q) ∧
      (fanSupport Q c).map σ.toEmbedding = thirdZone := by
  obtain ⟨a,b,c,σ,H,sa,sb,sc,A,B,C⟩ := physical_slots lin t apart three
  have mapped : (highPoints Q 2).map σ.toEmbedding = {0,1,2} := by simp [H,sa,sb,sc]
  have lows : ((highPoints Q 2)ᶜ).map σ.toEmbedding = ({0,1,2} : Line)ᶜ := by
    ext x
    obtain ⟨y,rfl⟩ := σ.surjective x
    rw [← mapped]
    simp
  have domain {h : Fin 13} (hi : h ∈ highPoints Q 2) {z : Line}
      (zone : (missedAt Q h).map σ.toEmbedding = z) :
      (fanSupport Q h).map (coord σ) = ((({0,1,2} : Line)ᶜ \ z).map Fin.valEmbedding) := by
    change (fanSupport Q h).map (σ.toEmbedding.trans Fin.valEmbedding) = _
    rw [← map_map,fan_compl apart hi,map_sdiff,lows,zone]
  have ha : a ∈ highPoints Q 2 := H ▸ (by simp)
  have hb : b ∈ highPoints Q 2 := H ▸ (by simp)
  have hc : c ∈ highPoints Q 2 := H ▸ (by simp)
  obtain ⟨p,hp,pA⟩ := fan_word lin a σ xsA (by decide)
    ((domain ha A).trans (by decide +kernel))
  obtain ⟨q,hq,qB⟩ := fan_word lin b σ xsB (by decide)
    ((domain hb B).trans (by decide +kernel))
  have cover : tri Q = fan Q a ∪ fan Q b ∪ fan Q c := by
    apply Subset.antisymm _ (union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _))
    intro T ht
    have one := (ten_three_hubs lin t apart three).2.1 T ht
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (highPoints Q 2 ∩ T).card)
    obtain ⟨xh,xt⟩ := mem_inter.mp hx
    rw [H] at xh
    simp only [mem_insert,mem_singleton] at xh
    rcases xh with rfl|rfl|rfl
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht,xt⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht,xt⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨ht,xt⟩)
  have moves (F G : Family) : permFamily σ (F ∪ G)=permFamily σ F ∪ permFamily σ G := image_union _ _
  refine ⟨p,hp,q,hq,σ,_,c,sc,cover,?_,?_⟩
  · rw [moves,pA,qB,sa,sb,append_decode]
    rfl
  · apply map_injective Fin.valEmbedding
    rw [map_map]
    exact domain hc C

theorem three_words {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (apart : ¬ Linked Q 2) (three : (highPoints Q 2).card=3) :
    ∃ p ∈ pairings xsA, ∃ q ∈ pairings xsB, ∃ r ∈ pairings xsC,
      ∃ σ : Equiv.Perm (Fin 13), permFamily σ (tri Q) = decoded (whole p q r) := by
  obtain ⟨p,hp,q,hq,σ,K,c,sc,cov,fixed,support⟩ := three_frame lin t apart three
  have xs : (fanSupport Q c).map (coord σ)=xsC.toFinset := by
    change (fanSupport Q c).map (σ.toEmbedding.trans Fin.valEmbedding)=_
    rw [← map_map,support]
    decide +kernel
  obtain ⟨r,hr,last⟩ := fan_word lin c σ xsC (by decide) xs
  refine ⟨p,hp,q,hq,r,hr,σ,?_⟩
  rw [cov,show permFamily σ (K ∪ fan Q c)=permFamily σ K ∪ permFamily σ (fan Q c) from image_union _ _,
    fixed,last,sc,whole]
  exact (append_decode _ _).symm
end EFL13M33Three.TenSlots
