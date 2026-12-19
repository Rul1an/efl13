module
public import EFL13.M22.Coverage22
@[expose] public section
namespace EFLM30Two
open Finset EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFLM22Eleven
def triples (Q : Family) : Family := Q.filter (fun L => L.card = 3)

def asTile : Line ↪ Tile := ⟨encode,encode_injective⟩

private theorem asTile_mask (L : Line) : line (asTile L).mask = L := encode_line L

theorem triple_cover {Q : Family} (h : EFLLeeg15.Lineair Q)
    {K : List Nat}
    (skel : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk K) :
    Exact ((triples Q).map asTile) (initial K) 0 := by
  let S := triples Q
  have pq : ∀ L ∈ S, L ∈ Q := fun L hL => (mem_filter.mp hL).1
  have extm {m : Nat} (hm : m ∈ K) : line m ∈ Q.filter (fun L => L.card ≠ 3) := by
    rw [skel]
    exact EFLLeeg15.mem_sk.mpr ⟨m,hm,rfl⟩
  have noShortBlocked (e : Nat) (L : Line) (hL : L ∈ S) (hx : HasCell L e) :
      ¬ ∃ m ∈ K, HasCell (line m) e := by
    rintro ⟨m,hm,u,hu,v,hv,uv,eq⟩
    obtain ⟨x,hx,y,hy,xy,ex⟩ := hx
    obtain ⟨rfl,rfl⟩ := cell_eq (eq.trans ex.symm)
    have hM := mem_filter.mp (extm hm)
    have eqL := EFLLeeg15.uniekL h (pq L hL) hM.1 (ne_of_lt xy) hx hy hu hv
    have low := (mem_filter.mp hL).2
    rw [eqL] at low
    omega
  refine ⟨?_,?_,?_,?_⟩
  · have eq : ((S.map asTile).filter (fun t => t.pair = true)) =
        (S.filter (fun L => L.card = 2)).map asTile := by
      rw [filter_map]
      congr 1
      exact filter_congr (fun L _ => encode_pair L)
    rw [eq,card_map]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro L mem
    obtain ⟨hl,sz⟩ := mem_filter.mp mem
    have tri : L.card = 3 := (mem_filter.mp hl).2
    omega
  · intro t ht
    obtain ⟨L,hL,rfl⟩ := mem_map.mp ht
    have atLeast := h.size L (pq L hL)
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (by omega : 1 < L.card)
    have ex : ∃ e, HasCell L e := by
      rcases lt_or_gt_of_ne ne with xy | xy
      · exact ⟨cell x y,x,hx,y,hy,xy,rfl⟩
      · exact ⟨cell y x,y,hy,x,hx,xy,rfl⟩
    obtain ⟨e,he⟩ := ex
    have b := (encode_edges L e).mpr he
    change (asTile L).edges.testBit e = true at b
    intro hz
    simp [hz] at b
  · intro t ht u hu ne e hte hue
    obtain ⟨L,hL,rfl⟩ := mem_map.mp ht
    obtain ⟨M,hM,rfl⟩ := mem_map.mp hu
    obtain ⟨x,hx,y,hy,xy,ex⟩ := (encode_edges L e).mp hte
    obtain ⟨i,hi,j,hj,ij,ey⟩ := (encode_edges M e).mp hue
    obtain ⟨rfl,rfl⟩ := cell_eq (ey.trans ex.symm)
    exact ne (congrArg asTile (EFLLeeg15.uniekL h (pq L hL) (pq M hM) (ne_of_lt xy) hx hy hi hj))
  · intro e
    rw [initial_spec]
    constructor
    · rintro ⟨⟨x,_,y,_,xy,ex⟩,no⟩
      obtain ⟨L,hL,hx,hy⟩ := h.cover x y (ne_of_lt xy)
      have small : L.card = 3 := by
        by_contra large
        have hK : L ∈ EFLLeeg15.sk K := by
          rw [← skel]
          exact mem_filter.mpr ⟨hL,by omega⟩
        obtain ⟨m,hm,rfl⟩ := EFLLeeg15.mem_sk.mp hK
        exact no ⟨m,hm,x,hx,y,hy,xy,ex⟩
      exact ⟨asTile L,mem_map_of_mem _ (mem_filter.mpr ⟨hL,small⟩),
        (encode_edges L e).mpr ⟨x,hx,y,hy,xy,ex⟩⟩
    · rintro ⟨t,ht,he⟩
      obtain ⟨L,hL,rfl⟩ := mem_map.mp ht
      have hh := (encode_edges L e).mp he
      have block := noShortBlocked e L hL hh
      obtain ⟨x,_,y,_,xy,eq⟩ := hh
      exact ⟨⟨x,mem_univ _,y,mem_univ _,xy,eq⟩,block⟩

theorem triple_available {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    {t : Tile} (ht : t ∈ (triples Q).map asTile) : t ∈ pool := by
  obtain ⟨L,hL,rfl⟩ := mem_map.mp ht
  obtain ⟨hq,small⟩ := mem_filter.mp hL
  have := size L hq
  exact encode_mem_pool (by omega)

end EFLM30Two
