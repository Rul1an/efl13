module
public import EFL13.M33Three.ReserveLast
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}
variable {a b p : Fin 13}

def Flex (A : Family) (x a : Fin 13) :=
    ∃ c, Paint A c ∧ ((atPt A x ∪ atPt A a).image c).card ≤ 4

theorem spend (ok : Flex A x a) (dx : (atPt A x).card ≤ 2) (db : (atPt A b).card ≤ 3) :
    Six (insert {x,a} (insert {x,b} A)) := by
  obtain ⟨c,hc,small⟩ := ok
  obtain ⟨i,_,mi⟩ := exists_mem_notMem_of_card_lt_card
    (show ((atPt A x ∪ atPt A b).image c).card < (univ : Finset (Fin 6)).card by
      rw [card_univ,Fintype.card_fin]; exact (card_image_le.trans (card_union_le _ _)).trans_lt (by omega))
  obtain ⟨j,_,mj⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert i ((atPt A x ∪ atPt A a).image c)).card < (univ : Finset (Fin 6)).card by
      rw [card_univ,Fintype.card_fin]
      have := card_insert_le i ((atPt A x ∪ atPt A a).image c)
      omega)
  have ne : i ≠ j := fun e => mj (mem_insert.mpr (.inl e.symm))
  exact ⟨_,paint_add (paint_add hc (free_pair mi))
    ((free_pair (fun e => mj (mem_insert_of_mem e))).next ne)⟩

theorem overlap {c : Line → Fin 6} (hc : Paint A c) (dx : (atPt A x).card ≤ 2)
    (da : (atPt A a).card ≤ 3) {i : Fin 6}
    (ix : i ∈ (atPt A x).image c) (ia : i ∈ (atPt A a).image c) : Flex A x a := by
  refine ⟨c,hc,?_⟩
  rw [image_union]
  have := card_union_add_card_inter ((atPt A x).image c) ((atPt A a).image c)
  have := card_pos.mpr (show ((atPt A x).image c ∩ (atPt A a).image c).Nonempty from
    ⟨i,mem_inter.mpr ⟨ix,ia⟩⟩)
  have : ((atPt A x).image c).card ≤ 2 := card_image_le.trans dx
  have : ((atPt A a).image c).card ≤ 3 := card_image_le.trans da
  omega

theorem flexible (ok : Six A) (dx : (atPt A x).card ≤ 2) (dz : (atPt A z).card ≤ 2)
    (da : (atPt A a).card ≤ 3) (dp : (atPt A p).card ≤ 3) (hl : L ∈ A)
    (shape : L = {x,z,p}) (na : a ∉ L) : Flex A x a ∨ Flex A z a := by
  obtain ⟨c,hc⟩ := ok
  by_cases small : ((atPt A a).image c).card ≤ 2
  · left
    refine ⟨c,hc,?_⟩
    rw [image_union]
    have : ((atPt A x).image c).card ≤ 2 := card_image_le.trans dx
    exact (card_union_le _ _).trans (by omega)
  have pl : p ∈ L := by simp [shape]
  obtain ⟨i,ia,ip⟩ := exists_mem_notMem_of_card_lt_card
    (show (((atPt A p).erase L).image c).card < ((atPt A a).image c).card by
      apply lt_of_le_of_lt card_image_le
      rw [card_erase_of_mem (show L ∈ atPt A p from mem_filter.mpr ⟨hl,pl⟩)]
      omega)
  by_cases ix : i ∈ (atPt A x).image c
  · exact .inl (overlap hc dx da ix ia)
  by_cases iz : i ∈ (atPt A z).image c
  · exact .inr (overlap hc dz da iz ia)
  have fresh : i ∉ (touch A L).image c := by
    intro hit
    obtain ⟨U,hu,eu⟩ := mem_image.mp hit
    obtain ⟨u,q,hq⟩ := mem_filter.mp hu
    obtain ⟨ne,ua⟩ := mem_erase.mp u
    obtain ⟨ql,qu⟩ := mem_inter.mp hq
    rw [shape,mem_insert,mem_insert,mem_singleton] at ql
    rcases ql with rfl|rfl|rfl
    · exact ix (mem_image.mpr ⟨U,mem_filter.mpr ⟨ua,qu⟩,eu⟩)
    · exact iz (mem_image.mpr ⟨U,mem_filter.mpr ⟨ua,qu⟩,eu⟩)
    · exact ip (mem_image.mpr ⟨U,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨ua,qu⟩⟩,eu⟩)
  left
  apply overlap (i:=i) (put_back (paint_sub (erase_subset L A) hc) i fresh) dx da
  · exact mem_image.mpr ⟨L,mem_filter.mpr ⟨hl,by simp [shape]⟩,by simp [changeAt]⟩
  obtain ⟨V,hv,ev⟩ := mem_image.mp ia
  have ne : V ≠ L := by rintro rfl; exact na (mem_filter.mp hv).2
  exact mem_image.mpr ⟨V,hv,by simp [changeAt,ne,ev]⟩
end EFL13M33Three.Outside.Regular.Reserve
