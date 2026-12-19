module
public import EFL13.M33Three.FlatCutClose
@[expose] public section
namespace EFL13M33Three.Outside.Regular.FlatCut
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}
variable {S : Family} {a z : Fin 13}

theorem one_overlap (ok : Six S) (one : (atPt S a).card = 1) (L : Line) (hl : L ∈ S) (non : L.Nonempty) :
    ∃ c, Paint S c ∧ ∃ q ∈ L, ((atPt S a).image c ∩ (atPt S q).image c).Nonempty := by
  obtain ⟨A,eq⟩ := card_eq_one.mp one
  have ha : A ∈ atPt S a := by rw [eq]; simp
  obtain ⟨c,hc⟩ := ok
  by_cases found : ∃ q ∈ L, c A ∈ (atPt S q).image c
  · obtain ⟨q,hq,m⟩ := found
    exact ⟨c,hc,q,hq,c A,mem_inter.mpr ⟨mem_image_of_mem c ha,m⟩⟩
  have fresh : c A ∉ (touch S L).image c := by
    intro m
    obtain ⟨B,hb,e⟩ := mem_image.mp m
    obtain ⟨q,hq⟩ := (mem_filter.mp hb).2
    exact found ⟨q,(mem_inter.mp hq).1,mem_image.mpr
      ⟨B,mem_filter.mpr ⟨(adjacent_data hb).2,(mem_inter.mp hq).2⟩,e⟩⟩
  have next := put_back (paint_sub (erase_subset L S) hc) (c A) fresh
  obtain ⟨q,hq⟩ := non
  exact ⟨_,next,q,hq,c A,mem_inter.mpr ⟨mem_image.mpr ⟨A,ha,by simp [changeAt]⟩,
    mem_image.mpr ⟨L,mem_filter.mpr ⟨hl,hq⟩,by simp [changeAt]⟩⟩⟩

theorem star (ok : Six S) (one : (atPt S a).card = 1) (m : ({x,y,z} : Line) ∈ S)
    (dx : (atPt S x).card ≤ 3) (dy : (atPt S y).card ≤ 3) (dz : (atPt S z).card ≤ 3) :
    Six (insert {a,z} (insert {a,y} (insert {a,x} S))) := by
  obtain ⟨c,hc,p,pm,overlap⟩ := one_overlap ok one _ m (by simp)
  let opts (q) : Palette := ((atPt S a ∪ atPt S q).image c)ᶜ
  have size {q} (hq : (atPt S q).card ≤ 3) : 2 ≤ (opts q).card := by
    unfold opts
    rw [card_compl,Fintype.card_fin]
    have := (card_image_le (f:=c) (s:=atPt S a ∪ atPt S q)).trans (card_union_le _ _)
    omega
  have spread : 3 ≤ (opts x ∪ opts y ∪ opts z).card := by
    simp only [mem_insert,mem_singleton] at pm
    have sub : opts p ⊆ opts x ∪ opts y ∪ opts z := by
      intro r hr
      simp only [mem_union]
      grind
    apply le_trans _ (card_le_card sub)
    have h : (atPt S p).card ≤ 3 := by grind
    have := card_pos.mpr overlap
    have := card_union_add_card_inter ((atPt S a).image c) ((atPt S p).image c)
    have := (card_image_le (f:=c) (s:=atPt S a)).trans one.le
    have := (card_image_le (f:=c) (s:=atPt S p)).trans h
    unfold opts
    rw [card_compl,Fintype.card_fin,image_union]
    omega
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := TripleLow.distinct (size dx) (size dy) (size dz) spread
  exact Single.three hc (free_pair (mem_compl.mp hi)) (free_pair (mem_compl.mp hj))
    (free_pair (mem_compl.mp hk)) ij ik jk
end EFL13M33Three.Outside.Regular.FlatCut
