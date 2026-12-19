module
public import EFL13.M33Three.LeafPadRegion
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pad
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {p q : P} {D : Finset C} {J : Finset (C ⊕ C)}

variable {S : Family} {F : Line}

theorem Region.outside (r : Region Q S F) (zero : degree Q p = 0)
    (t : count Q 3 = 11) (few : (centres Q).card ≤ 1) : False := by
  let W := Fᶜ.erase p
  let B := tri Q \ S
  let A := B.filter (fun T => T ⊆ W)
  have size := r.size
  have g := r.graph
  have n : p ∉ F := fun h => by have := r.three p h; have := g.le p; omega
  have w : W.card = 12 - F.card := by
    rw [show W = Fᶜ.erase p from rfl,card_erase_of_mem (mem_compl.mpr n),card_compl,Fintype.card_fin]
    omega
  have b : B.card = 11 - F.card := by
    unfold B
    rw [card_sdiff_of_subset g.sub,r.same]
    exact congrArg (fun k : Nat => k - F.card) t
  have edge (T) (ht : T ∈ B \ A) : ∃ x ∈ T, x ∈ F ∧ degree Q x = 4 := by
    obtain ⟨m,miss⟩ := mem_sdiff.mp ht
    have no : ¬ T ⊆ W := fun h => miss (mem_filter.mpr ⟨m,h⟩)
    obtain ⟨x,hx,out⟩ := not_subset.mp no
    obtain ⟨tq,ns⟩ := mem_sdiff.mp m
    have ne : x ≠ p := by
      rintro rfl
      have : 0 < degree Q x := card_pos.mpr ⟨T,mem_filter.mpr ⟨tq,hx⟩⟩
      omega
    have xf : x ∈ F := by
      by_contra nf
      exact out (mem_erase.mpr ⟨ne,mem_compl.mpr nf⟩)
    have sub : insert T (atPt S x) ⊆ atPt (tri Q) x :=
      insert_subset (mem_filter.mpr ⟨tq,hx⟩) (filter_subset_filter _ g.sub)
    have le := card_le_card sub
    rw [card_insert_of_notMem (show T ∉ atPt S x from fun h => ns (mem_filter.mp h).1)] at le
    change d S x + 1 ≤ degree Q x at le
    have := r.three x xf
    have := g.top x
    exact ⟨x,hx,xf,by omega⟩
  have atMost : (B \ A).card ≤ 1 := by
    apply card_le_one.mpr
    intro T ht V hv
    obtain ⟨x,xt,xf,dx⟩ := edge T ht
    obtain ⟨y,yv,_,dy⟩ := edge V hv
    have e : x = y := card_le_one.mp few x (mem_filter.mpr ⟨mem_univ _,dx⟩)
      y (mem_filter.mpr ⟨mem_univ _,dy⟩)
    subst y
    have count : (atPt (tri Q) x \ atPt S x).card ≤ 1 := by
      rw [card_sdiff_of_subset (show atPt S x ⊆ atPt (tri Q) x from filter_subset_filter _ g.sub)]
      change degree Q x - d S x ≤ 1
      rw [dx,r.three x xf]
    have mem (U) (h : U ∈ B \ A) (u : x ∈ U) : U ∈ atPt (tri Q) x \ atPt S x := by
      obtain ⟨m,n⟩ := mem_sdiff.mp (mem_sdiff.mp h).1
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨m,u⟩,fun k => n (mem_filter.mp k).1⟩
    exact card_le_one.mp count T (mem _ ht xt) V (mem _ hv yv)
  rw [card_sdiff_of_subset (show A ⊆ B from filter_subset _ _)] at atMost
  have sub : A ⊆ tri Q := (show A ⊆ B from filter_subset _ _).trans sdiff_subset
  have inner (T) (h : T ∈ A) : T ⊆ W := (mem_filter.mp h).2
  by_cases small : F.card = 7
  · obtain ⟨Z,hZ,z⟩ := exists_subset_card_eq (show 3 ≤ A.card by omega)
    exact noThree g.lin (hZ.trans sub) z (F:=W) (by omega) (fun T h => inner T (hZ h))
  obtain ⟨Z,hZ,z⟩ := exists_subset_card_eq (show 2 ≤ A.card by omega)
  obtain ⟨U,V,ne,e⟩ := card_eq_two.mp z
  have u := hZ (show U ∈ Z by simp [e])
  have v := hZ (show V ∈ Z by simp [e])
  obtain ⟨a,da⟩ := mem_filter.mp (sub u)
  obtain ⟨b,db⟩ := mem_filter.mp (sub v)
  have := g.lin U a V b ne
  have := card_union_add_card_inter U V
  have := card_le_card (union_subset (inner U u) (inner V v))
  omega

end Pad
end EFL13M33Three.Outside.Regular.Leaf
