module
public import EFL13.M33Three.LeafPadWalk
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pad
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {p q : P} {D : Finset C} {J : Finset (C ⊕ C)}

theorem covered (lin : Linear Q) (cov : Covers Q)
    (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (zero : degree Q p = 0) (low : ∀ x, x ≠ p → 2 ≤ degree Q x)
    (top : ∀ x, degree Q x ≤ 4) (sep : apart Q) (t : count Q 3 = 11)
    (six : Six (tri Q)) : Colorable Q := by
  obtain ⟨D,s0⟩ := plan zero low top sep t
  obtain ⟨b,hb,short,few⟩ := even t.le six
  obtain ⟨f,inj,good⟩ := matchSlots s0 zero top short few
  let g := fun i : C => f (.inl i)
  let L := univ.image g
  have s : Choice Q p L := extract s0 zero inj good
  have edges := edges lin cov cap zero s
  have same : moved Q p g = spokes p L := by
    ext T
    constructor
    · intro h
      obtain ⟨i,e⟩ := (mem_filter.mp h).2
      exact mem_image.mpr ⟨g i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,e.symm⟩
    intro h
    refine mem_filter.mpr ⟨edges h,?_⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨i,rfl⟩
  have free (i) : g i ∈ avail Q b p i := by
    refine mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,?_,(mem_filter.mp (good (.inl i))).2⟩)
    intro hit
    obtain ⟨T,ht,_⟩ := mem_image.mp hit
    have : 0 < degree Q p := card_pos.mpr ⟨T,ht⟩
    omega
  obtain ⟨v,valid⟩ := gifts hb g free
  rw [same] at valid
  let R := pairs Q \ spokes p L
  let H := tri Q ∪ spokes p L
  have pair : Pairs R := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have dis : Disjoint H R := by
    apply disjoint_left.mpr
    intro T ht hr
    have old := (mem_union.mp ht).resolve_right (mem_sdiff.mp hr).2
    have := (mem_filter.mp old).2
    have := pair T hr
    omega
  have tr := s.move edges
  obtain ⟨b,hb,_⟩ := walk pair dis (tr.room lin low) (s.framed tr lin cov cap low)
    (s.many zero tr) v valid
  have sub : Q ⊆ H ∪ R := by
    intro T ht
    by_cases has : T ∈ spokes p L
    · exact mem_union_left _ (mem_union_right _ has)
    have := sz T ht
    have := cap T ht
    by_cases three : T.card = 3
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht,three⟩))
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,by omega⟩,has⟩)
  refine ⟨fun T => b T.val,?_⟩
  rintro A B ne ⟨x,hx,hy⟩ e
  exact ne (Subtype.ext (hb x (mem_filter.mpr ⟨sub A.property,hx⟩)
    (mem_filter.mpr ⟨sub B.property,hy⟩) e))


end Pad
end EFL13M33Three.Outside.Regular.Leaf
