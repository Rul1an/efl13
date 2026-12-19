module
public import EFL13.M33Three.LeafTableDegrees
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

theorem Plan.solve (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (inj : Function.Injective v) (outer : ∀ p ∉ lows v, 3 ≤ degree Q p)
    (ok : Paint (tri Q) c) (light : ∀ i ∈ T, (zoneOf Q c i).card ≤ 6)
    (s : Plan (links Q v) (bans Q c v) T B W) : Colorable Q := by
  let M := edges v B
  let R := pairs Q \ M
  obtain ⟨f,valid,keep,tag⟩ := s.paint inj ok
  have pair : Pairs R := fun U m => (mem_filter.mp (mem_sdiff.mp m).1).2
  have dis : Disjoint (tri Q ∪ M) R := by
    apply disjoint_left.mpr
    intro U u r
    have := (mem_filter.mp ((mem_union.mp u).resolve_right (mem_sdiff.mp r).2)).2
    have := pair U r
    omega
  have out (p) (m : p ∉ lows v) : d R p ≤ 6 := Duo.otherCap lin s.sub (outer p m)
  have pay (p) : d R p ≤ 7 + (req v W p).card := by
    by_cases h : p ∈ lows v
    · obtain ⟨a,_,rfl⟩ := mem_image.mp h
      exact s.small lin inj ok a
    have := out p h
    omega
  have openC (p i) (m : i ∈ req v W p) :
      p ∈ lows v ∧ neighbours R p ⊆ (lows v)ᶜ ∧ i ∉ used (tri Q ∪ M) f p := by
    obtain ⟨a,rfl,u⟩ := outsideReq _ _ m
    refine ⟨mem_image_of_mem _ (mem_univ _),?_,?_⟩
    · intro q e
      apply mem_compl.mpr
      intro ql
      obtain ⟨b,_,rfl⟩ := mem_image.mp ql
      obtain ⟨g,n⟩ := gapEdge (near.mp e)
      rw [s.cross a b g n] at u
      exact notMem_empty _ u
    intro h
    obtain ⟨U,t,rfl⟩ := mem_image.mp h
    obtain ⟨w,x⟩ := mem_filter.mp t
    rcases mem_union.mp w with l|l
    · exact (s.openC a _ u).2 (mem_image.mpr ⟨U,mem_filter.mpr ⟨l,x⟩,(keep _ l).symm⟩)
    obtain ⟨d,b,e,_,k⟩ := s.point (tag U l) x
    have eq := inj e
    subst d
    exact (s.free a b _ k).2 u
  have small (p i) (m : i ∈ req v W p) :
      ((lows v)ᶜ.filter fun q => i ∈ used (tri Q ∪ M) f q).card ≤ 6 := by
    obtain ⟨a,rfl,u⟩ := outsideReq _ _ m
    apply le_trans _ (light i (s.openC a i u).1)
    apply card_le_card
    intro q r
    obtain ⟨ql,w⟩ := mem_filter.mp r
    obtain ⟨U,t,rfl⟩ := mem_image.mp w
    obtain ⟨j,x⟩ := mem_filter.mp t
    rcases mem_union.mp j with l|l
    · exact mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨l,(keep _ l).symm⟩,x⟩
    obtain ⟨d,_,rfl,_⟩ := s.point (tag U l) x
    exact (mem_compl.mp ql (mem_image_of_mem _ (mem_univ _))).elim
  have twice (i) : (univ.filter fun p => i ∈ req v W p).card ≤ 2 := by
    apply le_trans _ ((card_image_le (f:=v)).trans (s.twice i))
    apply card_le_card
    intro p m
    obtain ⟨a,rfl,u⟩ := outsideReq _ _ (mem_filter.mp m).2
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,u⟩)
  obtain ⟨b,hb,_⟩ := Reserve.extend valid dis pair pay out s.inside openC small twice
  have sub : Q ⊆ (tri Q ∪ M) ∪ R := by
    intro U m
    by_cases pa : U.card = 2
    · by_cases insideU : U ∈ M
      · exact mem_union_left _ (mem_union_right _ insideU)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨m,pa⟩,insideU⟩)
    have := sz U m
    have := cap U m
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨m,by omega⟩))
  refine ⟨fun U => b U.val,?_⟩
  rintro X Y ne ⟨p,hp,hq⟩ h
  exact ne (Subtype.ext (hb p (mem_filter.mpr ⟨sub X.property,hp⟩)
    (mem_filter.mpr ⟨sub Y.property,hq⟩) h))

end Table
end EFL13M33Three.Outside.Regular.Leaf
