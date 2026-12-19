module
public import EFL13.M33Three.LeafTablePaint
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

omit [Fintype ι] in
theorem countPairs (lin : Linear Q) (sub : H ⊆ pairs Q) (p : P) :
    d (pairs Q \ H) p + d H p ≤ 12 - 2 * degree Q p := by
  by_cases pos : 1 ≤ degree Q p
  · exact Duo.decrease lin sub p pos
  have room : d (pairs Q) p ≤ 12 := by
    have le : neighbours (pairs Q) p ⊆ univ.erase p := by
      intro q m
      exact mem_erase.mpr ⟨by rintro rfl; exact Five.loop _ (near.mp m),mem_univ _⟩
    have h := (reach (fun U u => (mem_filter.mp u).2) p).trans (card_le_card le)
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
    exact h
  have cut : atPt (pairs Q \ H) p = atPt (pairs Q) p \ atPt H p := by
    ext U
    simp only [atPt,mem_filter,mem_sdiff]
    tauto
  have inc : atPt H p ⊆ atPt (pairs Q) p := filter_subset_filter _ sub
  have eq : d (pairs Q \ H) p + d H p = d (pairs Q) p := by
    unfold d
    rw [cut,card_sdiff_of_subset inc,Nat.sub_add_cancel (card_le_card inc)]
  omega

theorem Plan.small (lin : Linear Q) (inj : Function.Injective v) (ok : Paint (tri Q) c)
    (s : Plan (links Q v) (bans Q c v) T B W) (a : ι) :
    d (pairs Q \ edges v B) (v a) ≤ 7 + (req v W (v a)).card := by
  have bound := countPairs lin s.sub (v a)
  have pay := s.pay a
  rw [banSize ok] at pay
  have lower := Duo.lower (H:=edges v B) (v a) ((assigned B a).image v) (by
    intro p hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hp
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_image.mpr ⟨b,hb,rfl⟩⟩)
  rw [card_image_of_injective _ inj] at lower
  rw [onReq inj]
  omega

theorem gapEdge (m : ({v a,v b} : Line) ∈ pairs Q \ edges v B) :
    links Q v a b ∧ B a b = none := by
  obtain ⟨g,n⟩ := mem_sdiff.mp m
  refine ⟨g,?_⟩
  by_contra e
  exact n (mem_biUnion.mpr ⟨a,mem_univ _,mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩⟩)

theorem Plan.inside (s : Plan (links Q v) F T B W) :
    ∀ p ∈ lows v, ∀ q ∈ lows v, ∀ r ∈ lows v, ({p,q} : Line) ∈ pairs Q \ edges v B →
      ({p,r} : Line) ∈ pairs Q \ edges v B → q = r := by
  intro p h q j r k m n
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  obtain ⟨b,_,rfl⟩ := mem_image.mp j
  obtain ⟨d,_,rfl⟩ := mem_image.mp k
  obtain ⟨x,g⟩ := gapEdge m
  obtain ⟨y,e⟩ := gapEdge n
  exact congrArg v (s.gap a b d x y g e)

end Table
end EFL13M33Three.Outside.Regular.Leaf
