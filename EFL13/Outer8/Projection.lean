module
public import EFL13.Outer8.Fill
public import EFL13.Rank5Local.Assemble5
@[expose] public section
namespace EFLOuter8
open Finset EFL13Rank5
variable {F : Finset LL.Line} {L : LL.Line}
def cut (j : Pt ↪ LL.P) (M : LL.Line) : Block := univ.filter (fun x => j x ∈ M)
@[simp] theorem mem_cut (j : Pt ↪ LL.P) (M : LL.Line) (x : Pt) : x ∈ cut j M ↔ j x ∈ M := by simp [cut]
def projected (j : Pt ↪ LL.P) (F : Finset LL.Line) := (F.image (cut j)).filter (fun b => 2 ≤ b.card)

private theorem subset_cut (j : Pt ↪ LL.P) {M : LL.Line} : (cut j M).map j ⊆ M := by
  intro x mem
  obtain ⟨y,h,rfl⟩ := mem_map.mp mem
  exact (mem_cut ..).mp h

theorem projected_space (g : LL.Space F) (cap : ∀ M ∈ F, M ≠ L → M.card ≤ 4)
    (j : Pt ↪ LL.P) (outside : ∀ x, j x ∉ L) : Space (projected j F) := by
  have empty : cut j L = ∅ := by ext x; simp [outside]
  constructor
  · intro b m
    obtain ⟨m,lo⟩ := mem_filter.mp m
    obtain ⟨M,hm,rfl⟩ := mem_image.mp m
    have ne : M ≠ L := by rintro rfl;rw [empty] at lo;simp at lo
    exact ⟨lo, (by simpa using card_le_card (subset_cut j (M := M)) : (cut j M).card ≤ M.card).trans (cap M hm ne)⟩
  · intro a ha b hb ne
    obtain ⟨A,am,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    obtain ⟨B,bm,rfl⟩ := mem_image.mp (mem_filter.mp hb).1
    have sub : ((cut j A ∩ cut j B).map j) ⊆ A ∩ B := by
      intro x m
      obtain ⟨y,h,rfl⟩ := mem_map.mp m
      exact mem_inter.mpr ⟨(mem_cut ..).mp (mem_inter.mp h).1,(mem_cut ..).mp (mem_inter.mp h).2⟩
    exact (by simpa using card_le_card sub : (cut j A ∩ cut j B).card ≤ (A ∩ B).card).trans
      (g.linear A am B bm (fun e => ne (congrArg (cut j) e)))
  · intro b two
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp two
    obtain ⟨M,hm,xm,ym⟩ := g.complete (j x) (j y) (j.injective.ne ne)
    have sub : b ⊆ cut j M := by
      rw [eq]; exact insert_subset ((mem_cut ..).mpr xm) (singleton_subset_iff.mpr ((mem_cut ..).mpr ym))
    exact ⟨cut j M,mem_filter.mpr ⟨mem_image.mpr ⟨M,hm,rfl⟩,two ▸ card_le_card sub⟩,sub⟩

theorem projected_high (j : Pt ↪ LL.P) (outside : ∀ x, j x ∉ L) :
    (high (projected j F)).map j ⊆ H67 F L := by
  intro y m
  obtain ⟨x,h,rfl⟩ := mem_map.mp m
  have lo := (mem_filter.mp h).2
  let A := LL.thru (LL.Anc F L) (j x)
  let O := LL.thru (LL.Out F L) (j x)
  have incl : (projected j F).filter (x ∈ ·) ⊆ (A ∪ O).image (cut j) := by
    intro b bm
    obtain ⟨bproj,xb⟩ := mem_filter.mp bm
    obtain ⟨mem,sz⟩ := mem_filter.mp bproj
    obtain ⟨M,hm,rfl⟩ := mem_image.mp mem
    have sub : (cut j M).map j ⊆ M \ L := by
      intro z m
      obtain ⟨v,hv,rfl⟩ := mem_map.mp m
      exact mem_sdiff.mpr ⟨(mem_cut ..).mp hv,outside v⟩
    have two : 2 ≤ (M \ L).card := sz.trans (by simpa using card_le_card sub)
    have mx := (mem_cut ..).mp xb
    have ne : M ≠ L := fun e => outside x (e ▸ mx)
    have hp : M ∈ LL.Hp F L := mem_filter.mpr ⟨hm,.inr two⟩
    refine mem_image.mpr ⟨M,?_,rfl⟩
    rcases (LL.hp_cases hp).resolve_left ne with a | o
    · exact mem_union_left _ (LL.mem_thru.mpr ⟨a,mx⟩)
    · exact mem_union_right _ (LL.mem_thru.mpr ⟨o,mx⟩)
  have bound := (card_le_card incl).trans (card_image_le.trans (card_union_le A O))
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,outside x⟩,lo.trans bound⟩

theorem outer_labels (five : L.card = 5) : ∃ j : Pt ↪ LL.P, ∀ x, j x ∉ L := by
  let S := (univ : Finset LL.P) \ L
  have sz : Fintype.card ↥S = 8 := by simp [S,five]
  let e := (Fintype.equivFinOfCardEq sz).symm
  let j : Pt ↪ LL.P := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  exact ⟨j, fun x => (mem_sdiff.mp (e x).property).2⟩
end EFLOuter8
