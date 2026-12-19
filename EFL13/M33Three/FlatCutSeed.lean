module
public import EFL13.M33Three.FlatCutTwo
@[expose] public section
namespace EFL13M33Three.Outside.Regular.FlatCut
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}
variable {R : Family}

theorem seed (pair : Pairs R) (size : T.card = 3) (out : x ∉ T)
    (many : 4 ≤ (atPt R x).card) : ∃ L ∈ R, x ∈ L ∧ ¬ (L ∩ T).Nonempty := by
  by_contra! no
  have sub : atPt R x ⊆ T.image (fun p => ({x,p} : Line)) := by
    intro L hl
    obtain ⟨m,xl⟩ := mem_filter.mp hl
    obtain ⟨y,hy⟩ := no L m xl
    obtain ⟨yl,yt⟩ := mem_inter.mp hy
    have ne : x ≠ y := by grind
    exact mem_image.mpr ⟨y,yt,eq_of_subset_of_card_le
      (insert_subset xl (singleton_subset_iff.mpr yl)) (by rw [pair L m,card_pair ne])⟩
  have := (card_le_card sub).trans card_image_le
  omega

theorem seeded (pair : Pairs R) (size : T.card = 3) (out : x ∉ T)
    (many : 4 ≤ (atPt R x).card) :
    ∃ M ⊆ insert T R, T ∈ M ∧ One M ∧ (∃ L ∈ R, x ∈ L ∧ L ∈ M) ∧
      ∀ L ∈ R, ∃ U ∈ M, (L ∩ U).Nonempty := by
  obtain ⟨E,em,xe,free⟩ := seed pair size out many
  classical
  let W := (insert T R).powerset.filter (fun S => T ∈ S ∧ E ∈ S ∧ One S)
  have ex : W.Nonempty := by
    refine ⟨{T,E},mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem em))),
      by simp,by simp,?_⟩⟩
    intro U hu V hv ne
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    all_goals first | contradiction | exact free | rw [inter_comm]; exact free
  obtain ⟨M,hm,best⟩ := exists_max_image W card ex
  obtain ⟨sub,tm,ee,one⟩ := mem_filter.mp hm
  refine ⟨M,mem_powerset.mp sub,tm,one,⟨E,em,xe,ee⟩,?_⟩
  intro L hl
  by_cases lm : L ∈ M
  · exact ⟨L,lm,by rw [inter_self]; exact card_pos.mp (by rw [pair L hl]; decide)⟩
  by_contra! no
  have yes : insert L M ∈ W := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_insert_of_mem hl)
      (mem_powerset.mp sub)),mem_insert_of_mem tm,mem_insert_of_mem ee,?_⟩
    intro X hx Y hy ne
    rcases mem_insert.mp hx with rfl|a <;> rcases mem_insert.mp hy with rfl|b
    · contradiction
    · simp [no Y b]
    · rw [inter_comm]; simp [no X a]
    · exact one X a Y b ne
  have := best _ yes
  rw [card_insert_of_notMem lm] at this
  omega
end EFL13M33Three.Outside.Regular.FlatCut
