module
public import EFL13.M33Three.ShortWalkSix
public import EFL13.F3Colour
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset EFLF3
variable {H S : Family} {L : Line}

theorem neighbourhood (m : L ∈ S) (k : ℕ) (bound : ∀ p, d S p ≤ k+1) :
    (nbrs S L).card ≤ L.card * k := by
  let f := fun p => (atPt S p).erase L
  have within : nbrs S L ⊆ L.biUnion f := by
    intro T ht
    obtain ⟨st,ne,p,hp⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨p,(mem_inter.mp hp).1,
      mem_erase.mpr ⟨ne,mem_filter.mpr ⟨st,(mem_inter.mp hp).2⟩⟩⟩
  have each (p) (hp : p ∈ L) : (f p).card ≤ k := by
    unfold f
    rw [card_erase_of_mem (show L ∈ atPt S p from mem_filter.mpr ⟨m,hp⟩)]
    have b : (atPt S p).card ≤ k+1 := bound p
    omega
  exact ((card_le_card within).trans card_biUnion_le).trans
    ((sum_le_sum each).trans (by rw [sum_const,smul_eq_mul]))

theorem seven_colours (sz : ∀ L ∈ H, 2 ≤ L.card) (cap : ∀ L ∈ H, L.card ≤ 3)
    (all : ∀ p, d H p ≤ 4) (top : ∀ p, degree H p ≤ 3) :
    ∃ c : Line → Fin 7, Valid H c := by
  have peel : Degenerate 6 H := by
    intro S sub non
    by_cases two : ∃ L ∈ S, L.card = 2
    · obtain ⟨T,st,t⟩ := two
      exact ⟨T,st,(neighbourhood st 3 (fun p =>
        (card_le_card (filter_subset_filter (p ∈ ·) sub)).trans (all p))).trans (by rw [t])⟩
    obtain ⟨T,st⟩ := non
    have incl : S ⊆ tri H := by
      intro A sa
      have ne : A.card ≠ 2 := fun e => two ⟨A,sa,e⟩
      have := sz A (sub sa)
      exact mem_filter.mpr ⟨sub sa,le_antisymm (cap _ (sub sa)) (by omega)⟩
    exact ⟨T,st,(neighbourhood st 2 (fun p =>
      (card_le_card (filter_subset_filter (p ∈ ·) incl)).trans (top p))).trans
      (by rw [(mem_filter.mp (incl st)).2])⟩
  obtain ⟨c,h⟩ := colour_of_degenerate peel
  refine ⟨c,?_⟩
  intro p A ha B hb eq
  obtain ⟨a,pa⟩ := mem_filter.mp ha
  obtain ⟨b,pb⟩ := mem_filter.mp hb
  by_contra ne
  exact h A a B b ne ⟨p,mem_inter.mpr ⟨pa,pb⟩⟩ eq

theorem six_in_seven (sz : ∀ L ∈ H, 2 ≤ L.card) (cap : ∀ L ∈ H, L.card ≤ 3)
    (all : ∀ p, d H p ≤ 4) (top : ∀ p, degree H p ≤ 3)
    (c : Line → Fin 7) (hc : Valid S c) (small : ∀ T ∈ S, (c T).val < 6) :
    Colorable (H ∪ S) := by
  obtain ⟨b,hb⟩ := seven_colours sz cap all top
  let v (T : Line) := if h : T ∈ S then (⟨(c T).val+7,by have := small T h; omega⟩ : Fin 13)
    else (⟨(b T).val,by have := (b T).isLt; omega⟩ : Fin 13)
  refine ⟨fun T => v T.val,?_⟩
  rintro A B ne ⟨p,pa,pb⟩ eq
  apply ne
  apply Subtype.ext
  have e := congrArg Fin.val eq
  dsimp only [v] at e
  split at e <;> split at e <;> simp only at e
  · rename_i h j
    exact hc p (mem_filter.mpr ⟨h,pa⟩) (mem_filter.mpr ⟨j,pb⟩)
      (Fin.ext (Nat.add_right_cancel e))
  · have := (b B.val).isLt; omega
  · have := (b A.val).isLt; omega
  rename_i h j
  exact hb p (mem_filter.mpr ⟨(mem_union.mp A.property).resolve_right h,pa⟩)
    (mem_filter.mpr ⟨(mem_union.mp B.property).resolve_right j,pb⟩) (Fin.ext e)
end EFL13M33Three.Outside.Regular.Walk
