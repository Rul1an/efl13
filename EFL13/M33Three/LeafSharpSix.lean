module
public import EFL13.M33Three.LeafSharpPressure
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}
theorem Dense.empty (g : Dense Q S) (budget : (high Q).card + 2 * (centres Q).card ≤ 7)
    (pos : 0 < (centres Q).card) (non : S.Nonempty) : False := by
  obtain ⟨T,ht⟩ := non
  have n := (mem_filter.mp (g.sub ht)).2
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < T.card)
  have linS : Linear S := by
    intro U u V v
    exact g.lin U (mem_filter.mp (g.sub u)).1 V (mem_filter.mp (g.sub v)).1
  have eq : tri S = S := filter_true_of_mem (fun U u => (mem_filter.mp (g.sub u)).2)
  have low : 3 ≤ degree S p := by
    unfold degree
    rw [eq]
    exact g.noSmall budget ht hp
  have size := support_size linS p (by omega)
  have sub : support S p ⊆ high Q ∪ centres Q := by
    intro q hq
    obtain ⟨U,u,m⟩ := mem_biUnion.mp hq
    have j := (mem_filter.mp u).1
    change U ∈ tri S at j
    rw [eq] at j
    have := (g.noSmall budget j (show q ∈ U from m)).trans (g.le q)
    have := g.top q
    simp only [high,centres,mem_union,mem_filter,mem_univ,true_and]
    omega
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

theorem six (lin : Linear Q) (top : ∀ x, degree Q x ≤ 4) (sep : apart Q)
    (budget : (high Q).card + 2 * (centres Q).card ≤ 7) (pos : 0 < (centres Q).card) :
    Six (tri Q) := by
  suffices h : Degenerate 5 (tri Q) from colour_of_degenerate h
  by_contra fail
  unfold Degenerate at fail
  push Not at fail
  obtain ⟨S,sub,non,big⟩ := fail
  have g : Dense Q S := ⟨lin,top,sep,sub,big⟩
  exact g.empty budget pos non

theorem fourThree (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (t : count Q 3 = 11) (top : ∀ x, degree Q x ≤ 4) (sep : apart Q)
    (low : ∀ x, 2 ≤ degree Q x) : Colorable Q := by
  by_cases pos : 0 < (centres Q).card
  · have m := mass low top t
    have := twoMax sep t
    exact three_suffices lin sz cap low (by omega) (by change 3 ≤ (high Q).card; omega) (six lin top sep m.le pos)
  apply Five.degreeThree lin sz cap t.ge
  intro x
  have ne : degree Q x ≠ 4 := fun h =>
    pos (card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  have := top x
  omega
end Sharp
end EFL13M33Three.Outside.Regular.Leaf
