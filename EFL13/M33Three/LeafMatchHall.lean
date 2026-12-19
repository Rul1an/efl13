module
public import EFL13.M33Three.LeafMatchSplit
public import Mathlib.Combinatorics.Hall.Basic
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace DoubleStar
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {x y z p : P} {U V W T D : Line} {B S : Family} {f : Line → Line}

def options (B : Family) (T : Line) := B.filter (fun L => Disjoint T L)

theorem hall (h : H.card = 4) (b : B.card = 4)
    (left : ∀ T ∈ H, 2 ≤ (options B T).card)
    (right : ∀ T ∈ B, 2 ≤ (options H T).card) : ∃ f, Partners H B f := by
  let G := fun t : ↥H => options B t.val
  have large (S : Family) (sub : S ⊆ H) (n : 2 < S.card) : B ⊆ S.biUnion (options B) := by
    intro T ht
    have d := right T ht
    by_contra no
    have inc : S ∪ options H T ⊆ H := union_subset sub (filter_subset _ _)
    have dis : Disjoint S (options H T) := by
      apply disjoint_left.mpr
      intro L m r
      exact no (mem_biUnion.mpr ⟨L,m,mem_filter.mpr ⟨ht,(mem_filter.mp r).2.symm⟩⟩)
    have := card_le_card inc
    rw [card_union_of_disjoint dis] at this
    omega
  have all (s : Finset ↥H) : s.card ≤ (s.biUnion G).card := by
    by_cases small : s.card ≤ 2
    · by_cases emp : s.Nonempty
      · obtain ⟨i,m⟩ := emp
        exact (small.trans (left i.val i.property)).trans (card_le_card
          (show options B i.val ⊆ s.biUnion G from fun _ r => mem_biUnion.mpr ⟨i,m,r⟩))
      rw [not_nonempty_iff_eq_empty.mp emp,card_empty]
      exact Nat.zero_le _
    let S := s.map (Function.Embedding.subtype (· ∈ H))
    have sub : S ⊆ H := by
      intro T ht
      obtain ⟨L,_,rfl⟩ := mem_map.mp ht
      exact L.property
    have size : S.card = s.card := card_map _
    have eq : S.biUnion (options B) = s.biUnion G := by ext L; simp [S,G]
    have := card_le_card (large S sub (by omega))
    rw [eq] at this
    have := card_le_card sub
    omega
  obtain ⟨g,inj,hit⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective G).mp all
  let f := fun T => if u : T ∈ H then g ⟨T,u⟩ else ∅
  have ok (T) (m : T ∈ H) : f T ∈ B ∧ Disjoint T (f T) := by
    rw [show f T = g ⟨T,m⟩ from dite_eq_left m]
    exact mem_filter.mp (hit ⟨T,m⟩)
  have fine : Set.InjOn f ↑H := by
    intro X hx Y hy e
    rw [show f X = g ⟨X,hx⟩ from dite_eq_left hx,show f Y = g ⟨Y,hy⟩ from dite_eq_left hy] at e
    exact congrArg Subtype.val (inj e)
  refine ⟨f,?_,fine,fun T m => (ok T m).2⟩
  apply eq_of_subset_of_card_le
  · intro T ht
    obtain ⟨L,m,rfl⟩ := mem_image.mp ht
    exact (ok L m).1
  rw [card_image_of_injOn fine,h,b]

end DoubleStar
end EFL13M33Three.Outside.Regular.Leaf
