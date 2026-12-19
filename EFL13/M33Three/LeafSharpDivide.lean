module
public import EFL13.M33Three.LeafSharpExterior
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}
variable {F : Line} {z : P}

theorem splitLines (lin : Linear Q) (pl : Plane Q F) (sz : ∀ T ∈ Q, 2 ≤ T.card)
    (cap : ∀ T ∈ Q, T.card ≤ 3) (all : ∀ T ∈ tri Q \ frame Q F, T ⊆ insert p Fᶜ)
    (T) (h : T ∈ Q) :
    T ∈ frame Q F ∪ side Q Fᶜ p z ∨ T = {p,z} ∨ ∃ u ∈ F.erase p, ∃ v ∈ Fᶜ, T = {u,v} := by
  by_cases insideT : T ∈ frame Q F
  · exact .inl (mem_union_left _ insideT)
  by_cases sameT : T = {p,z}
  · exact .inr (.inl sameT)
  by_cases sub : T ⊆ insert p Fᶜ
  · exact .inl (mem_union_right _ (mem_erase.mpr ⟨sameT,mem_filter.mpr ⟨h,sub⟩⟩))
  have k : T.card = 2 := by
    have := cap T h
    have := sz T h
    by_contra n
    exact sub (all T (mem_sdiff.mpr ⟨mem_filter.mpr ⟨h,by omega⟩,insideT⟩))
  obtain ⟨x,hx,n⟩ := not_subset.mp sub
  simp only [mem_insert,mem_compl,not_or,not_not] at n
  obtain ⟨y,e⟩ := card_eq_one.mp
    (show (T.erase x).card = 1 by rw [card_erase_of_mem hx,k])
  have eq : T = {x,y} := by rw [← e,insert_erase hx]
  have hy : y ∈ T := by rw [eq]; simp
  have ne : x ≠ y := by rintro rfl; simp [eq] at k
  refine .inr (.inr ⟨x,mem_erase.mpr n,y,mem_compl.mpr ?_,eq⟩)
  intro yf
  obtain ⟨U,u,_,a,b⟩ := pl.2 x n.2 y yf ne
  obtain ⟨j,l⟩ := mem_filter.mp u
  have := Five.same lin h j ne hx hy a b
  subst U
  omega

theorem sideTop (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card)
    (cap : ∀ T ∈ Q, T.card ≤ 3) (n : F.card = 7) (pf : p ∈ F) (x : P) :
    degree (side Q Fᶜ p z) x ≤ 3 := by
  let A := side Q Fᶜ p z
  have sub : A ⊆ Q := fun _ h => (sideIn h).1
  have le : degree A x ≤ d A x := card_le_card (filter_subset_filter _ (filter_subset _ _))
  change degree A x ≤ 3
  by_cases pos : 0 < d A x
  · obtain ⟨U,u⟩ := card_pos.mp pos
    obtain ⟨m,t⟩ := mem_filter.mp u
    have member := (sideIn m).2 t
    have len : (insert p Fᶜ).card = 7 := by
      rw [card_insert_of_notMem (by simpa using pf : p ∉ Fᶜ),card_compl,Fintype.card_fin,n]
    have room := capacity lin sz cap A sub x (fun T h _ => (sideIn h).2) member
    rw [len] at room
    omega
  omega
end Sharp
end EFL13M33Three.Outside.Regular.Leaf
