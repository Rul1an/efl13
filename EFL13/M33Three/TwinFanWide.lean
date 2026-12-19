module
public import EFL13.M33Three.TwinFanTransport
@[expose] public section
namespace EFL13M33Three.Outside.Regular.TwinFan
open EFL13Geometry EFL13Completion Finset EFLMask
variable {F L M A B G T : Line} {Q : Family}

def mixed (Q : Family) (F : Line) := (tri Q).filter fun T => (F ∩ T).card = 1

def Clean (Q : Family) (F : Line) :=
  ∀ T ∈ Q, (F ∩ T).card ≤ 1 ∨ (F ∩ T).card = 3

theorem form (lin : Linear Q) (sizes : ∀ T ∈ Q, T.card = 2 ∨ T.card = 3)
    (clean : Clean Q F) (l : L ∈ mixed Q F ∨ L = ∅) (m : M ∈ mixed Q F ∨ M = ∅)
    (inc : ∀ T ∈ mixed Q F, T = L ∨ T = M) : Shape Q F L M := by
  intro T ht
  have bound (X : Line) (hx : X ∈ mixed Q F ∨ X = ∅) (ne : T ≠ X) :
      (X ∩ T).card ≤ 1 := by
    rcases hx with a|rfl
    · exact lin X (mem_filter.mp (mem_filter.mp a).1).1 T ht ne.symm
    simp
  by_cases tl : T = L
  · subst T
    rcases l with a|rfl
    · have h := (mem_filter.mp (mem_filter.mp a).1).2
      simp [allow,h]
    have := sizes ∅ ht
    simp at this
  by_cases tm : T = M
  · subst T
    rcases m with a|rfl
    · have h := (mem_filter.mp (mem_filter.mp a).1).2
      simp [allow,h]
    have := sizes ∅ ht
    simp at this
  have a := bound L l tl
  have b := bound M m tm
  have d := clean T ht
  rcases sizes T ht with two|three
  · have := card_le_card (show F ∩ T ⊆ T from inter_subset_right)
    have lim : (F ∩ T).card ≤ 1 := by omega
    simp [allow,two,lim,a,b]
  have no : (F ∩ T).card ≠ 1 := by
    intro h
    exact (inc T (mem_filter.mpr ⟨mem_filter.mpr ⟨ht,three⟩,h⟩)).elim tl tm
  rcases (by omega : (F ∩ T).card = 0 ∨ (F ∩ T).card = 3) with e|e <;> simp [allow,three,e,a,b]

theorem wide (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (seven : F.card = 7) (clean : Clean Q F) (few : (mixed Q F).card ≤ 2) : Colorable Q := by
  have sizes (T) (h : T ∈ Q) : T.card = 2 ∨ T.card = 3 := by
    have := sz T h
    have := cap T h
    omega
  by_cases n : (mixed Q F).card = 2
  · obtain ⟨L,M,ne,e⟩ := card_eq_two.mp n
    have l : L ∈ mixed Q F := by simp [e]
    have m : M ∈ mixed Q F := by simp [e]
    obtain ⟨lt1,a⟩ := mem_filter.mp l
    obtain ⟨mt1,b⟩ := mem_filter.mp m
    obtain ⟨ql,tl⟩ := mem_filter.mp lt1
    obtain ⟨qm,tm⟩ := mem_filter.mp mt1
    exact two lin sizes (form lin sizes clean (.inl l) (.inl m) (by simp [e])) seven
      tl tm a b (lin L ql M qm ne)
  by_cases j : (mixed Q F).card = 1
  · obtain ⟨L,e⟩ := card_eq_one.mp j
    have l : L ∈ mixed Q F := by simp [e]
    obtain ⟨lt1,a⟩ := mem_filter.mp l
    exact one lin sizes (form lin sizes clean (.inl l) (.inr rfl) (by simp [e])) seven
      (mem_filter.mp lt1).2 a
  have emp := card_eq_zero.mp (show (mixed Q F).card = 0 by omega)
  exact none lin sizes (form lin sizes clean (.inr rfl) (.inr rfl) (by simp [emp])) seven

end EFL13M33Three.Outside.Regular.TwinFan
