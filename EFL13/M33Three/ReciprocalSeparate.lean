module
public import EFL13.M33Three.ReciprocalReserveFree
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset Outside
open QuadNine (net Row Works Shade)
set_option maxHeartbeats 4800000
variable {Q A B C : Family} {T : Line} {a b c : Fin 13}

def Separates (g : Line → Shade) (A B C : Family) :=
  ∃ L ∈ A, ∃ M ∈ A, g L ≠ g M ∧ ∃ u : Shade, u ∉ (B ∪ C).image g ∧ g L ≠ u ∧ g M ≠ u

theorem separateSolve (q : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (h : Centre60 Q T a b c)
    (da : 5 ≤ degree Q a) (dc : 4 ≤ degree Q c)
    (g : Line → Shade) (good : Works Tᶜ (away Q T) g)
    (rb : Rain60 g (row60 Q T b)) (rc : Rain60 g (row60 Q T c))
    (ok : Separates g (row60 Q T a) (row60 Q T b) (row60 Q T c)) : Colorable Q := by
  obtain ⟨L,l,M,m,d,u,un,ul,um⟩ := ok
  obtain ⟨X,x,rfl⟩ := mem_image.mp l
  obtain ⟨Y,y,rfl⟩ := mem_image.mp m
  have ne : X ≠ Y := fun e => d (by rw [e])
  have sub : ({X,Y} : Family) ⊆ fan60 Q T a := by
    intro N n
    simp only [mem_insert,mem_singleton] at n
    rcases n with rfl|rfl
    · exact x
    exact y
  have two : ({X,Y} : Family).card = 2 := by simp [ne]
  apply reserveFree q h.mem h.shape h.ab h.ac h.bc cap sub
    (by omega) (dc.trans h.sorted.1) dc g good _ _ rb rc
  · refine ⟨⟨u.val,by have := u.isLt; omega⟩,u.isLt,?_⟩
    intro N n eq
    have e : g (N \ T) = u := Fin.ext eq
    rcases mem_union.mp n with l|l
    · rcases mem_union.mp l with z|z
      · simp only [mem_insert,mem_singleton] at z
        rcases z with rfl|rfl
        · exact ul e
        exact um e
      exact un (mem_image.mpr ⟨N \ T,mem_union_left _ (mem_image_of_mem _ z),e⟩)
    exact un (mem_image.mpr ⟨N \ T,mem_union_right _ (mem_image_of_mem _ l),e⟩)
  intro U r V s eq
  change U ∈ ({X,Y} : Family) at r
  change V ∈ ({X,Y} : Family) at s
  simp only [mem_insert,mem_singleton] at r s
  rcases r with rfl|rfl <;> rcases s with rfl|rfl <;> first | rfl | exact (d eq).elim | exact (d eq.symm).elim

theorem sixSeparate (g : Line → Shade) (used : ((B ∪ C).image g).card ≤ 6)
    (pair : ∃ L ∈ A, ∃ M ∈ A, g L ≠ g M) : Separates g A B C := by
  obtain ⟨L,l,M,m,d⟩ := pair
  let usedAll := insert (g L) (insert (g M) ((B ∪ C).image g))
  have small : usedAll.card ≤ 8 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
      (Nat.add_le_add_right used 1)) 1)
  have miss : ∃ u : Shade, u ∉ usedAll := by
    by_contra! h
    have le := card_le_card (show univ ⊆ usedAll from fun u _ => h u)
    simp [QuadNine.Shade] at le
    omega
  obtain ⟨u,h⟩ := miss
  simp only [usedAll,mem_insert,not_or] at h
  exact ⟨L,l,M,m,d,u,h.2.2,Ne.symm h.1,Ne.symm h.2.1⟩

end EFL13M33Three.NineSplit
