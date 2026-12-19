module
public import EFL13.M33Three.ReciprocalSeparate
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset Outside
open QuadNine (net Row Works Shade)
set_option maxHeartbeats 4800000
variable {Q A B C P : Family} {T : Line} {a b c : Fin 13}

/-- If seven colours occur, the two absent colours form one class. -/
def colourClass (g : Line → Shade) (B C : Family) (L : Line) : Option Shade :=
  if ((B ∪ C).image g).card = 7 ∧ g L ∉ (B ∪ C).image g then none else some (g L)

theorem sevenSeparate (g : Line → Shade) (used : ((B ∪ C).image g).card ≤ 7)
    {L M : Line} (l : L ∈ A) (m : M ∈ A)
    (diff : colourClass g B C L ≠ colourClass g B C M) : Separates g A B C := by
  have ne : g L ≠ g M := fun e => diff (by simp only [colourClass,e])
  by_cases lo : ((B ∪ C).image g).card ≤ 6
  · exact sixSeparate g lo ⟨L,l,M,m,ne⟩
  let S := (B ∪ C).image g
  have sz : S.card = 7 := by unfold S; omega
  have seen : g L ∈ S ∨ g M ∈ S := by
    by_contra! h
    apply diff
    unfold colourClass
    rw [ite_eq_left ⟨sz,h.1⟩,ite_eq_left ⟨sz,h.2⟩]
  have small : (insert (g L) (insert (g M) S)).card ≤ 8 := by
    rcases seen with u|u
    · rw [insert_eq_of_mem (mem_insert_of_mem u)]
      exact (card_insert_le _ _).trans (by omega)
    rw [insert_eq_of_mem u]
    exact (card_insert_le _ _).trans (by omega)
  obtain ⟨u,h⟩ : ∃ u : Shade, u ∉ insert (g L) (insert (g M) S) := by
    by_contra! h
    have le := card_le_card (show univ ⊆ insert (g L) (insert (g M) S) from fun u _ => h u)
    simp [QuadNine.Shade] at le
    omega
  simp only [mem_insert,not_or] at h
  exact ⟨L,l,M,m,ne,u,h.2.2,Ne.symm h.1,Ne.symm h.2.1⟩

def goodWords (Y : Line) (D B C : Family) (g : Line → Shade) : Prop :=
  Works Y D g ∧ Rain60 g B ∧ Rain60 g C ∧ ((B ∪ C).image g).card ≤ 7

noncomputable def commonClass (P B C : Family) (W : Finset (Line → Shade)) (L : Line) : Family := by
  classical
  exact P.filter (fun M => ∀ g ∈ W, colourClass g B C L = colourClass g B C M)

theorem fourDistinct (sub : A ⊆ P) (sz : 4 ≤ A.card)
    (W : Finset (Line → Shade)) (lim : ∀ L ∈ P, (commonClass P B C W L).card ≤ 3) :
    ∃ L ∈ A, ∃ M ∈ A, ∃ g ∈ W, colourClass g B C L ≠ colourClass g B C M := by
  classical
  obtain ⟨L,l⟩ := card_pos.mp (show 0 < A.card by omega)
  refine ⟨L,l,?_⟩
  by_contra! h
  have incl : A ⊆ commonClass P B C W L := by
    intro M m
    exact mem_filter.mpr ⟨sub m,h M m⟩
  have := (card_le_card incl).trans (lim _ (sub l))
  omega

theorem refinementSolve (q : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (h : Centre60 Q T a b c) (da : 5 ≤ degree Q a) (dc : 4 ≤ degree Q c)
    (sub : row60 Q T a ⊆ P) (W : Finset (Line → Shade))
    (ok : ∀ g ∈ W, goodWords Tᶜ (away Q T) (row60 Q T b) (row60 Q T c) g)
    (lim : ∀ L ∈ P, (commonClass P (row60 Q T b) (row60 Q T c) W L).card ≤ 3) :
    Colorable Q := by
  have cnt := (rowLaw60 q h.mem (show a ∈ T by simp [h.shape])).2
  obtain ⟨_,l,_,m,g,u,ne⟩ := fourDistinct sub (by omega) W lim
  obtain ⟨w,rb,rc,bound⟩ := ok g u
  exact separateSolve q cap h da dc g w rb rc (sevenSeparate g bound l m ne)

end EFL13M33Three.NineSplit
