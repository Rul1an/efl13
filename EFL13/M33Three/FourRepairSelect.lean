module
public import EFL13.M33Three.NineFrame
@[expose] public section
namespace EFL13M33Three.FourRepair
open EFL13Geometry EFL13Completion Finset BKW NineSplit

def Separate (U V W : Line) :=
  ∃ x ∈ U, ∃ y ∈ V, ∃ z ∈ W, x ≠ y ∧ x ≠ z ∧ y ≠ z

private theorem two (V : Line) (v : 2 ≤ V.card) (x : Fin 13) :
    ∃ y ∈ V, x ≠ y := by
  obtain ⟨y,h⟩ := sdiff_nonempty_of_card_lt_card
    (show ({x} : Line).card < V.card by rw [card_singleton]; omega)
  exact ⟨y,(mem_sdiff.mp h).1,fun e => (mem_sdiff.mp h).2 (by simp [e])⟩

theorem separate (U V W : Line) (u : 1 ≤ U.card) (v : 2 ≤ V.card) (w : 2 ≤ W.card)
    (all : 3 ≤ (U ∪ V ∪ W).card) : Separate U V W := by
  by_contra no
  have blocked (x) (hx : x ∈ U) (y) (hy : y ∈ V) (ne : x ≠ y) : W = {x,y} := by
    have sub : W ⊆ ({x,y} : Line) := by
      intro z hz
      by_contra h
      simp only [mem_insert,mem_singleton,not_or] at h
      exact no ⟨x,hx,y,hy,z,hz,ne,Ne.symm h.1,Ne.symm h.2⟩
    exact eq_of_subset_of_card_le sub (by rw [card_pair ne];exact w)
  have incl : U ⊆ W := by
    intro x hx
    obtain ⟨y,hy,ne⟩ := two V v x
    rw [blocked x hx y hy ne]
    simp
  obtain ⟨x,hx⟩ := card_pos.mp u
  have other : V ⊆ W := by
    intro y hy
    by_cases ne : x = y
    · exact ne ▸ incl hx
    rw [blocked x hx y hy ne]
    simp
  obtain ⟨y,hy,ne⟩ := two V v x
  have bound := card_le_card (union_subset (union_subset incl other) (Subset.refl W))
  have small : W.card = 2 := by rw [blocked x hx y hy ne,card_pair ne]
  omega

def Select (F : Family) (U V W : Line) :=
  ∃ e ∈ F, Separate (U \ e) (V \ e) (W \ e)

theorem sorted_select {F : Family} (size : F.card = 3)
    (pair : ∀ e ∈ F, e.card = 2)
    (apart : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → Disjoint e f)
    (U V W : Line) (u : 2 ≤ U.card) (v : 3 ≤ V.card) (w : 4 ≤ W.card)
    (uv : 6 ≤ U.card + V.card) : Select F U V W := by
  let D := U ∪ V ∪ W
  let P := if D.card ≤ 4 then D else if U.card = 2 then U else if V.card = 3 then V else ∅
  have sm : P.card ≤ 4 := by unfold P; split_ifs <;> simp_all only [card_empty] <;> omega
  have escape : ∃ e ∈ F, ¬ e ⊆ P := by
    by_contra! h
    have sub : F.biUnion id ⊆ P := by
      intro x hx
      obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
      exact h e he xe
    have count := card_le_card sub
    rw [card_biUnion (show (↑F : Set Line).PairwiseDisjoint id from
      fun e he f hf ne => apart e he f hf ne)] at count
    simp only [id_eq] at count
    have total : (∑ e ∈ F, e.card) = 6 := by
      rw [sum_congr rfl (g := fun _ => 2) (fun e he => pair e he),sum_const,size]
      decide
    omega
  obtain ⟨e,he,out⟩ := escape
  have twoE := pair e he
  have lose (A : Line) : A.card ≤ (A \ e).card + 2 := by
    rw [← twoE];exact card_le_card_sdiff_add_card
  have less (A : Line) (sub : A ⊆ P) : A.card ≤ (A \ e).card + 1 := by
    have lt : (e ∩ A).card < e.card := card_lt_card
      ⟨inter_subset_left,fun h => out (Subset.trans (Subset.trans h inter_subset_right) sub)⟩
    rw [card_sdiff]
    omega
  have uw := lose U
  have vw := lose V
  have ww := lose W
  have dw := lose D
  have large : 4 ≤ D.card := w.trans (card_le_card subset_union_right)
  have ub : U ⊆ D := Subset.trans subset_union_left subset_union_left
  have vb : V ⊆ D := Subset.trans subset_union_right subset_union_left
  refine ⟨e,he,separate _ _ _ ?_ ?_ (by omega) ?_⟩
  · by_cases s : U.card = 2
    · have h := less U (by unfold P; split_ifs <;> first | exact ub | exact Subset.refl _)
      omega
    omega
  · by_cases s : V.card = 3
    · have h := less V (by unfold P; split_ifs <;> first | exact vb | exact Subset.refl _ | omega)
      omega
    omega
  · have eq : (U \ e) ∪ (V \ e) ∪ (W \ e) = D \ e := by
      ext x
      simp only [D,mem_sdiff,mem_union]
      tauto
    rw [eq]
    by_cases s : D.card ≤ 4
    · have h := less D (by simp [P,s])
      omega
    omega
end EFL13M33Three.FourRepair
