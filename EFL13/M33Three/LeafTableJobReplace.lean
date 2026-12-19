module
public import EFL13.M33Three.LeafTableJobRow
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}
namespace Job
variable {n k : ℕ} {S : Scheme n k} {D : Fin n → ℕ} {A : Fin n → Finset C} {E : Fin n → Fin n → Prop}

theorem replaceThree (V X Y : Finset C) (size : V.card = 3) (x : X.card = 1) (y : Y.card = 2)
    (dis : Disjoint V X) :
    ∃ g : C → C, Set.InjOn g ↑V ∧ (∀ i ∈ V, g i ∉ X ∧ g i ∉ Y) ∧
      ∀ i ∈ V, ∀ j ∈ V, i ≠ j → g i ≠ j := by
  let L := V ∩ Y
  let R := (V ∪ Y ∪ X)ᶜ
  have bound : L.card ≤ R.card := by
    have := card_union_le (V ∪ Y) X
    have := card_union_add_card_inter V Y
    unfold R L
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨U,sub,sz⟩ := exists_subset_card_eq bound
  let e := Fintype.equivOfCardEq (show Fintype.card ↥L = Fintype.card ↥U by
    rw [Fintype.card_coe,Fintype.card_coe,sz])
  let g := fun i : C => if u : i ∈ L then (e ⟨i,u⟩).val else i
  have out (i : C) (u : i ∈ L) : g i ∉ V ∪ Y ∪ X := by
    have t := mem_compl.mp (sub (e ⟨i,u⟩).property)
    simpa [g,u] using t
  have diff (i j : C) (m : j ∈ V) (ne : i ≠ j) : g i ≠ j := by
    by_cases h : i ∈ L
    · exact fun eq => out i h (mem_union_left _ (mem_union_left _ (eq.symm ▸ m)))
    simpa [g,h] using ne
  refine ⟨g,?_,?_,fun i _ j m ne => diff i j m ne⟩
  · intro i a j b z
    by_contra ne
    have il : i ∈ L := by
      by_contra h
      exact diff j i a (Ne.symm ne) (by simpa [g,h] using z.symm)
    have jl : j ∈ L := by
      by_contra h
      exact diff i j b ne (by simpa [g,h] using z)
    have eq : (⟨i,il⟩ : ↥L) = ⟨j,jl⟩ :=
      e.injective (Subtype.ext (by simpa [g,il,jl] using z))
    exact ne (congrArg Subtype.val eq)
  intro i m
  by_cases h : i ∈ L
  · exact ⟨fun u => out _ h (mem_union_right _ u),fun u => out _ h (mem_union_left _ (mem_union_right _ u))⟩
  rw [show g i = i from dite_eq_right h]
  exact ⟨disjoint_left.mp dis m,fun inY => h (mem_inter.mpr ⟨m,inY⟩)⟩

end Job
end Table
end EFL13M33Three.Outside.Regular.Leaf
