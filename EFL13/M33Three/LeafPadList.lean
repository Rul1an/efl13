module
public import EFL13.M33Three.LeafPadCount
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pad
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {p q : P} {D : Finset C} {J : Finset (C ⊕ C)}

def slot (Q : Family) (p : P) (c : Line → C) (D : Finset C) : C ⊕ C → Line
  | .inl i => (univ.erase p).filter (fun x => i ∉ used (tri Q) c x)
  | .inr j => if j ∈ D then weak Q else high Q

theorem reach (hi : ∀ i, (zoneOf Q c i).card ≤ 9)
    (few : (busy Q c).card ≤ 2) (p : P) (D : Finset C) (J : Finset (C ⊕ C)) :
    (1 ≤ J.toLeft.card → 3 ≤ (J.biUnion (slot Q p c D)).card) ∧
    (3 ≤ J.toLeft.card → 6 ≤ (J.biUnion (slot Q p c D)).card) := by
  have bound (i) (m : i ∈ J.toLeft) :
      12 - (zoneOf Q c i).card ≤ (J.biUnion (slot Q p c D)).card := by
    have sub : (univ.erase p) \ zoneOf Q c i ⊆ J.biUnion (slot Q p c D) := by
      intro x hx
      obtain ⟨h,n⟩ := mem_sdiff.mp hx
      refine mem_biUnion.mpr ⟨.inl i,mem_toLeft.mp m,?_⟩
      simp only [slot,mem_filter]
      refine ⟨h,?_⟩
      intro hit
      obtain ⟨T,ht,t⟩ := mem_image.mp hit
      obtain ⟨u,v⟩ := mem_filter.mp ht
      exact n (mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨u,t⟩,v⟩)
    have h := le_trans (le_card_sdiff _ _) (card_le_card sub)
    rw [card_erase_of_mem (mem_univ p),card_univ,Fintype.card_fin] at h
    exact h
  constructor
  · intro non
    obtain ⟨i,m⟩ := card_pos.mp non
    have := bound i m
    have := hi i
    omega
  intro three
  obtain ⟨i,m,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (busy Q c).card < J.toLeft.card by omega)
  have small : (groupOf Q c i).card ≤ 2 := by
    by_contra! h
    exact out (mem_filter.mpr ⟨mem_univ _,h⟩)
  have le : (zoneOf Q c i).card ≤ 6 := by
    unfold zoneOf
    apply le_trans card_biUnion_le
    have n (T) (ht : T ∈ groupOf Q c i) : (id T).card = 3 :=
      (mem_filter.mp (mem_filter.mp ht).1).2
    rw [sum_congr rfl n,sum_const,smul_eq_mul]
    omega
  have := bound i m
  omega

theorem demand (x : P) (ne : x ≠ p) (h : degree Q x < J.toLeft.card) :
    x ∈ J.biUnion (slot Q p c D) := by
  have b : (used (tri Q) c x).card ≤ degree Q x := card_image_le
  obtain ⟨i,m,n⟩ := exists_mem_notMem_of_card_lt_card (b.trans_lt h)
  exact mem_biUnion.mpr ⟨.inl i,mem_toLeft.mp m,
    mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mem_univ _⟩,n⟩⟩

end Pad
end EFL13M33Three.Outside.Regular.Leaf
