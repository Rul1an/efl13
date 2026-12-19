module
public import EFL13.M33Three.LeafPadCritical
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Duo
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {x y z a b e p : P} {J U V : Line}

/-- The extra pair za is followed by xa, ya, then the square xb, xe, ye, yb. -/
theorem palette (X Y Z A B E : Finset C)
    (dx : X.card ≤ 1) (dy : Y.card ≤ 1) (dz : Z.card ≤ 2)
    (da : A.card ≤ 2) (db : B.card ≤ 2) (de : E.card ≤ 2) :
    ∃ r s t u v w k : C,
      r ∉ Z ∪ A ∧ s ∉ X ∪ A ∧ t ∉ Y ∪ A ∧
      u ∉ X ∪ B ∧ v ∉ X ∪ E ∧ w ∉ Y ∪ E ∧ k ∉ Y ∪ B ∧
      s ≠ r ∧ t ≠ r ∧ t ≠ s ∧ u ≠ s ∧ v ≠ s ∧ w ≠ t ∧ k ≠ t ∧
      u ≠ v ∧ v ≠ w ∧ w ≠ k ∧ u ≠ k := by
  have pick (F : Finset C) (h : F.card ≤ 5) : ∃ i : C, i ∉ F := by
    obtain ⟨i,m⟩ := card_pos.mp (show 0 < Fᶜ.card by rw [card_compl,Fintype.card_fin]; omega)
    exact ⟨i,mem_compl.mp m⟩
  obtain ⟨r,hr⟩ := pick (Z ∪ A) (by have := card_union_le Z A; omega)
  obtain ⟨s,hs⟩ := pick (insert r (X ∪ A))
    (by have := card_union_le X A; have := card_insert_le r (X ∪ A); omega)
  obtain ⟨t,ht⟩ := pick (insert r (insert s (Y ∪ A))) (by
    have := card_union_le Y A
    have := card_insert_le s (Y ∪ A)
    have := card_insert_le r (insert s (Y ∪ A))
    omega)
  have size (U V : Finset C) (i : C) (h : U.card ≤ 1) (j : V.card ≤ 2) :
      2 ≤ (insert i (U ∪ V))ᶜ.card := by
    rw [card_compl,Fintype.card_fin]
    have := card_union_le U V
    have := card_insert_le i (U ∪ V)
    omega
  obtain ⟨u,hu,v,hv,w,hw,k,hk,ok⟩ := square _ _ _ _
    (size X B s dx db) (size X E s dx de) (size Y E t dy de) (size Y B t dy db)
  simp only [mem_compl,mem_insert,not_or] at hs ht hu hv hw hk
  exact ⟨r,s,t,u,v,w,k,hr,hs.2,ht.2.2,hu.2,hv.2,hw.2,hk.2,hs.1,ht.1,ht.2.1,
    hu.1,hv.1,hw.1,hk.1,ok⟩

end Duo
end EFL13M33Three.Outside.Regular.Leaf
