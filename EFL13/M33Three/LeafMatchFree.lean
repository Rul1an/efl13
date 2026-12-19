module
public import EFL13.M33Three.LeafMatchMark
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace DoubleStar
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {x y z p : P} {U V W T D : Line} {B S : Family} {f : Line → Line}

theorem freePair (lin : Linear Q) (h : H.card = 4) (r : R.card = 3)
    (m : Partners H B f) (dis : Disjoint H B) (side : Disjoint (H ∪ B) R)
    (sub : H ∪ B ∪ R ⊆ tri Q)
    (bad : ∀ T ∈ H ∪ B, (∀ V ∈ R, ¬ Disjoint T V) → ∃ I ∈ R.powersetCard 2, Mark Q T I) :
    ∃ U ∈ H, ∃ D ∈ R, ∃ T ∈ R, Disjoint U D ∧ Disjoint (f U) T := by
  by_contra no
  have b (U) (u : U ∈ H) : f U ∈ B := m.range ▸ mem_image_of_mem f u
  have pick (U) (u : U ∈ H) :
      ∃ I ∈ R.powersetCard 2, ∃ T, (T = U ∨ T = f U) ∧ Mark Q T I := by
    by_cases ok : ∃ D ∈ R, Disjoint U D
    · obtain ⟨D,i,d⟩ := ok
      obtain ⟨I,v,g⟩ := bad (f U) (mem_union_right _ (b U u))
        (fun T j t => no ⟨U,u,D,i,T,j,d,t⟩)
      exact ⟨I,v,_,Or.inr rfl,g⟩
    obtain ⟨I,v,g⟩ := bad U (mem_union_left _ u) (fun T j t => ok ⟨T,j,t⟩)
    exact ⟨I,v,_,Or.inl rfl,g⟩
  choose! g hit T arm a using pick
  have good (U) (u : U ∈ H) : T U ∈ H ∪ B := by
    rcases arm U u with e|e
    · rw [e]; exact mem_union_left _ u
    rw [e]; exact mem_union_right _ (b U u)
  have inj : Set.InjOn g ↑H := by
    intro U u V v e
    obtain ⟨small,size⟩ := mem_powersetCard.mp (hit U u)
    have mk := a V v
    rw [← e] at mk
    have eq := only lin (small.trans (subset_union_right.trans sub)) size
      (sub (mem_union_left _ (good U u))) (sub (mem_union_left _ (good V v)))
      (fun z => disjoint_left.mp side (good U u) (small z))
      (fun z => disjoint_left.mp side (good V v) (small z)) (a U u) mk
    rcases arm U u with i|i <;> rcases arm V v with j|j <;> rw [i,j] at eq
    · exact eq
    · exact (disjoint_left.mp dis u (eq.symm ▸ b V v)).elim
    · exact (disjoint_left.mp dis v (eq ▸ b U u)).elim
    exact m.inj u v eq
  have le := card_le_card_of_injOn g hit inj
  rw [h,card_powersetCard,r] at le
  exact (by decide : ¬ 4 ≤ Nat.choose 3 2) le

end DoubleStar
end EFL13M33Three.Outside.Regular.Leaf
