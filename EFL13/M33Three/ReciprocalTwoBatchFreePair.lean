module
public import EFL13.M33Three.FiveExtend13
public import EFL13.LLBasic
@[expose] public section

namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion EFLFan Finset

theorem freePair {Q : Family} (space : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (x : Fin 13) (dx : degree Q x = 3) (reg : ∀ z, z ≠ x → degree Q z = 4) :
    3 ≤ (atPt (pairs Q) x).card ∧
    ∃ (y : Fin 13) (X Y : Line), {x,y} ∈ pairs Q ∧ X ∈ tri Q ∧ Y ∈ tri Q ∧
      x ∈ X ∧ y ∈ Y ∧ Disjoint X Y := by
  have pos : 0 < degree Q x := by omega
  obtain ⟨X,hX⟩ := card_pos.mp (show 0 < (atPt (tri Q) x).card from pos)
  obtain ⟨xt,xX⟩ := mem_filter.mp hX
  have xin : x ∈ support Q x := mem_biUnion.mpr ⟨X,hX,xX⟩
  let D := (support Q x)ᶜ
  have size : D.card = 6 := by
    unfold D
    rw [card_compl,Fintype.card_fin,support_size space.linear x pos,dx]
  have ne (y) (hy : y ∈ D) : y ≠ x := fun e => (mem_compl.mp hy) (e.symm ▸ xin)
  have pair (y) (hy : y ∈ D) : ({x,y} : Line) ∈ pairs Q := by
    refine mem_filter.mpr ⟨(forced_pair space.linear space.complete (ne y hy).symm).mpr ?_,
      card_pair (ne y hy).symm⟩
    rintro ⟨T,ht,xT,yT,ge⟩
    exact (mem_compl.mp hy) (mem_biUnion.mpr ⟨T,mem_filter.mpr
      ⟨mem_filter.mpr ⟨ht,le_antisymm (cap _ ht) ge⟩,xT⟩,yT⟩)
  constructor
  · have lower : D.card ≤ (atPt (pairs Q) x).card := by
      apply card_le_card_of_injOn (fun y => ({x,y} : Line))
      · intro y hy
        exact mem_filter.mpr ⟨pair y hy,by simp⟩
      intro y hy z _ e
      change ({x,y} : Line) = {x,z} at e
      have m : y ∈ ({x,z} : Line) := by rw [← e]; simp
      exact mem_singleton.mp ((mem_insert.mp m).resolve_left (ne y hy))
    omega
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < D.card by omega)
  have yX : y ∉ X := fun m => (mem_compl.mp hy) (mem_biUnion.mpr ⟨X,hX,m⟩)
  have away : ∃ Y ∈ atPt (tri Q) y, Disjoint X Y := by
    by_contra! h
    have le : (atPt (tri Q) y).card ≤ X.card := by
      apply LL.countVia _ _ (fun Y p => p ∈ Y)
      · intro Y hY
        exact not_disjoint_iff.mp (h Y hY)
      intro U hU V hV p hp pu pv
      obtain ⟨ut,yu⟩ := mem_filter.mp hU
      obtain ⟨vt,yv⟩ := mem_filter.mp hV
      exact space.eq (mem_filter.mp ut).1 (mem_filter.mp vt).1
        (show y ≠ p from fun e => yX (e.symm ▸ hp)) yu pu yv pv
    change degree Q y ≤ X.card at le
    rw [reg y (ne y hy),(mem_filter.mp xt).2] at le
    omega
  obtain ⟨Y,hY,dis⟩ := away
  exact ⟨y,X,Y,pair y hy,xt,(mem_filter.mp hY).1,xX,(mem_filter.mp hY).2,dis⟩

end EFL13M33Three.Outside.Regular
