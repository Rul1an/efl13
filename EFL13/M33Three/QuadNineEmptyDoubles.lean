module
public import EFL13.M33Three.QuadNineCrossEnd
@[expose] public section

namespace EFL13M33Three.QuadNine
open Finset

-- Reserve the diagonal colour of z whenever the row contains that cell.
private theorem doublePriority (X : Board) (I : Finset Shade) (z : Point) (p : Lab)
    (fx : ∀ w ∈ X, w.2 = p w.1) (ni : 2 ≤ I.card)
    (zx : ∀ w ∈ X, w.1 = z → w.2 ∈ I) :
    ∃ i ∈ I, ∀ w ∈ X, w.1 = z → w.2 = i := by
  by_cases h : p z ∈ I
  · exact ⟨p z,h,fun w m e => (fx w m).trans (congrArg p e)⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < I.card by omega)
  refine ⟨i,hi,?_⟩
  intro w m e
  have t := zx w m e
  rw [fx w m,e] at t
  exact (h t).elim

private theorem doubleAvoid (X : Board) (a b : Shade)
    (ix : Set.InjOn Prod.snd (↑X : Set Cell)) (nx : 3 ≤ X.card) :
    ∃ x ∈ X, x.2 ≠ a ∧ x.2 ≠ b := by
  have size := card_image_of_injOn ix
  have first := pred_card_le_card_erase (s := X.image Prod.snd) (a := a)
  have second := pred_card_le_card_erase (s := (X.image Prod.snd).erase a) (a := b)
  obtain ⟨c,hc⟩ := card_pos.mp
    (show 0 < (((X.image Prod.snd).erase a).erase b).card by omega)
  obtain ⟨cb,hc⟩ := mem_erase.mp hc
  obtain ⟨ca,hc⟩ := mem_erase.mp hc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  exact ⟨x,hx,ca,cb⟩

theorem doubleChoice (X Y : Board) (I J : Finset Shade) (z : Point) (p : Lab)
    (fx : ∀ w ∈ X, w.2 = p w.1) (fy : ∀ w ∈ Y, w.2 = p w.1)
    (ix : Set.InjOn Prod.snd (↑X : Set Cell)) (iy : Set.InjOn Prod.snd (↑Y : Set Cell))
    (nx : 3 ≤ X.card) (ny : 3 ≤ Y.card) (ni : 2 ≤ I.card) (nj : 2 ≤ J.card)
    (zx : ∀ w ∈ X, w.1 = z → w.2 ∈ I) (zy : ∀ w ∈ Y, w.1 = z → w.2 ∈ J) :
    ∃ i ∈ I, ∃ j ∈ J, i ≠ j ∧ ∃ x ∈ X, ∃ y ∈ Y,
      x ≠ y ∧ x.1 ≠ z ∧ x.2 ≠ i ∧ y.1 ≠ z ∧ y.2 ≠ j := by
  obtain ⟨i,hi,zi⟩ := doublePriority X I z p fx ni zx
  obtain ⟨k,_,zk⟩ := doublePriority Y J z p fy nj zy
  have rest := pred_card_le_card_erase (s := J) (a := i)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (J.erase i).card by omega)
  obtain ⟨ji,hj⟩ := mem_erase.mp hj
  obtain ⟨y,hy,yj,yk⟩ := doubleAvoid Y j k iy ny
  obtain ⟨x,hx,xi,xy⟩ := doubleAvoid X i y.2 ix nx
  exact ⟨i,hi,j,hj,ji.symm,x,hx,y,hy,fun e => xy (congrArg Prod.snd e),
    fun e => xi (zi x hx e),xi,fun e => yk (zk y hy e),yj⟩

end EFL13M33Three.QuadNine
