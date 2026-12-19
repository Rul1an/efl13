module
public import EFL13.M33Three.LeafPentParts
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
namespace Round
variable {a b : P → P} {O : Line} {t i j : ℕ} {u : ℕ → P}

def Loops (O : Line) (a b : P → P) (o k l : ℕ) :=
  Placed O a b o (2*(k+l)) (chain o (k+l)) (loopB o k ++ loopB (o+2*k) l)

theorem joinLoops {S T : Line} {k l : ℕ} (g : Board S a b) (h : Board T a b) (dis : Disjoint S T)
    (first : ∀ o, Placed S a b o (2*k) (chain o k) (loopB o k))
    (second : ∀ o, Placed T a b o (2*l) (chain o l) (loopB o l)) (o : ℕ) :
    Loops (S ∪ T) a b o k l := by
  have j := (first o).join (second (o+2*k)) g h dis
  rw [chainJoin,← Nat.mul_add] at j
  exact j

theorem Board.emptySmall (g : Board O a b) (no : (still O a).card = 0)
    (nb : (still O b).card = 0) (size : O.card < 4) : O = ∅ := by
  by_contra e
  obtain ⟨k,S,t,sub,_,c,_⟩ := g.takeRing no nb (nonempty_iff_ne_empty.mpr e)
  have := card_le_card sub
  omega

theorem Board.rings (g : Board O a b) (no : (still O a).card = 0)
    (nb : (still O b).card = 0) (size : O.card ≤ 10) (o : ℕ) :
    ∃ k l, (k = 0 ∨ 2 ≤ k) ∧ (l = 0 ∨ (2 ≤ k ∧ k ≤ l)) ∧ O.card = 2*(k+l) ∧
      Loops O a b o k l := by
  by_cases z : O = ∅
  · subst O
    exact ⟨0,0,.inl rfl,.inl rfl,rfl,placeZero a b o⟩
  obtain ⟨k,S,p,s,gs,c,first,na,nb'⟩ := g.takeRing no nb (nonempty_iff_ne_empty.mpr z)
  have gl := g.takeAway gs
  have rest := card_sdiff_of_subset s
  have un : S ∪ (O \ S) = O := by
    ext x; simp only [mem_union,mem_sdiff]
    exact ⟨fun h => h.elim (@s x) And.left,fun h => or_iff_not_imp_left.mpr fun n => ⟨h,n⟩⟩
  by_cases y : O \ S = ∅
  · rw [y,union_empty] at un
    subst O
    refine ⟨k,0,.inr p,.inl rfl,c,?_⟩
    unfold Loops
    rw [show loopB (o+2*k) 0 = [] by rfl,List.append_nil]
    exact first o
  obtain ⟨l,T,q,j,gt,d,second,ua,ub⟩ := gl.takeRing na nb' (nonempty_iff_ne_empty.mpr y)
  have left := card_sdiff_of_subset j
  have small := (gl.takeAway gt).emptySmall ua ub (by omega)
  have eq : T = O \ S := Subset.antisymm j (sdiff_eq_empty_iff_subset.mp small)
  subst T
  have dis : Disjoint S (O \ S) := disjoint_left.mpr fun _ m n => (mem_sdiff.mp n).2 m
  rcases le_total k l with le|le
  · have h := joinLoops gs gt dis first second o
    rw [un] at h
    exact ⟨k,l,.inr p,.inr ⟨p,le⟩,by omega,h⟩
  have h := joinLoops gt gs dis.symm second first o
  rw [union_comm,un] at h
  exact ⟨l,k,.inr q,.inr ⟨q,le⟩,by omega,h⟩

end Round
end Pent
end EFL13M33Three.Outside.Regular.Leaf
