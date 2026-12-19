module
public import EFL13.M33Three.LeafPentRuns
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
namespace Round
variable {a b : P → P} {O : Line} {t i j : ℕ} {u : ℕ → P}

def evenA (r : ℕ) : Edges := (2*r,2*r) :: chain 0 r
def evenB (r : ℕ) : Edges := (0,0) :: chain 1 r
def oddB (o s : ℕ) : Edges :=
  if s = 0 then [] else (o,o) :: (o+2*s-1,o+2*s-1) :: chain (o+1) (s-1)

theorem Board.takeEven (g : Board O a b) (one : (still O a).card = 1) :
    ∃ r S, S ⊆ O ∧ Board S a b ∧ S.card = 2*r+1 ∧ Placed S a b 0 (2*r+1) (evenA r) (evenB r) ∧
      (still (O \ S) a).card = 0 ∧ (still (O \ S) b).card = (still O b).card-1 := by
  obtain ⟨r,v,h,e,f,sa,sb⟩ := g.evenPath one
  refine ⟨r,track v (2*r),h.sub,h.board g (fun _ => e) (.inl ⟨f,fun k => by omega⟩),h.size,
    h.place ?_ ?_,?_,?_⟩
  · apply h.runA g (n:=r) le_rfl (fun _ m => List.mem_cons.mpr (.inr m))
    intro _
    exact ⟨e,by simp⟩
  · apply h.runB g (n:=r) (by omega) (fun _ m => List.mem_cons.mpr (.inr m)) _ (fun k => by omega)
    exact ⟨0,Nat.zero_le _,f,.inl List.mem_cons_self⟩
  · rw [stillDiff h.sub,sa,one]
  rw [stillDiff h.sub,sb]

theorem Board.takeOdd (g : Board O a b) (no : (still O a).card = 0) (o : ℕ)
    (nb : (still O b).card = 0 ∨ (still O b).card = 2) :
    ∃ s S, S ⊆ O ∧ Board S a b ∧ S.card = 2*s ∧ Placed S a b o (2*s) (chain o s) (oddB o s) ∧
      (still (O \ S) a).card = 0 ∧ (still (O \ S) b).card = 0 ∧ (s = 0 ↔ (still O b).card = 0) := by
  rcases nb with nb|nb
  · refine ⟨0,∅,empty_subset _,⟨g.aInv,g.bInv,by simp,by simp,by simp⟩,rfl,placeZero a b o,?_⟩
    simp [no,nb]
  obtain ⟨s,v,p,h,e,f,sb⟩ := g.oddPath no (by omega)
  have size : 2*s-1+1 = 2*s := by omega
  have sm : o+(2*s-1) = o+2*s-1 := by omega
  refine ⟨s,track v (2*s-1),h.sub,h.board g (fun z => by omega) (.inl ⟨e,fun _ => f⟩),
    h.size.trans size,?_,?_,?_,by omega⟩
  · have j := h.place (o:=o) (E:=chain o s) (F:=oddB o s)
    rw [size] at j
    apply j
    · exact h.runA g (n:=s) (by omega) (fun _ m => m) (fun z => by omega)
    unfold oddB
    rw [ite_eq_right p.ne']
    apply h.runB g (n:=s-1) (by omega)
    · exact fun _ m => List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr m)))
    · exact ⟨0,Nat.zero_le _,e,.inl List.mem_cons_self⟩
    intro _
    exact ⟨2*s-1,le_rfl,f,.inl (by simp [sm])⟩
  · rw [stillDiff h.sub,no,Nat.zero_sub]
  rw [stillDiff h.sub,nb,sb]

theorem Board.takeRing (g : Board O a b) (no : (still O a).card = 0)
    (nb : (still O b).card = 0) (live : O.Nonempty) :
    ∃ k S, 2 ≤ k ∧ S ⊆ O ∧ Board S a b ∧ S.card = 2*k ∧
      (∀ o, Placed S a b o (2*k) (chain o k) (loopB o k)) ∧
      (still (O \ S) a).card = 0 ∧ (still (O \ S) b).card = 0 := by
  obtain ⟨k,v,p,h,e⟩ := g.ring no nb live
  have size : 2*k-1+1 = 2*k := by omega
  refine ⟨k,track v (2*k-1),p,h.sub,h.board g (fun z => by omega) (.inr ⟨by omega,e⟩),
    h.size.trans size,?_,?_,?_⟩
  · intro o
    have j := h.place (o:=o) (E:=chain o k) (F:=loopB o k)
    rw [size] at j
    apply j
    · exact h.runA g (n:=k) (by omega) (fun _ m => m) (fun z => by omega)
    unfold loopB
    rw [ite_eq_right (show k ≠ 0 by omega)]
    have sm : o+(2*k-1) = o+2*k-1 := by omega
    apply h.runB g (n:=k-1) (by omega)
    · exact fun _ m => List.mem_cons.mpr (.inr m)
    · exact ⟨2*k-1,by omega,e,.inr (by simp [sm])⟩
    intro _
    exact ⟨0,Nat.zero_le _,(congrArg b e.symm).trans (g.bInv _),.inl (by simp [sm])⟩
  · rw [stillDiff h.sub,no,Nat.zero_sub]
  rw [stillDiff h.sub,nb,Nat.zero_sub]

end Round
end Pent
end EFL13M33Three.Outside.Regular.Leaf
