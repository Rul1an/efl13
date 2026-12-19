module
public import EFL13.M33Three.LeafPentRings
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
namespace Round
variable {a b : P → P} {O : Line} {t i j : ℕ} {u : ℕ → P}

theorem reunite {S : Line} (sub : S ⊆ O) : S ∪ (O \ S) = O := by
  ext x
  simp only [mem_union,mem_sdiff]
  exact ⟨fun h => h.elim (@sub x) And.left,fun h => or_iff_not_imp_left.mpr fun n => ⟨h,n⟩⟩

theorem Placed.paste {S : Line} {o n m : ℕ} {E F G H : Edges}
    (l : Placed S a b o n E F) (r : Placed (O \ S) a b (o+n) m G H)
    (g : Board O a b) (h : Board S a b) (sub : S ⊆ O) :
    Placed O a b o (n+m) (E ++ G) (F ++ H) := by
  have dis : Disjoint S (O \ S) := disjoint_left.mpr fun _ m n => (mem_sdiff.mp n).2 m
  have t := l.join r h (g.takeAway h) dis
  rw [reunite sub] at t
  exact t

theorem Board.normal (g : Board O a b) (size : O.card = 11)
    (one : (still O a).card = 1) (nb : (still O b).card = 1 ∨ (still O b).card = 3) :
    ∃ r s k l, Shape r s k l ∧ (s = 0 ↔ (still O b).card = 1) ∧
      Placed O a b 0 11 (rowA r s k l) (rowB r s k l) := by
  obtain ⟨r,S,sub,gs,sz,f,na,n⟩ := g.takeEven one
  have gl := g.takeAway gs
  have rest := card_sdiff_of_subset sub
  obtain ⟨s,T,inc,gt,ct,j,ua,ub,szero⟩ := gl.takeOdd na (2*r+1) (by omega)
  have last := card_sdiff_of_subset inc
  obtain ⟨k,l,pk,pl,c,loops⟩ := (gl.takeAway gt).rings ua ub (by omega) (2*r+1+2*s)
  have limit := card_le_card sub
  have lim := card_le_card inc
  have sum : r+s+k+l = 5 := by omega
  refine ⟨r,s,k,l,⟨sum,pk,pl⟩,by omega,?_⟩
  unfold Loops at loops
  have end' := j.paste loops gl gt inc
  rw [chainJoin,← Nat.mul_add] at end'
  have append := @Placed.paste a b O S 0 (2*r+1) (2*(s+(k+l))) (evenA r) (evenB r)
    (chain (2*r+1) (s+(k+l))) (oddB (2*r+1) s ++ (loopB (2*r+1+2*s) k ++ loopB (2*r+1+2*s+2*k) l)) f
  rw [Nat.zero_add] at append
  have t := append end' g gs sub
  rw [show 2*r+1+2*(s+(k+l)) = 11 by omega,show s+(k+l) = s+k+l by omega] at t
  simpa only [rowA,rowB,evenA,evenB,oddB,List.cons_append,List.append_assoc] using t

theorem noDiag {o n : ℕ} : (i,i) ∉ chain o n := by
  intro m
  obtain ⟨j,_,e⟩ := List.mem_map.mp m
  obtain ⟨x,y⟩ := Prod.mk.inj e
  omega

theorem noLoop {o k : ℕ} (_h : k = 0 ∨ 2 ≤ k) : (i,i) ∉ loopB o k := by
  unfold loopB
  split
  · simp
  intro m
  rcases List.mem_cons.mp m with e|e
  · obtain ⟨x,y⟩ := Prod.mk.inj e
    omega
  exact noDiag e

theorem shared {r s k l : ℕ} (h : Shape r s k l)
    (x : edge (rowA r s k l) i i) (y : edge (rowB r s k l) i i) : r = 0 := by
  have m := x.elim id id
  simp only [rowA,List.mem_cons,List.mem_append] at m
  have e : i = 2*r := (Prod.mk.inj (m.resolve_right (fun k => k.elim noDiag noDiag))).1
  have q := y.elim id id
  simp only [rowB,List.mem_cons,List.mem_append] at q
  rcases q with d | (((d | d) | d) | d)
  · have := (Prod.mk.inj d).1; omega
  · exact (noDiag d).elim
  · split at d
    · simp at d
    rcases List.mem_cons.mp d with w|w
    · have := (Prod.mk.inj w).1; omega
    rcases List.mem_cons.mp w with v|v
    · have := (Prod.mk.inj v).1; omega
    exact (noDiag v).elim
  · exact (noLoop h.2.1 d).elim
  exact (noLoop (h.2.2.imp_right fun j => j.1.trans j.2) d).elim

end Round
end Pent
end EFL13M33Three.Outside.Regular.Leaf
