module
public import EFL13.M33Three.ReciprocalPairSignal
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10.Few
open Finset
variable {R : Fin 13 → Fin 9 → Prop}

/-- At least three colours in total and two away from each active point suffice.
    The two witnesses away from a point need not be at different points. -/
theorem slimChoice
    (three : ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (∃ x, R x i) ∧ (∃ x, R x j) ∧ ∃ x, R x k)
    (away : ∀ p : Fin 13, (∃ u, R p u) →
      ∃ x y i j, x ≠ p ∧ y ≠ p ∧ i ≠ j ∧ R x i ∧ R y j) :
    ∀ t : Fin 9, ∃ x y : Fin 13, ∃ i j : Fin 9,
      x ≠ y ∧ i ≠ j ∧ i ≠ t ∧ j ≠ t ∧ R x i ∧ R y j := by
  intro t
  obtain ⟨i,j,k,ij,ik,jk,⟨a,ai⟩,⟨b,bj⟩,c,ck⟩ := three
  have two : ∃ x y u v, u ≠ v ∧ u ≠ t ∧ v ≠ t ∧ R x u ∧ R y v := by
    by_cases it : i = t
    · subst t
      exact ⟨b,c,j,k,jk,ij.symm,ik.symm,bj,ck⟩
    by_cases jt : j = t
    · subst t
      exact ⟨a,c,i,k,ik,ij,jk.symm,ai,ck⟩
    exact ⟨a,b,i,j,ij,it,jt,ai,bj⟩
  obtain ⟨x,y,u,v,uv,ut,vt,xu,yv⟩ := two
  by_cases xy : x = y
  · subst y
    obtain ⟨z,w,m,n,zx,wx,mn,zm,wn⟩ := away x ⟨u,xu⟩
    have other : ∃ p l, p ≠ x ∧ l ≠ t ∧ R p l := by
      by_cases mt : m = t
      · subst t
        exact ⟨w,n,wx,mn.symm,wn⟩
      exact ⟨z,m,zx,mt,zm⟩
    obtain ⟨p,l,px,lt,pl⟩ := other
    by_cases lu : l = u
    · subst l
      exact ⟨p,x,u,v,px,uv,ut,vt,pl,yv⟩
    exact ⟨p,x,l,u,px,lu,lt,ut,pl,xu⟩
  exact ⟨x,y,u,v,xy,uv,ut,vt,xu,yv⟩

theorem slimChoiceIff :
    (∀ t : Fin 9, ∃ x y : Fin 13, ∃ i j : Fin 9,
      x ≠ y ∧ i ≠ j ∧ i ≠ t ∧ j ≠ t ∧ R x i ∧ R y j) ↔
    (∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (∃ x, R x i) ∧ (∃ x, R x j) ∧ ∃ x, R x k) ∧
    (∀ p : Fin 13, (∃ u, R p u) →
      ∃ x y i j, x ≠ p ∧ y ≠ p ∧ i ≠ j ∧ R x i ∧ R y j) := by
  refine ⟨?_,fun h => slimChoice h.1 h.2⟩
  intro h
  constructor
  · obtain ⟨x,y,i,j,_,ij,_,_,xi,yj⟩ := h 0
    obtain ⟨z,w,k,l,_,kl,ki,li,zk,wl⟩ := h i
    by_cases kj : k = j
    · subst k
      exact ⟨i,j,l,ij,li.symm,kl,⟨x,xi⟩,⟨y,yj⟩,w,wl⟩
    exact ⟨i,j,k,ij,ki.symm,Ne.symm kj,⟨x,xi⟩,⟨y,yj⟩,z,zk⟩
  intro p _
  have outside (t : Fin 9) : ∃ x i, x ≠ p ∧ i ≠ t ∧ R x i := by
    obtain ⟨x,y,i,j,xy,_,it,jt,xi,yj⟩ := h t
    by_cases xp : x = p
    · subst x
      exact ⟨y,j,xy.symm,jt,yj⟩
    exact ⟨x,i,xp,it,xi⟩
  obtain ⟨x,i,xp,_,xi⟩ := outside 0
  obtain ⟨y,j,yp,ji,yj⟩ := outside i
  exact ⟨x,y,i,j,xp,yp,ji.symm,xi,yj⟩

/-- Cardinality version for computed sets of available colours.
    Subsets of the actual colours suffice. -/
theorem slimCount {U : Finset (Fin 9)} {V : Fin 13 → Finset (Fin 9)}
    (three : 3 ≤ U.card) (real : ∀ i ∈ U, ∃ x, R x i)
    (two : ∀ p, (∃ u, R p u) → 2 ≤ (V p).card)
    (away : ∀ p, ∀ i ∈ V p, ∃ x, x ≠ p ∧ R x i) :
    ∀ t : Fin 9, ∃ x y : Fin 13, ∃ i j : Fin 9,
      x ≠ y ∧ i ≠ j ∧ i ≠ t ∧ j ≠ t ∧ R x i ∧ R y j := by
  apply slimChoice
  · obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp three
    exact ⟨i,j,k,ij,ik,jk,real i hi,real j hj,real k hk⟩
  intro p hp
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (two p hp)
  obtain ⟨x,xp,xi⟩ := away p i hi
  obtain ⟨y,yp,yj⟩ := away p j hj
  exact ⟨x,y,i,j,xp,yp,ij,xi,yj⟩

end EFL13M33Three.QuadNine.Walk10.Few
