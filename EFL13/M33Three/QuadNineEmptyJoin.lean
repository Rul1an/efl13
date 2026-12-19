module
public import EFL13.M33Three.QuadNineEmptyChoice
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}

namespace Empty
theorem join {z a b : Point} {i j : Shade} {D G : Board} {c : Line → Fin 13}
    (ha : a ∈ L) (hb : b ∈ L) (ne : a ≠ b)
    (other : ∀ t ∈ L, t ≠ a → t ≠ b → 3 ≤ r F L t)
    (dif : i ≠ j) (off : Disjoint D G)
    (da : ∀ w ∈ D, w.1 ≠ z ∧ w.2 ≠ i) (gb : ∀ w ∈ G, w.1 ≠ z ∧ w.2 ≠ j)
    (left : GoodAt F L c a (insert (z,i) D))
    (right : GoodAt F L c b (insert (z,j) G)) :
    ∃ R, PartialRows F L c R ∧
      (∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ marked R (x,z) ∧ marked R (y,z)) ∧
      ∀ t ∈ L, 6 ≤ 2*r F L t + (R t).card := by
  let R (t : Point) := if t = a then insert (z,i) D else if t = b then insert (z,j) G else ∅
  have ra : R a = insert (z,i) D := by simp [R]
  have rb : R b = insert (z,j) G := by simp [R,ne.symm]
  have dis : Disjoint (R a) (R b) := by
    rw [ra,rb]
    apply disjoint_left.mpr
    intro w h k
    rcases mem_insert.mp h with rfl|m
    · rcases mem_insert.mp k with e|n
      · exact dif (Prod.mk.inj e).2
      exact (gb _ n).1 rfl
    rcases mem_insert.mp k with rfl|n
    · exact (da _ m).1 rfl
    exact disjoint_left.mp off m n
  have ok (t) (ht : t ∈ L) : GoodAt F L c t (R t) := by
    by_cases h : t = a
    · subst t;rw [ra];exact left
    by_cases k : t = b
    · subst t;rw [rb];exact right
    have le := other t ht h k
    rw [show R t = ∅ by simp [R,h,k]]
    refine ⟨by simp,by simp,by simp,?_⟩
    omega
  have loc {w : Cell} {t : Point} (m : w ∈ R t) : t = a ∨ t = b := by
    by_contra! h
    simp [R,h] at m
  refine ⟨R,⟨fun t ht => (ok t ht).valid,fun t ht => (ok t ht).points,
    fun t ht => (ok t ht).shades,?_⟩,
    ⟨a,ha,b,hb,ne,⟨i,by change (z,i) ∈ R a;rw [ra];exact mem_insert_self ..⟩,
      ⟨j,by change (z,j) ∈ R b;rw [rb];exact mem_insert_self ..⟩⟩,fun t ht => (ok t ht).quota⟩
  intro t _ s _ w h k
  rcases loc h with rfl|rfl <;> rcases loc k with rfl|rfl
  · rfl
  · exact (disjoint_left.mp dis h k).elim
  · exact (disjoint_left.mp dis k h).elim
  · rfl

theorem finish (S : Quad F L) {z : Point} (hz : z ∈ hidden F L)
    (two : deg (outer F L) z = 2) (n : (outer F L).card = 2)
    (alone : ∀ x ∈ wants F L, x = z)
    {p : Lab} {u : Shade} {H : Line → Fin 4}
    (lab : Set.InjOn p (↑(outside L) : Set Point))
    (rb : ∀ a ∈ L, Rainbow p u (pairsAt F L a))
    (proper : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → ¬ Disjoint M N → H M ≠ H N)
    (h : Ready L (r F L) (fun a => freeLow F L (combined F L p u H) a z)
      (diag F L p u) z) : Colorable F := by
  obtain ⟨a,ha,b,hb,ne,other,i,hi,j,hj,dif,D,sd,G,sg,off,da,gb,qd,qg⟩ := h
  obtain ⟨R,q,m,quota⟩ := join ha hb ne other dif off da gb
    (addOne S lab hz ha hi sd da qd) (addOne S lab hz hb hj sg gb qg)
  refine S.twoWith q n.le two m (fun _ x _ y d s => S.combine lab rb proper x y d s)
    ?_ quota (fun x hx neq => (neq (alone x hx)).elim)
  intro M _ i eq
  by_contra no
  change M ∉ outer F L at no
  rw [combined,ite_eq_right no] at eq
  exact away i _ _ _ _ eq.symm

end Empty
end EFL13M33Three.QuadNine
