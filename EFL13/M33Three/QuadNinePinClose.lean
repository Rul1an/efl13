module
public import EFL13.M33Three.QuadNinePinLoad
public import EFL13.M33Three.QuadNineEleven
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}
theorem Order4.twoOne (T : Order4 F L) (S : Quad F L)
    (banks : ∀ t ∈ duo8, PinBank t)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (a : 4 ≤ (T.R 0).card) (b : 3 ≤ (T.R 1).card)
    (c : (T.R 2).card = 2) (d : (T.R 3).card = 1) : Colorable F := by
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (T.R 3).card by omega)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by rw [(T.edge S 3).size _ he]; decide)
  obtain ⟨p,lab,r0,r1,r2⟩ := pinMove banks S.nine (T.edge S 0) (T.edge S 1)
    (T.apart S (by decide)) (T.edge S 2) c ((T.edge S 3).inside _ he hx)
  obtain ⟨r3,six⟩ := onePinned (T.edge S 3) d S.nine lab (x := x)
    (mem_biUnion.mpr ⟨e,he,hx⟩)
  have rain (i : Fin 4) : Rainbow p (p x) (T.R i) := by
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl|rfl|rfl|rfl
    · exact r0
    · exact r1
    · exact r2
    exact r3
  have protect (e : Line) (sub : e ⊆ hidden F L) (two : e.card = 2) : middle p e ≠ p x := by
    have cap := S.vacant _ (T.anchor 0).property
    rw [← T.size S] at cap
    have := card_le_card sub
    omega
  have rb (i : Point) (hi : i ∈ L) : Rainbow p (p x) (pairsAt F L i) := by
    have v := rain (T.index i)
    unfold Order4.R at v
    rw [T.back i hi] at v
    exact v
  let H : Line → Fin 4 := fun _ => 0
  have proper : OutsideProper F L H := fun M m N n ne hit => (hit (dis M m N n ne)).elim
  obtain ⟨R,q,enough⟩ := T.pinLoad S (by omega) b c d lab six H
  obtain ⟨V,alt,offer⟩ := S.dispatch lab protect H
  obtain ⟨B,done,sizes,covered⟩ := q.superpose alt
  have quotaB : ∀ a ∈ L, 6 ≤ 2*r F L a + (B a).card :=
    fun a ha => (enough a ha).trans (Nat.add_le_add_left (sizes a ha) _)
  have cut : ∀ x ∈ wants F L, ∃ a, (a,x) ∈ E F L ∧ marked B (a,x) := by
    intro x hx
    obtain ⟨a,m,v⟩ := offer x hx
    obtain ⟨i,hi,b,hb⟩ := covered x a (mem_E.mp m).1 v
    exact ⟨i,(done.valid i hi (x,b) hb).1,b,hb⟩
  refine done.complete S.g S.hl (fun _ m _ n ne touch => S.combine lab rb proper m n ne touch)
    (filter_subset _ _) ?_ (S.tight done dis quotaB cut)
  intro M _ i eq
  by_contra no
  change M ∉ outer F L at no
  rw [combined,ite_eq_right no] at eq
  exact away i _ _ _ _ eq.symm


theorem Quad.viaEleven (S : Quad F L) (banks : ∀ t ∈ duo8, PinBank t)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (many : 11 ≤ (Anc F L).card) : Colorable F := by
  rcases S.eleven dis many with done|⟨_,T,eq⟩
  · exact done
  simp only [Order4.form,Prod.mk.injEq] at eq
  obtain ⟨a,b,c,d⟩ := eq
  exact T.twoOne S banks dis a.ge (by omega) c d
end EFL13M33Three.QuadNine
