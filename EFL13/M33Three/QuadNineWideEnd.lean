module
public import EFL13.M33Three.QuadNineWideLoad
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion TwoBases
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}
theorem Quad.viaWide (S : Quad F L)
    (left : Wide TwoBases.first) (right : Wide TwoBases.last)
    (disjoint : ¬Crossing F L) (n : count F 3 = 13) : Colorable F := by
  by_contra fail
  obtain ⟨O,e,diff⟩ := S.thirteenDifferent fail disjoint n
  obtain ⟨T,form,ne⟩ := sortAgain O S e diff
  have dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N := by
    intro M m N t unequal
    by_contra clash
    exact disjoint ⟨M,m,N,t,unequal,clash⟩
  apply fail
  have sizes := form
  simp only [Order4.form,Prod.mk.injEq] at sizes
  obtain ⟨p,u,lab,r0,r1,r2,r3,lo,hi,both⟩ := wideMove left right S.nine (T.edge S 0)
    (T.edge S 1) sizes.1 sizes.2.1 (T.apart S (by decide)) (T.edge S 2) (T.edge S 3)
    sizes.2.2.1 sizes.2.2.2 (T.apart S (by decide)) ne
  have rain (i : Fin 4) : Rainbow p u (T.R i) := by
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl|rfl|rfl|rfl
    · exact r0
    · exact r1
    · exact r2
    exact r3
  have protect (e : Line) (sub : e ⊆ hidden F L) (two : e.card = 2) : middle p e ≠ u := by
    have cap := S.vacant _ (T.anchor 0).property
    rw [← T.size S] at cap
    have := card_le_card sub
    omega
  have rb (i : Point) (hi : i ∈ L) : Rainbow p u (pairsAt F L i) := by
    have v := rain (T.index i)
    unfold Order4.R at v
    rw [T.back i hi] at v
    exact v
  let H : Line → Fin 4 := fun _ => 0
  have proper : OutsideProper F L H := fun M m N n ne hit => (hit (dis M m N n ne)).elim
  obtain ⟨R,q,enough⟩ := T.wideLoad S form lab lo hi both H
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



theorem thirteenViaWide {Q : Family} (left : Wide TwoBases.first) (right : Wide TwoBases.last)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 13 ≤ count Q 3) (dis : Separated Q L) : Colorable Q := by
  have S := makeQuad sz lin hl four cap (by omega)
  have more : count Q 3 ≤ count (completion Q) 3 := by
    apply card_le_card
    exact filter_subset_filter _ (subset_completion Q)
  have apart := separateCompletion dis
  apply of_completion
  by_cases m : 14 ≤ count (completion Q) 3
  · exact S.fourteen apart m
  exact S.viaWide left right (by
    rintro ⟨M,h,N,k,ne,t⟩
    exact t (apart M h N k ne)) (by omega)
end EFL13M33Three.QuadNine
