module
public import EFL13.M33Three.QuadNineTwinSplit
public import EFL13.M33Three.QuadNineTwinReady
@[expose] public section

namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}

/-- Two rows of length at least three need no load. The two singleton rows
share eight distinct diagonal choices. A separate assignment covers the
hidden columns, provided the spare shade avoids all hidden pair midpoints. -/
theorem Order4.twin3311Finish (T : Order4 F L) (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (a : 3 ≤ (T.R 0).card) (b : 3 ≤ (T.R 1).card)
    (c : (T.R 2).card = 1) (d : (T.R 3).card = 1)
    {p : Lab} {u : Shade} (lab : Set.InjOn p (↑(outside L) : Set Point))
    (r0 : Rainbow p u (T.R 0)) (r1 : Rainbow p u (T.R 1))
    (r2 : Rainbow p u (T.R 2)) (r3 : Rainbow p u (T.R 3))
    (both : 8 ≤ (free (outside L) p u (T.R 2) ∪ free (outside L) p u (T.R 3)).card)
    (protect : ∀ e : Line, e ⊆ hidden F L → e.card = 2 → middle p e ≠ u) :
    Colorable F := by
  have rain (i : Fin 4) : Rainbow p u (T.R i) := by
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl|rfl|rfl|rfl
    · exact r0
    · exact r1
    · exact r2
    exact r3
  have rb (i : Point) (hi : i ∈ L) : Rainbow p u (pairsAt F L i) := by
    have v := rain (T.index i)
    unfold Order4.R at v
    rwa [T.back i hi] at v
  let H : Line → Fin 4 := fun _ => 0
  have proper : OutsideProper F L H := fun M m N n ne hit => (hit (dis M m N n ne)).elim
  obtain ⟨R,q,enough⟩ := T.twinLoad S a b c d lab both H
  obtain ⟨V,alt,offer⟩ := S.dispatch lab protect H
  obtain ⟨B,done,sizes,covered⟩ := q.superpose alt
  have quotaB : ∀ a ∈ L, 6 ≤ 2*r F L a + (B a).card :=
    fun a ha => (enough a ha).trans (Nat.add_le_add_left (sizes a ha) _)
  have cut : ∀ x ∈ wants F L, ∃ a, (a,x) ∈ E F L ∧ marked B (a,x) := by
    intro x hx
    obtain ⟨a,m,v⟩ := offer x hx
    obtain ⟨i,hi,t,ht⟩ := covered x a (mem_E.mp m).1 v
    exact ⟨i,(done.valid i hi (x,t) ht).1,t,ht⟩
  refine done.complete S.g S.hl (fun _ m _ n ne touch => S.combine lab rb proper m n ne touch)
    (filter_subset _ _) ?_ (S.tight done dis quotaB cut)
  intro M _ i eq
  by_contra no
  change M ∉ outer F L at no
  rw [combined,ite_eq_right no] at eq
  exact away i _ _ _ _ eq.symm

/-- Add the unique possible hidden pair to the first matching temporarily.
This forces the spare shade of the twin certificate to avoid its midpoint. -/
theorem Order4.twin3311 (T : Order4 F L) (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (form : T.form = (3,3,1,1)) (small : (hidden F L).card ≤ 2) : Colorable F := by
  simp only [Order4.form,Prod.mk.injEq] at form
  obtain ⟨a,b,c,d⟩ := form
  have ext : ∃ A : Family, Row (outside L) A ∧ Disjoint A (T.R 1) ∧ T.R 0 ⊆ A ∧
      ∀ e : Line, e ⊆ hidden F L → e.card = 2 → e ∈ A := by
    by_cases two : (hidden F L).card = 2
    · refine ⟨insert (hidden F L) (T.R 0),
        (T.edge S 0).attach (filter_subset _ _) two (fun _ m => hidden_off m),
        ?_,subset_insert _ _,?_⟩
      · apply disjoint_left.mpr
        intro e h k
        rcases mem_insert.mp h with rfl|m
        · obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (hidden F L).card by omega)
          exact hidden_off (a := (T.anchor 1).val) hy (mem_biUnion.mpr ⟨_,k,hy⟩)
        exact disjoint_left.mp (T.apart S (by decide)) m k
      · intro e sub sz
        rw [eq_of_subset_of_card_le sub (by omega)]
        exact mem_insert_self _ _
    refine ⟨T.R 0,T.edge S 0,T.apart S (by decide),Subset.rfl,?_⟩
    intro e sub sz
    have := card_le_card sub
    omega
  obtain ⟨A,row,off,sub,cover⟩ := ext
  obtain ⟨p,u,lab,r0,r1,r2,r3,both⟩ := twinsMove twinRoots S.nine row
    (T.edge S 1) off (T.edge S 2) c (T.edge S 3) d (T.apart S (by decide))
  exact T.twin3311Finish S dis a.ge b.ge c d lab (r0.shrink sub) r1 r2 r3 both
    (fun e h sz => r0.spare e (cover e h sz))

end EFL13M33Three.QuadNine
