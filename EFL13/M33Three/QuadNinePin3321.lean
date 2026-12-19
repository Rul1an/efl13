module
public import EFL13.M33Three.QuadNineFieldClique
public import EFL13.M33Three.QuadNinePins
public import EFL13.M33Three.QuadNinePinClose
@[expose] public section

namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family)
set_option maxHeartbeats 2400000
variable {F : Family} {L : Line}

/-- For shape 3321 a pinned endpoint of the last row gives six available points
in that row. The three preceding rows only need to avoid the pin and be rainbow. -/
theorem Order4.pin3321Finish (T : Order4 F L) (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (form : T.form = (3,3,2,1))
    {x : Point} (hx : x ∈ support (T.R 3))
    {p : Lab} (lab : Set.InjOn p (↑(outside L) : Set Point))
    (r0 : Rainbow p (p x) (T.R 0)) (r1 : Rainbow p (p x) (T.R 1))
    (r2 : Rainbow p (p x) (T.R 2))
    (protect : ∀ e : Line, e ⊆ hidden F L → e.card = 2 → middle p e ≠ p x) :
    Colorable F := by
  simp only [Order4.form,Prod.mk.injEq] at form
  obtain ⟨a,b,c,d⟩ := form
  obtain ⟨r3,six⟩ := onePinned (T.edge S 3) d S.nine lab hx
  have rain (i : Fin 4) : Rainbow p (p x) (T.R i) := by
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl|rfl|rfl|rfl
    · exact r0
    · exact r1
    · exact r2
    exact r3
  have rb (i : Point) (hi : i ∈ L) : Rainbow p (p x) (pairsAt F L i) := by
    have v := rain (T.index i)
    unfold Order4.R at v
    rw [T.back i hi] at v
    exact v
  let H : Line → Fin 4 := fun _ => 0
  have proper : OutsideProper F L H := fun M m N n ne hit => (hit (dis M m N n ne)).elim
  obtain ⟨R,q,enough⟩ := T.pinLoad S a.ge b.ge c d lab six H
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

/-- The only possible hidden pair can be added to the first matching before
applying pinMove, which automatically protects this pair. -/
theorem Order4.pin3321 (T : Order4 F L) (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (form : T.form = (3,3,2,1)) (small : (hidden F L).card ≤ 2) : Colorable F := by
  have shape := form
  simp only [Order4.form,Prod.mk.injEq] at shape
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (T.R 3).card by omega)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by rw [(T.edge S 3).size _ he]; decide)
  have sup : x ∈ support (T.R 3) := mem_biUnion.mpr ⟨e,he,hx⟩
  have out := (T.edge S 3).subset sup
  by_cases two : (hidden F L).card = 2
  · have row : Row (outside L) (insert (hidden F L) (T.R 0)) :=
      (T.edge S 0).attach (filter_subset _ _) two (fun _ m => hidden_off m)
    have off : Disjoint (insert (hidden F L) (T.R 0)) (T.R 1) := by
      apply disjoint_left.mpr
      intro f hf k
      rcases mem_insert.mp hf with rfl|a
      · obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (hidden F L).card by omega)
        exact hidden_off (a := (T.anchor 1).val) hy (mem_biUnion.mpr ⟨_,k,hy⟩)
      exact disjoint_left.mp (T.apart S (by decide)) a k
    obtain ⟨p,lab,r0,r1,r2⟩ := pinMove pinRoots S.nine row (T.edge S 1) off
      (T.edge S 2) shape.2.2.1 out
    apply T.pin3321Finish S dis form sup lab (r0.shrink (subset_insert _ _)) r1 r2
    intro f sub sz
    rw [eq_of_subset_of_card_le sub (by omega)]
    exact r0.spare _ (mem_insert_self _ _)
  obtain ⟨p,lab,r0,r1,r2⟩ := pinMove pinRoots S.nine (T.edge S 0) (T.edge S 1)
    (T.apart S (by decide)) (T.edge S 2) shape.2.2.1 out
  apply T.pin3321Finish S dis form sup lab r0 r1 r2
  intro f sub sz
  have := card_le_card sub
  omega

end EFL13M33Three.QuadNine
