module
public import EFL13.M33Three.QuadNineTwinLoad
public import EFL13.M33Three.QuadNinePinClose
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}
theorem Order4.singles (T : Order4 F L) (S : Quad F L)
    (banks : ∀ t ∈ duo8, Twins t)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (a : 4 ≤ (T.R 0).card) (b : 3 ≤ (T.R 1).card)
    (c : (T.R 2).card = 1) (d : (T.R 3).card = 1) : Colorable F := by
  obtain ⟨p,u,lab,r0,r1,r2,r3,both⟩ := twinsMove banks S.nine (T.edge S 0)
    (T.edge S 1) (T.apart S (by decide)) (T.edge S 2) c (T.edge S 3) d (T.apart S (by decide))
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
  obtain ⟨R,q,enough⟩ := T.twinLoad S (by omega) b c d lab both H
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


def TwinRest (F : Family) (L : Line) :=
  ∃ T : Order4 F L, T.form = (4,2,2,2) ∨ (T.form = (3,3,2,2) ∧ (hidden F L).card = 3)

theorem shapeTen (a b c d : ℕ) (u : a ≤ 4) (v : b ≤ a) (w : c ≤ b) (x : d ≤ c)
    (y : a+b+c+d = 10) :
    MixFit a b c d ∨ (a,b,c,d) = (4,4,1,1) ∨ (a,b,c,d) = (4,3,2,1) ∨
    (a,b,c,d) = (4,2,2,2) ∨ (a,b,c,d) = (3,3,2,2) := by
  simp only [MixFit,light,quota,Prod.mk.injEq]
  omega

theorem Quad.tenSplit (S : Quad F L) (banks : ∀ t ∈ duo8, Twins t)
    (pins : ∀ t ∈ duo8, PinBank t)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (mass : (Anc F L).card = 10) : Colorable F ∨ TwinRest F L := by
  obtain ⟨T⟩ := S.order
  have hi : (T.R 0).card ≤ 4 := by
    rw [T.size S]
    exact (S.row _ (T.anchor 0).property).1
  have dec (i j : Fin 4) (le : i ≤ j) : (T.R j).card ≤ (T.R i).card := by
    rw [T.size S,T.size S]
    exact T.sorted le
  rw [T.mass S] at mass
  rcases shapeTen _ _ _ _ hi (dec 0 1 (by decide)) (dec 1 2 (by decide))
      (dec 2 3 (by decide)) mass with fit|ex|ex|ex|ex
  · exact Or.inl (T.byCounts S dis fit)
  · simp only [Prod.mk.injEq] at ex
    exact Or.inl (T.singles S banks dis (by omega) (by omega) (by omega) (by omega))
  · simp only [Prod.mk.injEq] at ex
    exact Or.inl (T.twoOne S pins dis (by omega) (by omega) (by omega) (by omega))
  · exact Or.inr ⟨T,Or.inl ex⟩
  have eq := ex
  simp only [Prod.mk.injEq] at eq
  have cap := S.vacant _ (T.anchor 0).property
  rw [← T.size S] at cap
  by_cases three : (hidden F L).card = 3
  · exact Or.inr ⟨T,Or.inr ⟨ex,three⟩⟩
  refine Or.inl (T.mix S dis (.inl ?_) (by omega) (.inl (by omega)))
  change (∑ a ∈ L, quota (r F L a)) ≤ 4
  rw [T.tally4 S quota]
  unfold quota
  omega
end EFL13M33Three.QuadNine
