module
public import EFL13.M33Three.QuadNineFieldUse
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}
theorem Order4.shielded (T : Order4 F L) (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (counted : LightRows F L) {p : Lab} {u : Shade} (h : Good (outside L) p u T.R)
    (protect : ∀ e : Line, e ⊆ hidden F L → e.card = 2 → middle p e ≠ u) : Colorable F := by
  have rb (i : Point) (hi : i ∈ L) : Rainbow p u (pairsAt F L i) := by
    have v := h.rain (T.index i)
    unfold Order4.R at v
    rw [T.back i hi] at v
    exact v
  let H : Line → Fin 4 := fun _ => 0
  have proper : OutsideProper F L H := fun M m N n ne hit => (hit (dis M m N n ne)).elim
  obtain ⟨s⟩ := T.spare S H h
  obtain ⟨R,q,enough⟩ := s.lightRows S.four counted
  obtain ⟨V,alt,offer⟩ := S.dispatch h.lab protect H
  obtain ⟨B,done,sizes,covered⟩ := q.superpose alt
  have quotaB : ∀ a ∈ L, 6 ≤ 2*r F L a + (B a).card :=
    fun a ha => (enough a ha).trans (Nat.add_le_add_left (sizes a ha) _)
  have cut : ∀ x ∈ wants F L, ∃ a, (a,x) ∈ E F L ∧ marked B (a,x) := by
    intro x hx
    obtain ⟨a,m,v⟩ := offer x hx
    obtain ⟨i,hi,b,hb⟩ := covered x a (mem_E.mp m).1 v
    exact ⟨i,(done.valid i hi (x,b) hb).1,b,hb⟩
  refine done.complete S.g S.hl (fun _ m _ n ne touch => S.combine h.lab rb proper m n ne touch)
    (filter_subset _ _) ?_ (S.tight done dis quotaB cut)
  intro M _ i eq
  by_contra no
  change M ∉ outer F L at no
  rw [combined,ite_eq_right no] at eq
  exact away i _ _ _ _ eq.symm


theorem Order4.sixActive (T : Order4 F L) (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (form : T.form = (3,3,2,2)) (three : (hidden F L).card = 3) : Colorable F := by
  obtain ⟨p,u,ok,protect⟩ := Field.shieldSix T S form three
  apply T.shielded S dis (.inl ?_) ok protect
  simp only [Order4.form,Prod.mk.injEq] at form
  unfold load6
  rw [T.tally4 S quota,form.1,form.2.1,form.2.2.1,form.2.2.2]
  decide
end EFL13M33Three.QuadNine
