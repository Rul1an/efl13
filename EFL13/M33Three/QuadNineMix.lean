module
public import EFL13.M33Three.QuadNineOverlap
public import EFL13.M33Three.QuadNineShield
public import EFL13.M33Three.QuadNineLight
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg doubleCount)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}
theorem Order4.tally4 (T : Order4 F L) (S : Quad F L) (f : ℕ → ℕ) :
    (∑ a ∈ L, f (r F L a)) =
    f (T.R 0).card + f (T.R 1).card + f (T.R 2).card + f (T.R 3).card := by
  rw [← Finset.sum_attach]
  change (∑ x : ↥L, f (r F L x.val)) = _
  rw [← Equiv.sum_comp T.anchor (fun x => f (r F L x.val))]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,← Nat.add_assoc,T.size S]
  rfl

theorem Order4.mass (T : Order4 F L) (S : Quad F L) :
    (Anc F L).card = (T.R 0).card + (T.R 1).card + (T.R 2).card + (T.R 3).card := by
  have rows : (∑ x ∈ L, r F L x) = (Anc F L).card := by
    simpa only [one_mul,deg,r] using doubleCount (Anc F L) L 1
      (fun _ hm => (S.anc hm).2.1)
  exact rows.symm.trans (T.tally4 S (fun n => n))

theorem Order4.mix (T : Order4 F L) (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (counted : LightRows F L) (bound3 : (hidden F L).card ≤ 3)
    (avoid : (hidden F L).card ≤ 2 ∨ 3 ≤ (T.R 2).card ∨ (T.R 3).card = 0) : Colorable F := by
  obtain ⟨p,u,h,protect⟩ := T.shield S bound3 avoid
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

end EFL13M33Three.QuadNine
