module
public import EFL13.M33Three.QuadNineTriPlan
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}

namespace Tri
variable {P : Order4 F L}

theorem Plan.precolour (D : Plan (outside L) (outer F L) P.R) (S : Quad F L) :
    PartialRows F L (colour F L D.u D.ink) (fun a => D.W (P.index a)) := by
  refine ⟨?_,fun a _ => D.points (P.index a),fun a _ => D.shades (P.index a),?_⟩
  · intro a ha z h
    obtain ⟨y,free,small,row,star⟩ := D.valid _ _ h
    rw [asRow P ha] at free row
    have lowEq (M) (m : M ∈ Hp F L) (eq : colour F L D.u D.ink M = low z.2) :
        ¬special F L M ∧ D.ink (M \ L) = z.2 := by
      have c := low_inj eq
      split_ifs at c with a
      · exact (ne_of_lt small (congrArg Fin.val c.symm)).elim
      exact ⟨a,c⟩
    refine ⟨S.spoke ha y free,?_⟩
    intro hit
    rcases mem_union.mp hit with used|used
    · obtain ⟨M,hm,eq⟩ := mem_image.mp used
      obtain ⟨m,am⟩ := mem_thru.mp hm
      obtain ⟨no,e⟩ := lowEq M m eq
      exact row _ (hitAnchor m (fun w => no (.inl w)) ha am) e
    · obtain ⟨M,hm,eq⟩ := mem_image.mp used
      obtain ⟨m,xm⟩ := mem_thru.mp hm
      obtain ⟨no,e⟩ := lowEq M m eq
      exact star _ (ordinary S m no) (mem_sdiff.mpr ⟨xm,(mem_sdiff.mp y).2⟩) e
  · exact fun _ ha _ hb z m n => P.unique ha hb (D.separate _ _ z m n)

theorem Plan.finish (D : Plan (outside L) (outer F L) P.R) (S : Quad F L)
    (dis : ∀ m ∈ outer F L, ∀ n ∈ outer F L, m ≠ n → Disjoint m n) : Colorable F := by
  apply (D.precolour S).reserve S D.u (D.proper S dis)
  · intro M m
    unfold colour
    split
    · exact le_rfl
    · next no => exact (D.bound _ (ordinary S m no)).le
  · exact fun _ _ z h => (D.valid _ z h).2.2.1.le
  · intro a ha
    have size := D.quota (P.index a)
    rw [P.size S,P.back _ ha] at size
    exact size

theorem rowEdge (P : Order4 F L) (S : Quad F L) (i) (e) (h : e ∈ P.R i) :
    Edge (outside L) (outer F L) e := by
  have two := (P.edge S i).size e h
  refine ⟨(P.edge S i).inside e h,two,?_⟩
  obtain ⟨M,hm,rfl⟩ := mem_image.mp h
  obtain ⟨m,a⟩ := mem_thru.mp hm
  intro N n sub
  have neq : M ≠ N := fun d =>
    disjoint_left.mp (mem_filter.mp (mem_filter.mp n).1).2 (d ▸ a) (P.anchor i).property
  have le := S.g.linear M (mem_filter.mp m).1 N (mem_filter.mp (mem_filter.mp n).1).1 neq
  have sub' : M \ L ⊆ M ∩ N := fun _ h => mem_inter.mpr ⟨(mem_sdiff.mp h).1,sub h⟩
  have := card_le_card sub'
  omega

end Tri
end EFL13M33Three.QuadNine
