module
public import EFL13.M33Three.QuadNineTriPull
public import EFL13.M33Three.QuadNineRename
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}

namespace Tri
def groups : Family := {{0,1,2},{3,4,5},{6,7,8}}
abbrev Rows := Fin 4 → Family
def total (A : Rows) := (A 0).card + (A 1).card + (A 2).card + (A 3).card

structure Standard (A : Rows) : Prop where
  matchings : ∀ i, Row firstNine (A i)
  across : ∀ i, ∀ e ∈ A i, Edge firstNine groups e
  apart : ∀ i j, i ≠ j → Disjoint (A i) (A j)
  sorted : Antitone (fun i => (A i).card)
  lower : 5 ≤ total A
  upper : total A ≤ 10

def Cover := ∀ A : Rows, Standard A → Nonempty (Plan firstNine groups A)

theorem normalize (S : Quad F L) (n : (outer F L).card = 3)
    (dis : ∀ m ∈ outer F L, ∀ t ∈ outer F L, m ≠ t → Disjoint m t) :
    ∃ σ : Point ↪ Point, (outside L).map σ = firstNine ∧ send σ (outer F L) = groups := by
  obtain ⟨A,B,C,ab,ac,bc,eq⟩ := card_eq_three.mp n
  have a : A ∈ outer F L := by rw [eq];simp
  have b : B ∈ outer F L := by rw [eq];simp
  have c : C ∈ outer F L := by rw [eq];simp
  have u := disjoint_iff_inter_eq_empty.mp (dis A a B b ab)
  have v := disjoint_iff_inter_eq_empty.mp (dis A a C c ac)
  have w := disjoint_iff_inter_eq_empty.mp (dis B b C c bc)
  obtain ⟨σ,sy,sa,sb,sc⟩ := Cells.rename (exteriorSub a) (exteriorSub b) (exteriorSub c)
    (show ({0,1,2} : Line) ⊆ firstNine by decide +kernel)
    (show ({3,4,5} : Line) ⊆ firstNine by decide +kernel)
    (show ({6,7,8} : Line) ⊆ firstNine by decide +kernel)
    (S.nine.trans (by decide +kernel)) ((mem_filter.mp a).2.trans (by decide +kernel))
    ((mem_filter.mp b).2.trans (by decide +kernel)) ((mem_filter.mp c).2.trans (by decide +kernel))
    (by rw [u];decide +kernel) (by rw [v];decide +kernel)
    (by rw [w];decide +kernel) (by rw [u,empty_inter];decide +kernel)
  exact ⟨σ,sy,by rw [eq];simp only [send,image_insert,image_singleton,sa,sb,sc,groups]⟩

theorem standardize (S : Quad F L) (P : Order4 F L) {σ : Point ↪ Point}
    (sy : (outside L).map σ = firstNine) (st : send σ (outer F L) = groups)
    (lo : 5 ≤ (Anc F L).card) (hi : (Anc F L).card ≤ 10) :
    Standard (fun i => send σ (P.R i)) := by
  have sum : total (fun i => send σ (P.R i)) = (Anc F L).card := by
    rw [P.mass S]
    simp only [total,send_size]
  refine ⟨?_,?_,fun i j ne => send_apart σ (P.apart S ne),?_,sum.symm ▸ lo,sum.symm ▸ hi⟩
  · intro i
    rw [← sy]
    exact (P.edge S i).sendTo σ
  · intro i e m
    obtain ⟨v,h,rfl⟩ := mem_image.mp m
    rw [← sy,← st]
    exact (rowEdge P S i v h).sendTo σ
  · intro i j le
    simp only [send_size,P.size S]
    exact P.sorted le

theorem applyCover (cover : Cover) (S : Quad F L) (n : (outer F L).card = 3)
    (dis : ∀ m ∈ outer F L, ∀ t ∈ outer F L, m ≠ t → Disjoint m t)
    (few : count F 3 ≤ 13) : Colorable F := by
  obtain ⟨σ,sy,st⟩ := normalize S n dis
  obtain ⟨P⟩ := S.order
  have eq := S.tally
  have many := S.many
  have ok := standardize S P sy st (by omega) (by omega)
  obtain ⟨D⟩ := cover _ ok
  have lift : Nonempty (Plan ((outside L).map σ) (send σ (outer F L))
      (fun i => send σ (P.R i))) := by rw [sy,st];exact ⟨D⟩
  obtain ⟨D'⟩ := lift
  obtain ⟨C⟩ := D'.pull
  exact C.finish S dis

end Tri
end EFL13M33Three.QuadNine
