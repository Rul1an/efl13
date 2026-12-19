module
public import EFL13.M33Three.LeafDuoApply
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Duo
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {x y z a b e p : P} {J U V : Line}

theorem outgoing (lin : Linear Q) (cov : Covers Q) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (dx : degree Q x = 1) (ht : U ∈ tri Q) (hx : x ∈ U) (out : p ∉ U) :
    link Q x p := by
  by_contra no
  obtain ⟨V,hv,m⟩ := Five.missing lin cov cap (show x ≠ p by rintro rfl; exact out hx) no
  obtain ⟨T,eq⟩ := card_eq_one.mp (show (atPt (tri Q) x).card = 1 from dx)
  have hu : U ∈ atPt (tri Q) x := mem_filter.mpr ⟨ht,hx⟩
  rw [eq,mem_singleton] at hu hv
  exact out ((hv.trans hu.symm) ▸ m)

theorem choosePair (lin : Linear Q) (cov : Covers Q) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (xy : x ≠ y) (dx : degree Q x = 1) (dy : degree Q y = 1)
    (size : J.card = 4) (two : ∀ p ∈ J, degree Q p = 2)
    (ht : U ∈ tri Q) (hx : x ∈ U) (hy : y ∈ U) :
    ∃ z ∈ J, ∃ a ∈ J, link Q z a ∧ ∀ p ∈ J, p ≠ z → p ∉ U := by
  by_cases hit : ∃ z ∈ J, z ∈ U
  · obtain ⟨z,hz,uz⟩ := hit
    have dz := two z hz
    have xz : x ≠ z := by rintro rfl; omega
    have yz : y ≠ z := by rintro rfl; omega
    obtain ⟨hu,k⟩ := mem_filter.mp ht
    have eq : U = {x,y,z} := by
      symm
      apply eq_of_subset_of_card_le (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr uz)))
      simp [xy,xz,yz,k]
    have out (p) (hp : p ∈ J) (ne : p ≠ z) : p ∉ U := by
      have := two p hp
      rw [eq,mem_insert,mem_insert,mem_singleton]
      grind
    by_cases ok : ∃ a ∈ J, link Q z a
    · obtain ⟨a,ha,e⟩ := ok
      exact ⟨z,hz,a,ha,e,out⟩
    obtain ⟨V,hv,_,m,s⟩ := second lin cov cap hu k uz dz
      (show Isolated Q J z from fun p hp g => ok ⟨p,hp,g⟩)
    have sub : J ⊆ V := by
      intro p hp
      by_cases n : p = z
      · exact n.symm ▸ m
      exact s (mem_sdiff.mpr ⟨hp,out p hp n⟩)
    have := card_le_card sub
    have := cap V hv
    omega
  obtain ⟨z,hz,a,ha,m⟩ := quadLink lin cov cap size (fun p hp => (two p hp).le)
  exact ⟨z,hz,a,ha,m,fun p hp _ g => hit ⟨p,hp,g⟩⟩

end Duo
end EFL13M33Three.Outside.Regular.Leaf
