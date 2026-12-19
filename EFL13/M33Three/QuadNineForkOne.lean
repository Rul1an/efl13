module
public import EFL13.M33Three.QuadNineForkFree
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork
open Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {R : Fin 3 → Matching}
/-- When a nonzero shade is already occupied by the short row, at most
two of the three full rows can also occupy it. -/
theorem Full.one (h : Full R) {D : Matching} (two : ∀ e ∈ D, e.card = 2)
    (miss : ∀ i, Disjoint D (R i)) (off : ∀ e ∈ D, (0 : Shade) ∉ e)
    {a b : Shade} (na : a ≠ 0) (nb : b ≠ 0) (ab : a ≠ b) (u : Shade) :
    ∃ z ∈ ({a,b} : Finset Shade), z ≠ u ∧ (z ∉ inks D ∨ ∃ i, z ∉ inks (R i)) := by
  obtain ⟨z,m,ne,nz⟩ : ∃ z ∈ ({a,b} : Finset Shade), z ≠ u ∧ z ≠ 0 := by
    by_cases q : a = u
    · exact ⟨b,by simp,q ▸ ab.symm,nb⟩
    exact ⟨a,by simp,q,na⟩
  refine ⟨z,m,ne,?_⟩
  by_contra! no
  obtain ⟨e,mem,eq⟩ := mem_image.mp no.1
  exact fourBlocked R h.apart h.two z nz no.2 h.off e (two e mem) (off e mem)
    (fun i inside => disjoint_left.mp (miss i) mem inside) eq

theorem singleTight {k l d e : ℕ} (holes : k+l ≤ 3) (inc : d+e ≤ 4)
    (x : 4 ≤ k+d) : l+e ≤ 3 := by omega
end EFL13M33Three.QuadNine.Fork
