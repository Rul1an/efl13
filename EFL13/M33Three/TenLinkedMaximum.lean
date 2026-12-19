module
public import EFL13.M33Three.TenUnlinked

@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry Finset

def OrderedHubs (Q : Family) (p q : Fin 13) : Prop :=
  p ≠ q ∧ (∃ T ∈ tri Q, p ∈ T ∧ q ∈ T) ∧ 2 < degree Q q ∧ degree Q q ≤ degree Q p

/-- Choose the lexicographically largest ordered pair of high degrees on a common triple. -/
theorem maximal_link {Q : Family} (linked : Linked Q 2) (cap : ∀ p, degree Q p ≤ 5) :
    ∃ a b : Fin 13, OrderedHubs Q a b ∧
    ∀ x y, OrderedHubs Q x y →
      degree Q x < degree Q a ∨ (degree Q x=degree Q a ∧ degree Q y ≤ degree Q b) := by
  classical
  let S := (univ : Finset (Fin 13 × Fin 13)).filter (fun u => OrderedHubs Q u.1 u.2)
  have ex : S.Nonempty := by
    obtain ⟨T,ht,p,pt,q,qt,ne,hp,hq⟩ := linked
    rcases le_total (degree Q q) (degree Q p) with h|h
    · exact ⟨(p,q),mem_filter.mpr ⟨mem_univ _,ne,⟨T,ht,pt,qt⟩,hq,h⟩⟩
    · exact ⟨(q,p),mem_filter.mpr ⟨mem_univ _,ne.symm,⟨T,ht,qt,pt⟩,hp,h⟩⟩
  let w (u : Fin 13 × Fin 13) := 6*degree Q u.1+degree Q u.2
  obtain ⟨⟨a,b⟩,h,best⟩ := exists_max_image S w ex
  refine ⟨a,b,(mem_filter.mp h).2,?_⟩
  intro x y xy
  have cmp := best (x,y) (mem_filter.mpr ⟨mem_univ _,xy⟩)
  change 6*degree Q x+degree Q y ≤ 6*degree Q a+degree Q b at cmp
  have := cap b
  omega
end EFL13M33Three.Outside
