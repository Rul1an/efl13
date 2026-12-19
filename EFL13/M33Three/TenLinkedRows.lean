module
public import EFL13.M33Three.TenTwoClosed
public import EFL13.M33Three.TenLinkedSplit

@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry EFL13Completion Finset

def linkedDegrees : List (Nat × Nat) := [(5,5),(5,4),(5,3),(4,4),(4,3),(3,3)]

/-- These six linked degree classes suffice for arbitrary physical ten-triple input. -/
theorem ten_from_linked_degrees {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (remaining : ∀ a b, OrderedHubs Q a b →
      (degree Q a,degree Q b) ∈ linkedDegrees →
      (∀ x y, OrderedHubs Q x y →
        degree Q x < degree Q a ∨ (degree Q x = degree Q a ∧ degree Q y ≤ degree Q b)) →
      Colorable Q) : Colorable Q := by
  by_cases link : Linked Q 2
  · apply SixTripleStar.ten_from_at_most_five lin sz cap t
    intro low
    obtain ⟨a,b,hub,best⟩ := maximal_link link low
    apply remaining a b hub _ best
    have le := hub.2.2.2
    have hi := hub.2.2.1
    have top := low a
    simp only [linkedDegrees,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    omega
  · exact EFL13M33Three.TenTwoGrowth.ten_unlinked_colourable lin t sz cap link
end EFL13M33Three.Outside
