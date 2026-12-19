module
public import EFL13.M33Three.TenLinked53Closed
public import EFL13.M33Three.TenLinked44Closed

@[expose] public section
namespace EFL13M33Three.TenLinkedGrowth
open EFL13Geometry EFL13Completion Outside

theorem ten_from_two_linked_classes {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    (others : ∀ a b, OrderedHubs Q a b →
      (degree Q a,degree Q b) ∈ ([(4,3),(3,3)] : List (Nat × Nat)) →
      ∀ s ∈ roots (degree Q a) (degree Q b), Frame Q a b s → Colorable Q) : Colorable Q := by
  refine ten_from_three_books lin t sz cap ?_ others
  intro d e h
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact books53
  · exact books44
end EFL13M33Three.TenLinkedGrowth
