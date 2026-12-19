module
public import EFL13.M33Three.StarGeometry
public import EFL13.M33Three.Normalize
@[expose] public section

namespace EFL13M33Three
open EFL13Geometry Finset

/-- Starting at a real space with three quads, a single point permutation takes the
entire rank-four part onto the anchor triple of one archived pivot model. -/
theorem normalize_family {Q : Family} (lin : Linear Q) (h : count Q 4 = 3) :
    ∃ (r : Fin 5) (e : Equiv.Perm (Fin 13)),
      (Q.filter (fun L => L.card = 4)).image (fun L => L.map e.toEmbedding) =
        {rep r 0, rep r 1, rep r 2} := by
  obtain ⟨A,B,C,ab,ac,bc,eq⟩ := card_eq_three.mp h
  have ha : A ∈ Q.filter (fun L => L.card = 4) := by rw [eq]; simp
  have hb : B ∈ Q.filter (fun L => L.card = 4) := by rw [eq]; simp
  have hc : C ∈ Q.filter (fun L => L.card = 4) := by rw [eq]; simp
  obtain ⟨a,sa⟩ := mem_filter.mp ha
  obtain ⟨b,sb⟩ := mem_filter.mp hb
  obtain ⟨c,sc⟩ := mem_filter.mp hc
  obtain ⟨r,e,he⟩ := normalize A B C sa sb sc (lin A a B b ab) (lin A a C c ac) (lin B b C c bc)
  refine ⟨r,e,?_⟩
  simpa only [eq,image_insert,image_singleton] using he

end EFL13M33Three
