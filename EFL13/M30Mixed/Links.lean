module
public import EFL13.M30Mixed.Move
@[expose] public section

namespace EFLM30Mixed
open Finset EFL13Geometry EFLRestColours EFLM29Three.Move

structure Link where
  src : Nat
  dst : Nat
  direct : Nat
  inverse : Nat

def Link.valid (es : List Nat) (q : Nat) (targets : List Nat) (r : Link) :=
  targets.contains r.dst && (r.src == r.dst ||
  (invOK r.direct r.inverse && decide (((es ++ [q,r.src]).map (rename r.direct)).toFinset =
    (es ++ [q,r.dst]).toFinset)))

theorem links_sound (es : List Nat) (q : Nat) (targets : List Nat) (rs : List Link)
    (painted : ∀ f ∈ targets, Sol (es ++ [q,f])) (ok : rs.all (Link.valid es q targets) = true) :
    ∀ f ∈ rs.map Link.src, Sol (es ++ [q,f]) := by
  intro f h
  obtain ⟨r,inList,rfl⟩ := List.mem_map.mp h
  obtain ⟨dst,way⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok r inList)
  have col := painted r.dst (List.contains_iff_mem.mp dst)
  rcases Bool.or_eq_true_iff.mp way with same | relabel
  · rw [beq_iff_eq.mp same]
    exact col
  · obtain ⟨inv,h⟩ := Bool.and_eq_true_iff.mp relabel
    exact transfer inv (of_decide_eq_true h) col

end EFLM30Mixed
