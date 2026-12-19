module
public import EFL13.M36.HallRow
@[expose] public section

namespace EFLM36Star
open Finset EFL13Geometry EFL13M32Pairs EFLThreeFivesM25 LL EFLM34Overlap

def spoke (x y : Fin 13) : EFL13Geometry.Line := {x,y}
def rowFamily (x : Fin 13) (N : EFL13Geometry.Line) := N.image (spoke x)

theorem extend_row {F : Family} {c : EFL13Geometry.Line → Nat} (valid : Valid F c)
    {x : Fin 13} {N : EFL13Geometry.Line} (distinct : x ∉ N)
    (fresh : ∀ y ∈ N, spoke x y ∉ F) (d : N → Nat) (inj : Function.Injective d)
    (free : ∀ y : N, d y ∈ range 13 \ (atColors F c x ∪ atColors F c y.val)) :
    ∃ c', Valid (F ∪ rowFamily x N) c' ∧ ∀ L ∈ F, c' L = c L := by
  classical
  let c' (L : EFL13Geometry.Line) := if h : ∃ y : N, spoke x y.val = L then d h.choose else c L
  have old (L) (l : L ∈ F) : c' L = c L := by
    have ne : ¬ ∃ y : N, spoke x y.val = L := by
      rintro ⟨y,rfl⟩; exact fresh y y.property l
    exact dite_eq_right ne
  have assigned (y : N) : c' (spoke x y.val) = d y := by
    have yes : ∃ v : N, spoke x v.val = spoke x y.val := ⟨y,rfl⟩
    change dite _ _ _ = _
    rw [dite_eq_left yes]
    congr 1
    apply Subtype.ext
    have eq := yes.choose_spec
    have yy : (yes.choose : Fin 13) ∈ spoke x y.val  := by
      exact (congrArg (fun L : EFL13Geometry.Line => (yes.choose : Fin 13) ∈ L) eq).mp
        (mem_insert_of_mem (mem_singleton_self (yes.choose : Fin 13)))
    rcases mem_insert.mp yy with h | h
    · exact False.elim (distinct (h ▸ yes.choose.property))
    · exact mem_singleton.mp h
  have owner (L) (l : L ∈ rowFamily x N) : ∃ y : N, spoke x y.val = L := by
    obtain ⟨v,h,rfl⟩ := mem_image.mp l
    exact ⟨⟨v,h⟩,rfl⟩
  have compat (y : N) (L) (l : L ∈ F) (cross : (spoke x y.val ∩ L).Nonempty) : c L ≠ d y := by
    obtain ⟨z,zs,zl⟩ := cross.imp (fun _ hz => mem_inter.mp hz)
    intro eq
    apply (mem_sdiff.mp (free y)).2
    rcases mem_insert.mp zs with rfl | h
    · exact mem_union_left _ (mem_image.mpr ⟨L,mem_thru.mpr ⟨l,zl⟩,eq⟩)
    · obtain rfl := mem_singleton.mp h
      exact mem_union_right _ (mem_image.mpr ⟨L,mem_thru.mpr ⟨l,zl⟩,eq⟩)
  refine ⟨c',⟨?_,?_⟩,old⟩
  · intro L l
    rcases mem_union.mp l with l | l
    · rw [old L l]; exact valid.1 L l
    · obtain ⟨y,rfl⟩ := owner L l
      rw [assigned]; exact mem_range.mp (mem_sdiff.mp (free y)).1
  · intro L l M m ne hit
    rcases mem_union.mp l with a | b <;> rcases mem_union.mp m with f | q
    · rw [old L a,old M f];exact valid.2 L a M f ne hit
    · obtain ⟨y,rfl⟩ := owner _ q
      rw [old L a,assigned]; exact compat y _ a (by simpa only [inter_comm] using hit)
    · obtain ⟨y,rfl⟩ := owner _ b
      rw [assigned,old M f]; exact (compat y _ f hit).symm
    · obtain ⟨y,rfl⟩ := owner _ b
      obtain ⟨z,rfl⟩ := owner _ q
      rw [assigned,assigned]
      exact fun eq => ne (congrArg (fun v : N => spoke x v.val) (inj eq))
end EFLM36Star
