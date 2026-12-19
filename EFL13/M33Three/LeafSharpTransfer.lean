module
public import EFL13.M33Three.LeafSharpStock
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}

structure Transfer (Q : Family) (p : P) (L : Line) (H R : Family) : Prop where
  centre : d R p ≤ 6
  left : ∀ x, x ≠ p → d R x + (if x ∈ L then 1 else 0) = d (pairs Q) x
  right : ∀ x, x ≠ p → d H x = degree Q x + (if x ∈ L then 1 else 0)

theorem spokeDegree (ne : q ≠ p) :
    d (spokes p L) q = if q ∈ L then 1 else 0 := by
  have eq : atPt (spokes p L) q = if q ∈ L then {({p,q} : Line)} else ∅ := by
    ext T
    constructor
    · intro h
      obtain ⟨m,hit⟩ := mem_filter.mp h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp m
      have e : q = z := mem_singleton.mp ((mem_insert.mp hit).resolve_left ne)
      subst z
      simp [hz]
    intro h
    split at h
    · rename_i hq
      rw [mem_singleton.mp h]
      exact mem_filter.mpr ⟨mem_image.mpr ⟨q,hq,rfl⟩,by simp⟩
    simp at h
  unfold d
  rw [eq]
  split <;> simp

theorem transfer (lin : Linear Q) (one : degree Q p = 1) (out : p ∉ L)
    (s : Plate Q L) (edges : spokes p L ⊆ pairs Q) :
    Transfer Q p L (tri Q ∪ spokes p L) (pairs Q \ spokes p L) := by
  have left (x : P) :
      d (pairs Q \ spokes p L) x + d (spokes p L) x = d (pairs Q) x := by
    have sub : atPt (spokes p L) x ⊆ atPt (pairs Q) x := filter_subset_filter _ edges
    have eq : atPt (pairs Q \ spokes p L) x = atPt (pairs Q) x \ atPt (spokes p L) x := by
      ext T
      simp only [atPt,mem_filter,mem_sdiff]
      tauto
    unfold d
    rw [eq,card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)]
  constructor
  · have eq : atPt (spokes p L) p = spokes p L := by
      apply filter_true_of_mem
      intro T h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      simp
    have n : d (spokes p L) p = 4 := by
      rw [d,eq,spokes,card_image_iff.mpr _,s.size]
      intro x hx y _ h
      change ({p,x} : Line) = {p,y} at h
      have m : x ∈ ({p,y} : Line) := h ▸ (show x ∈ ({p,x} : Line) by simp)
      exact mem_singleton.mp ((mem_insert.mp m).resolve_left (fun e => out (e ▸ hx)))
    have := left p
    have bound : d (pairs Q) p ≤ 13 - (2 * degree Q p + 1) := pairs_bound lin p (by omega)
    omega
  · intro x ne
    rw [← spokeDegree (L:=L) ne]
    exact left x
  intro x ne
  have dis : Disjoint (atPt (tri Q) x) (atPt (spokes p L) x) := by
    apply disjoint_left.mpr
    intro T ht hu
    have := (mem_filter.mp (mem_filter.mp ht).1).2
    have := (mem_filter.mp (edges (mem_filter.mp hu).1)).2
    omega
  rw [← spokeDegree (L:=L) ne]
  unfold d atPt
  rw [filter_union]
  exact card_union_of_disjoint dis

end Sharp
end EFL13M33Three.Outside.Regular.Leaf
