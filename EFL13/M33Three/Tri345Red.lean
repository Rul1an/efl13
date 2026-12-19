module
public import EFL13.M33Three.Tri345Pairs
public import EFL13.M33Three.FourRepairFinish
@[expose] public section
namespace EFL13M33Three.Tri345
open EFL13Geometry EFL13Completion Finset BKW NineSplit
open FourRepair Outside
variable {Q : Family} {T X Z : Line} {a b c x y z u v : Fin 13}

theorem avoids (Q : Family) (T : Line) (g : Line → Fin 13) (i : Fin 13)
    (xt : x ∉ T) : Disjoint ({x,partner Q T g x i} : Line) T := by
  unfold partner
  split
  · rename_i h
    obtain ⟨_,how⟩ := mem_filter.mp h.choose_spec.1
    refine how.resolve_left ?_
    have le := card_insert_le x ({h.choose} : Line)
    rw [card_singleton] at le
    omega
  simp [xt]

theorem reserve_pair {V U : Line} (six : U.card = 6) (four : V.card = 4)
    (xX : x ∈ X) (zZ : z ∈ Z) (smallX : X.card ≤ 2) (smallZ : Z.card ≤ 2)
    (out : x ∉ V ∨ z ∉ V) :
    ∃ u ∈ V, u ∉ X ∪ Z ∧ ∃ v ∈ U, v ∉ X ∪ Z ∧ v ≠ u := by
  have n := card_union_le X Z
  have miss : ¬ V ⊆ X ∪ Z := by
    intro inc
    have e := eq_of_subset_of_card_le inc (by omega)
    rw [e] at out
    exact out.elim (fun h => h (mem_union_left _ xX)) (fun h => h (mem_union_right _ zZ))
  obtain ⟨u,hu,nu⟩ := not_subset.mp miss
  have := card_insert_le u (X ∪ Z)
  obtain ⟨v,hv,nv⟩ := fresh (show (insert u (X ∪ Z)).card < U.card by omega)
  exact ⟨u,hu,nu,v,hv,fun h => nv (mem_insert_of_mem h),fun e => nv (mem_insert.mpr (.inl e))⟩

theorem red (bc : b ≠ c) (bt : b ∈ T) (ct : c ∈ T)
    (ut : u ∉ T) (vt : v ∉ T) (vu : v ≠ u) (nu : u ∉ X ∪ Z) (nv : v ∉ X ∪ Z)
    (dx : Disjoint X T) (dz : Disjoint Z T) (d : Disjoint X Z) :
    SeparateLines {X,Z,({b,u} : Line),({c,v} : Line)} := by
  have bX : b ∉ X := fun h => disjoint_left.mp dx h bt
  have cX : c ∉ X := fun h => disjoint_left.mp dx h ct
  have bZ : b ∉ Z := fun h => disjoint_left.mp dz h bt
  have cZ : c ∉ Z := fun h => disjoint_left.mp dz h ct
  have sep := disjoint_left.mp d
  intro L l M m ne
  simp only [mem_insert,mem_singleton] at l m
  rw [disjoint_left]
  intro w wl wm
  simp only [mem_union,not_or] at nu nv
  have avoid : w ∈ X → w ∉ Z := fun h => sep h
  have cv : c ≠ u := fun h => ut (h ▸ ct)
  have bu : b ≠ v := fun h => vt (h ▸ bt)
  grind
end EFL13M33Three.Tri345
