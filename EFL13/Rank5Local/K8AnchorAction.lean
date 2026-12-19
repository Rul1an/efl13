module
public import EFL13.Rank5Local.K8Orbit
@[expose] public section

namespace EFLK8AnchorAction
open Finset LL EFLK8Rows EFLK8Rows.Encode EFLK8Transport EFLK8Packing

def point (s : Equiv.Perm (Fin 4)) (x : P) := if h : x.val < 4 then low (s ⟨x.val,h⟩) else x

@[simp] theorem active (s : Equiv.Perm (Fin 4)) (a : Fin 4) : point s (low a) = low (s a) := by
  simp [point,low,a.isLt]
@[simp] theorem unused (s : Equiv.Perm (Fin 4)) : point s 4 = 4 := by rfl
@[simp] theorem exterior (s : Equiv.Perm (Fin 4)) (x : Fin 8) : point s (outLabel x) = outLabel x := by
  have bound : ¬ (outLabel x).val < 4 := by change ¬5+x.val < 4; omega
  simp [point,bound]

namespace EflAux0356
theorem inverse (s : Equiv.Perm (Fin 4)) (x : P) : point s.symm (point s x) = x := by
  by_cases lt : x.val < 4
  · have eq : x = low ⟨x.val,lt⟩ := rfl
    conv_lhs => rw [eq,active,active,Equiv.symm_apply_apply]
    rfl
  · simp [point,lt]

end EflAux0356
open EflAux0356 (inverse)
def perm (s : Equiv.Perm (Fin 4)) : Equiv.Perm P where
  toFun := point s
  invFun := point s.symm
  left_inv := inverse s
  right_inv := inverse s.symm

private theorem fixed_axis (s : Equiv.Perm (Fin 4)) : fixed.map (perm s).toEmbedding = fixed := by
  unfold fixed
  rw [map_insert,map_eq_image,image_image]
  change insert (point s 4) (univ.image (fun a => point s (low a))) = _
  rw [unused]
  congr 1
  ext x
  simp only [mem_image,mem_univ,true_and,active]
  exact ⟨fun ⟨a,h⟩ => ⟨s a,h⟩,fun ⟨a,h⟩ => ⟨s.symm a,by simpa using h⟩⟩

private theorem fixed_block (s : Equiv.Perm (Fin 4)) (i : Idx) : (block i).map (perm s).toEmbedding = block i := by
  have large : ∀ (i : Idx) x, x ∈ block i → 4 ≤ x.val := by decide +kernel
  ext x
  constructor
  · rintro h
    obtain ⟨y,hy,rfl⟩ := mem_map.mp h
    change point s y ∈ block i
    simpa [point,not_lt.mpr (large i y hy)] using hy
  · intro hx
    apply mem_map.mpr
    exact ⟨x,hx,by change point s x = x; simp [point,not_lt.mpr (large i x hx)]⟩

def reorder (s : Equiv.Perm (Fin 4)) (ms : List Nat) := List.ofFn (fun a : Fin 4 => ms[(s a).val]?.getD 0)

private theorem row_mark (s : Equiv.Perm (Fin 4)) (a : Fin 4) (i : Idx) :
    mark (reorder s ms) a i ↔ mark ms (s a) i := by
  simp only [mark,owned,reorder,List.getElem?_ofFn,Fin.is_lt,↓reduceDIte,Option.getD_some]

/-- Pull a colour witness back through any permutation of the four occupied anchors. -/
theorem color_anchors (s : Equiv.Perm (Fin 4)) (len : ms.length = 4)
    (col : EFL13Completion.Colorable (family ms)) : EFL13Completion.Colorable (family (reorder s ms)) := by
  apply EFL13RankSixCatalogue.colorable_of_permFamily (perm s)
  apply EFL13Completion.restrict _ col
  intro M h
  obtain ⟨B,hb,rfl⟩ := mem_image.mp h
  apply (mem_family ms _).mpr
  rcases (mem_family _ B).mp hb with rfl | ⟨a,i,m,rfl⟩ | ⟨i,free,rfl⟩ | ⟨a,x,free,rfl⟩
  · exact .inl (fixed_axis s)
  · refine .inr (.inl ⟨s a,i,(row_mark s a i).mp m,?_⟩)
    rw [map_insert,fixed_block]; exact congrArg (fun y => insert y (block i)) (active s a)
  · refine .inr (.inr (.inl ⟨i,?_,fixed_block s i⟩))
    intro a m
    exact free (s.symm a) ((row_mark s _ i).mpr (by simpa using m))
  · by_cases lt : a.val < 4
    · let b : Fin 4 := ⟨a.val,lt⟩
      let c : Fin 5 := ⟨(s b).val,by have := (s b).isLt; omega⟩
      refine .inr (.inr (.inr ⟨c,x,fun i m => free i ((row_mark s b i).mpr m),?_⟩))
      rw [map_insert,map_singleton]
      change {point s (low b),point s (outLabel x)} = {low (s b),outLabel x}
      rw [active,exterior]
    · have eq : a = 4 := Fin.ext (by change a.val = 4; omega)
      subst a
      refine .inr (.inr (.inr ⟨4,x,?_,?_⟩))
      · intro i m
        simp [mark,owned,List.getElem?_eq_none (show ms.length ≤ (4:Nat) by omega)] at m
      · rw [map_insert,map_singleton]
        change {point s 4,point s (outLabel x)} = {(4:P),outLabel x}
        rw [unused,exterior]

end EFLK8AnchorAction
