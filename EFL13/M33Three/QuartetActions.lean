module
public import EFL13.M33Three.QuartetLeastMatrix
@[expose] public section
namespace EFL13M33Three.Triangle.Packed.Least
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Finset

structure Action where
  word : Nat
  dest : Array Nat

def checked (core : List Nat) (xs : Array Nat) (r : Action) : Bool :=
  image r.word 8191 == 8191 &&
  core.all (fun m => core.contains (image r.word m)) &&
  (List.range xs.size).all (fun i =>
    decide (r.dest[i]! < xs.size) && image r.word xs[i]! == xs[r.dest[i]!]!)

def earlier (a b : Nat) (r : Action) : Bool :=
  let u := r.dest[a]!
  let v := r.dest[b]!
  decide (u<a ∨ v<a ∨ (u=a ∧ v<b) ∨ (v=a ∧ u<b))

theorem not_earlier {core : List Nat} {xs : Array Nat} {a b : Fin xs.size}
    {r : Action} (hr : checked core xs r=true) (first : First core xs a b) :
    earlier a b r=false := by
  simp only [checked,Bool.and_eq_true,beq_iff_eq] at hr
  obtain ⟨e,he⟩ := permutation_of_full r.word hr.1.1
  have fixC : permFamily e (decoded core)=decoded core := by
    apply eq_of_subset_of_card_le _ (card_image_of_injective _ (map_injective e.toEmbedding)).ge
    intro L hl
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hl
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    rw [he]
    exact mem_image_of_mem _ (List.mem_toFinset.mpr (List.contains_iff_mem.mp
      (List.all_eq_true.mp hr.1.2 m (List.mem_toFinset.mp hm))))
  have transfer (i : Fin xs.size) :
      r.dest[i.val]! < xs.size ∧ (pt xs i).map e.toEmbedding=pt xs r.dest[i.val]! := by
    have row := List.all_eq_true.mp hr.2 i.val (List.mem_range.mpr i.isLt)
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at row
    exact ⟨row.1,(he _).trans (congrArg line row.2)⟩
  have fixU : permFamily e (decoded xs.toList) ⊆ decoded xs.toList := by
    intro L hl
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hl
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hm)
    have h : i<xs.size := by simpa using hi
    have same : xs[i]! = m := by simpa [getElem!_pos xs i h] using eq
    rw [← same]
    obtain ⟨bound,et⟩ := transfer ⟨i,h⟩
    change (pt xs i).map e.toEmbedding ∈ _
    rw [et]
    refine mem_image_of_mem _ (List.mem_toFinset.mpr ?_)
    rw [getElem!_pos xs _ bound]
    exact Array.mem_toList_iff.mpr (Array.getElem_mem _)
  let u : Fin xs.size := ⟨_,(transfer a).1⟩
  let v : Fin xs.size := ⟨_,(transfer b).1⟩
  have mapped := move first.1 e fixC fixU (transfer a).2 (transfer b).2
  obtain ⟨au,bv⟩ := first.2 u v mapped
  obtain ⟨av,bu⟩ := first.2 v u (swap mapped)
  simp only [earlier,decide_eq_false_iff_not]
  change ¬ (u.val<a.val ∨ v.val<a.val ∨ (u.val=a.val ∧ v.val<b.val) ∨ (v.val=a.val ∧ u.val<b.val))
  omega

end EFL13M33Three.Triangle.Packed.Least
