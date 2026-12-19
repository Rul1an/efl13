module
public import EFL13.M33Three.QuadSixCycleGraphBook
@[expose] public section

namespace EFL13M33Three.SixCycles.GraphBook
open EFL13M33Stars Finset

def vertices (bits : Nat) : Finset (Fin 6) := univ.filter (fun x => bits.testBit x.val)

private theorem full_bit_six (x : Nat) : (63 : Nat).testBit x = true ↔ x < 6 := by
  change (2^6-1 : Nat).testBit x = true ↔ _
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

private theorem six_perm {w : Nat} (full : image w 63 = 63) :
    ∃ σ : Equiv.Perm (Fin 6), ∀ x, (σ x).val = targetPoint w x.val := by
  have bounded (x : Fin 6) : targetPoint w x.val < 6 := by
    apply (full_bit_six _).mp
    rw [← full]
    exact (bit_image _ _ _).mpr ⟨x,by omega,(full_bit_six _).mpr x.isLt,rfl⟩
  let f (x : Fin 6) : Fin 6 := ⟨_,bounded x⟩
  have onto : Function.Surjective f := by
    intro y
    have h := (full_bit_six _).mpr y.isLt
    rw [← full] at h
    obtain ⟨x,_,hx,eq⟩ := (bit_image _ _ _).mp h
    exact ⟨⟨x,(full_bit_six _).mp hx⟩,Fin.ext eq⟩
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr onto,onto⟩,fun _ => rfl⟩

private theorem edge_small {m e : Nat} (he : e ∈ edges m) {x : Nat} (hx : e.testBit x = true) : x < 6 := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
  have hp := List.mem_of_mem_filter ht
  have pair : t.1 ∈ pairs := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)
  obtain ⟨a,ha,ys⟩ := List.mem_flatMap.mp pair
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp ys
  have bounds := And.intro (List.mem_range.mp ha) (List.mem_range.mp (List.mem_of_mem_filter hb))
  rw [← eq] at hx
  simp [mask,Nat.shiftLeft_eq,Nat.testBit_two_pow] at hx
  omega

def graph (m : Nat) := (edges m).toFinset.image vertices

/-- A witness in the finite graph book acts by a genuine permutation on the exterior points. -/
theorem graph_permutation {m : Nat} (small : m < 32768) (v : valid m = true) :
    ∃ t ∈ normal, ∃ σ : Equiv.Perm (Fin 6),
      (graph m).image (fun E => E.map σ.toEmbedding) = graph t := by
  obtain ⟨t,ht,w,hw⟩ := normalize small v
  obtain ⟨h,back⟩ := Bool.and_eq_true_iff.mp hw
  obtain ⟨full,fwd⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨σ,hs⟩ := six_perm (beq_iff_eq.mp full)
  have transport (a : Nat) (ha : a ∈ edges m) :
      (vertices a).map σ.toEmbedding = vertices (image w a) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
      exact mem_filter.mpr ⟨mem_univ _,(bit_image _ _ _).mpr
        ⟨x,by omega,(mem_filter.mp hx).2,(hs x).symm⟩⟩
    · intro hz
      obtain ⟨x,_,hx,eq⟩ := (bit_image _ _ _).mp (mem_filter.mp hz).2
      let i : Fin 6 := ⟨x,edge_small ha hx⟩
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,Fin.ext ((hs i).trans eq)⟩
  refine ⟨t,ht,σ,?_⟩
  ext E
  constructor
  · intro hE
    obtain ⟨F,hF,rfl⟩ := mem_image.mp hE
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hF
    have hmem := List.mem_toFinset.mp ha
    have hb := List.contains_iff_mem.mp (List.all_eq_true.mp fwd _ (List.mem_map.mpr ⟨a,hmem,rfl⟩))
    exact mem_image.mpr ⟨_,List.mem_toFinset.mpr hb,(transport a hmem).symm⟩
  · intro hE
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hE
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp
      (List.all_eq_true.mp back b (List.mem_toFinset.mp hb)))
    exact mem_image.mpr ⟨_,mem_image.mpr ⟨a,List.mem_toFinset.mpr ha,rfl⟩,transport a ha⟩

end EFL13M33Three.SixCycles.GraphBook
