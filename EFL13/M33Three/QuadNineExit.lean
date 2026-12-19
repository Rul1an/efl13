module
public import EFL13.M33Three.QuadNineStages
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFL13Geometry EFL13Completion

private theorem recover (M : Line) : EFLMask.decode 13 (EFLOuter.mask M) = M := by
  ext x
  simp only [EFLMask.decode,mem_filter,mem_univ,true_and,EFLOuter.bit_mask]

theorem realize {D : Family} {τ : P ↪ P} {r : Rep}
    (h : reprOf D τ r) (M : Line) : M ∈ base r ↔ ∃ L ∈ D, L.map τ = M := by
  unfold reprOf at h
  constructor
  · intro hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    have m : i ∈ r.toFinset := List.mem_toFinset.mpr hi
    rw [← h] at m
    obtain ⟨L,hl,rfl⟩ := mem_image.mp m
    exact ⟨L,hl,(recover _).symm⟩
  · rintro ⟨L,hl,rfl⟩
    have m := mem_image_of_mem (fun N => EFLOuter.mask (N.map τ)) hl
    rw [h] at m
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.mem_toFinset.mp m,recover _⟩)

theorem terminal {r : Rep} (colour : Colorable (completion (base r))) : Ready [] r := by
  intro Q D x y τ sz lin sub rep _ _ due
  have avail (M) (m : M ∈ Q) : M.map τ ∈ completion (base r) := by
    by_cases h : M ∈ D
    · exact subset_completion _ ((realize rep _).mpr ⟨M,h,rfl⟩)
    have size : M.card = 2 := by
      have low := sz M m
      have high : ¬3 ≤ M.card := by
        intro big
        have pos : 0 < ((Q \ D).filter (fun N => 3 ≤ N.card)).card := card_pos.mpr
          ⟨M,mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,h⟩,big⟩⟩
        have le := due.length
        simp only [List.length_nil] at le
        omega
      omega
    apply mem_union_right
    apply mem_missing.mpr
    refine ⟨by rw [card_map,size],?_⟩
    intro N n inside
    obtain ⟨L,l,rfl⟩ := (realize rep _).mp n
    have above : M ⊆ M ∩ L := fun _ hz =>
      mem_inter.mpr ⟨hz,(mem_map' τ).mp (inside (mem_map_of_mem τ hz))⟩
    have lt := lin M m L (sub l) (fun e => h (e.symm ▸ l))
    have := card_le_card above
    omega
  obtain ⟨c,ok⟩ := colour
  let send (M : ↥Q) : ↥(completion (base r)) := ⟨M.val.map τ,avail M.val M.property⟩
  refine ⟨fun M => c (send M),?_⟩
  rintro M N ne ⟨w,hm,hn⟩
  exact ok (send M) (send N)
    (fun e => ne (Subtype.ext (map_injective τ (congrArg Subtype.val e))))
    ⟨τ w,mem_map_of_mem τ hm,mem_map_of_mem τ hn⟩

end EFL13M33Three.QuadNine
