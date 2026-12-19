module
public import EFL13.M33Three.ReciprocalSixNorm
public import EFL13.M33Three.ReciprocalSixWalk
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook.Six
open EFL13Geometry EFL13Completion EFLMask Finset
variable {Q : Family}
set_option maxHeartbeats 6400000

open EFLFastCheck
def localPt (σ : Equiv.Perm Pt) (i : Low) := σ.symm ⟨6+i.val,by omega⟩
theorem labelPt (σ : Equiv.Perm Pt) (i : Low) :
    (σ (localPt σ i)).val = 6+i.val := by simp [localPt]
theorem isLow {σ : Equiv.Perm Pt} (al : Aligned Q σ) (i : Low) :
    localPt σ i ∈ (upper18 Q)ᶜ := by
  rw [mem_compl,al,labelPt];omega

theorem bit (σ : Equiv.Perm Pt) (i : Low) (T : Line) :
    (mapped σ T).testBit (6+i.val) = true ↔ localPt σ i ∈ T := by
  rw [mapped,testBit_mask]
  constructor
  · intro h
    obtain ⟨y,hy,e⟩ := mem_map.mp h
    obtain ⟨x,m,rfl⟩ := mem_map.mp hy
    have eq : x = localPt σ i := σ.injective (Fin.ext
      ((show (σ x).val = 6+i.val from e).trans (labelPt σ i).symm))
    exact eq ▸ m
  intro h
  exact mem_map.mpr ⟨_,mem_map.mpr ⟨_,h,rfl⟩,labelPt σ i⟩

theorem rowCount {σ : Equiv.Perm Pt} (al : Aligned Q σ)
    (low : ∀ x ∈ (upper18 Q)ᶜ, degree Q x = 3) (i : Low) :
    (Through (Seven.Raw Q σ.toEmbedding) i).card = 3 := by
  have eq : Through (Seven.Raw Q σ.toEmbedding) i =
      ((tri Q).filter (localPt σ i ∈ ·)).image (mapped σ) := by
    ext x
    constructor
    · intro h
      obtain ⟨m,e⟩ := mem_filter.mp h
      obtain ⟨T,mt,rfl⟩ := mem_image.mp m
      exact mem_image.mpr ⟨T,mem_filter.mpr ⟨mt,(bit σ i T).mp e⟩,rfl⟩
    intro h
    obtain ⟨T,m,rfl⟩ := mem_image.mp h
    obtain ⟨mt,e⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mem_image_of_mem _ mt,(bit σ i T).mpr e⟩
  have inj : Function.Injective (mapped σ) :=
    fun _ _ e => map_injective σ.toEmbedding (mask_injective e)
  rw [eq,card_image_of_injective _ inj]
  exact low _ (isLow al i)

theorem keep (lin : EFL13Geometry.Linear Q) (σ : Equiv.Perm Pt)
    (x) (hx : x ∈ Seven.Raw Q σ.toEmbedding) (y) (hy : y ∈ Seven.Raw Q σ.toEmbedding) :
    fkeep x y = true := by
  obtain ⟨A,u,rfl⟩ := mem_image.mp hx
  obtain ⟨B,v,rfl⟩ := mem_image.mp hy
  by_cases same : A = B
  · simp [fkeep,same]
  unfold fkeep
  by_contra bad
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,not_or,not_le] at bad
  obtain ⟨⟨_,bits⟩,small⟩ := bad
  have ov := two_of_bits (x := mask (B.map σ.toEmbedding)) (y := mask (A.map σ.toEmbedding))
    small (by rw [Nat.and_comm (mask (B.map σ.toEmbedding))];exact bits)
  rw [overlap_mask,← map_inter,card_map] at ov
  have := lin B (mem_filter.mp v).1 A (mem_filter.mp u).1 (Ne.symm same)
  omega
end EFL13M33Three.Outside.SmallBook.Six
