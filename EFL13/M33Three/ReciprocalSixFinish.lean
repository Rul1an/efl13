module
public import EFL13.M33Three.ReciprocalSixBit
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook.Six
open EFL13Geometry EFL13Completion EFLMask Finset
variable {Q : Family}
set_option maxHeartbeats 6400000

theorem doubleListed {σ : Equiv.Perm Pt} (al : Aligned Q σ) (i : Low) (T : Line)
    (ht : T ∈ double Q) (m : localPt σ i ∈ T) : mapped σ T ∈ doubles i := by
  obtain ⟨a,b,ab,e⟩ := card_eq_two.mp (mem_filter.mp ht).2
  have ha := mem_inter.mp (show a ∈ upper18 Q ∩ T by rw [e];simp)
  have hb := mem_inter.mp (show b ∈ upper18 Q ∩ T by rw [e];simp)
  have l := mem_compl.mp (isLow al i)
  have na : localPt σ i ≠ a := fun eq => l (eq.symm ▸ ha.1)
  have nb : localPt σ i ≠ b := fun eq => l (eq.symm ▸ hb.1)
  have eq : T = {localPt σ i,a,b} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (insert_subset m (insert_subset ha.2 (singleton_subset_iff.mpr hb.2)))
    simp [na,nb,ab,(mem_filter.mp (mem_filter.mp ht).1).2]
  have key : ∀ x y : Pt, x.val < 6 → y.val < 6 → x ≠ y →
      2^x.val + 2^y.val ∈ highPairs := by decide +kernel
  refine List.mem_map.mpr ⟨_,key (σ a) (σ b) ((al a).mp ha.1) ((al b).mp hb.1)
    (σ.injective.ne ab),?_⟩
  rw [eq]
  simp [mapped,mask,na,nb,ab,labelPt]

theorem ready (lin : EFL13Geometry.Linear Q) (low : ∀ x ∈ (upper18 Q)ᶜ, degree Q x = 3)
    (shape : ∀ T ∈ tri Q, (upper18 Q ∩ T).card ∈ ({1,2} : Finset ℕ))
    (σ : Equiv.Perm Pt) (al : Aligned Q σ) (b : List ℕ)
    (base : (single Q).image (mapped σ) = b.toFinset) : Ready (Seven.Raw Q σ.toEmbedding) b := by
  refine ⟨?_,keep lin σ,rowCount al low,?_⟩
  · intro x hx
    have m := List.mem_toFinset.mpr hx
    rw [← base] at m
    obtain ⟨T,ht,rfl⟩ := mem_image.mp m
    exact mem_image_of_mem _ (mem_filter.mp ht).1
  intro i x hx
  obtain ⟨m,e⟩ := mem_filter.mp hx
  obtain ⟨T,ht,rfl⟩ := mem_image.mp m
  have s := shape T ht
  simp only [mem_insert,mem_singleton] at s
  apply List.mem_append.mpr
  rcases s with one|two
  · left
    refine List.mem_filter.mpr ⟨List.mem_toFinset.mp ?_,e⟩
    rw [← base]
    exact mem_image.mpr ⟨T,mem_filter.mpr ⟨ht,one⟩,rfl⟩
  right
  exact doubleListed al i T (mem_filter.mpr ⟨ht,two⟩) ((bit σ i T).mp e)

theorem finish (checked : AllPlans) (lin : EFL13Geometry.Linear Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 18)
    (low : ∀ x ∈ (upper18 Q)ᶜ, degree Q x = 3) (size : (upper18 Q).card = 6)
    (shape : ∀ T ∈ tri Q, (upper18 Q ∩ T).card ∈ ({1,2} : Finset ℕ))
    (n : (double Q).card = 15) : Colorable Q := by
  obtain ⟨r⟩ := specials lin size n (split t shape n)
  obtain ⟨σ,p,m,al,base⟩ := normalize r size
  exact close checked lin sz cap t σ.toEmbedding m (ready lin low shape σ al _ base)
end EFL13M33Three.Outside.SmallBook.Six
