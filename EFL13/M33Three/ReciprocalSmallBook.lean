module
public import EFL13.M33Three.ColourFamily
public import EFL13.M33Three.OutsideIncidence
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook
open EFL13Geometry EFL13Completion EFLMask EFLFastCheck Finset
set_option maxHeartbeats 4800000
abbrev Case := List ℕ × List (List ℕ)
def pairs : List ℕ := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96, 129, 130, 132, 136, 144, 160, 192, 257, 258, 260, 264, 272, 288, 320, 384, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1032, 1040, 1056, 1088, 1152, 1280, 1536, 2049, 2050, 2052, 2056, 2064, 2080, 2112, 2176, 2304, 2560, 3072, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 4224, 4352, 4608, 5120, 6144]
theorem allPairs (L : Line) (two : L.card = 2) : mask L ∈ pairs := by
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp two
  have check : ∀ i j : Fin 13, i ≠ j → 2^i.val + 2^j.val ∈ pairs := by decide +kernel
  simpa [mask,ne] using check x y ne
def active (triples : List ℕ) := triples ++ pairs.filter (fun y => triples.all (fun x => fkeep x y))
def ok (r : Case) := leafOK (active r.1) r.2
def Fits (Q : Family) (r : Case) : Prop :=
  ∃ σ : Fin 13 ↪ Fin 13, (tri Q).image (fun T => mask (T.map σ)) = r.1.toFinset

theorem paint {Q : Family} (lin : EFL13Geometry.Linear Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 3) {r : Case}
    (fit : Fits Q r) (checked : ok r = true) : Colorable Q := by
  obtain ⟨σ,eq⟩ := fit
  let R := Q.image (fun M => M.map σ)
  have linR : EFL13Geometry.Linear R := by
    intro M m N n ne
    obtain ⟨A,u,rfl⟩ := mem_image.mp m
    obtain ⟨B,v,rfl⟩ := mem_image.mp n
    rw [← map_inter,card_map]
    exact lin A u B v (by rintro rfl;exact ne rfl)
  have code := encoded_linear linR
  have cov (i) (mi : encoded R i) : i ∈ active r.1 := by
    obtain ⟨M,m,rfl⟩ := mi
    obtain ⟨A,u,rfl⟩ := mem_image.mp m
    apply List.mem_append.mpr
    by_cases three : A.card = 3
    · left
      apply List.mem_toFinset.mp
      rw [← eq]
      exact mem_image_of_mem _ (mem_filter.mpr ⟨u,three⟩)
    right
    have := cap A u
    have := sz A u
    have two : (A.map σ).card = 2 := by rw [card_map];omega
    refine List.mem_filter.mpr ⟨allPairs _ two,List.all_eq_true.mpr ?_⟩
    intro x h
    have m := List.mem_toFinset.mpr h
    rw [← eq] at m
    obtain ⟨B,v,rfl⟩ := mem_image.mp m
    have ne : mask (B.map σ) ≠ mask (A.map σ) :=
      fun he => three ((map_injective σ (mask_injective he) : B = A) ▸ (mem_filter.mp v).2)
    unfold fkeep
    by_contra bad
    simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,not_or,not_le] at bad
    obtain ⟨⟨_,bits⟩,small⟩ := bad
    have ov := two_of_bits (x := mask (A.map σ)) (y := mask (B.map σ)) small
      (by rw [Nat.and_comm (mask (A.map σ)) (mask (B.map σ))];exact bits)
    rw [overlap_comm] at ov
    have := code _ _ ⟨_,mem_image_of_mem _ (mem_filter.mp v).1,rfl⟩
      ⟨_,mem_image_of_mem _ u,rfl⟩ ne
    omega
  obtain ⟨c,proper⟩ := EFLMask.pullback (leaf_sound code cov checked)
  refine ⟨fun M => c (M.val.map σ),?_⟩
  intro M N ne hit
  apply proper _ (mem_image_of_mem _ M.property) _ (mem_image_of_mem _ N.property)
  · exact fun h => ne (Subtype.ext (map_injective σ h))
  rw [← map_inter]
  obtain ⟨x,xm,xn⟩ := hit
  exact ⟨σ x,mem_map.mpr ⟨x,mem_inter.mpr ⟨xm,xn⟩,rfl⟩⟩
end EFL13M33Three.Outside.SmallBook
