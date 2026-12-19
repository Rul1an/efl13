module
public import EFL13.M33Three.QuadNineFieldClique
public import EFL13.M33Three.QuadNineNormal
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13Geometry (Family)
open EFLOuter (mask mask_injective gen)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem Order4.normal4410 {F : Family} {L : Line} (T : Order4 F L) (S : Quad F L)
    (form : T.form = (4,4,1,0)) :
    ∃ t ∈ duo8, ∃ σ : Point ↪ Point, (outside L).map σ = firstNine ∧
      reprOf (T.R 0) σ t.1 ∧ reprOf (T.R 1) σ t.2 ∧
      ∃ x ∈ gen (t.1 ++ t.2) 9 2 511, reprOf (T.R 2) σ [x] ∧ T.R 3 = ∅ := by
  simp only [Order4.form,Prod.mk.injEq] at form
  obtain ⟨t,mt,σ,lab,a,b⟩ := normalPair S.nine (T.edge S 0) (T.edge S 1)
    form.1 form.2.1 (T.apart S (by decide))
  obtain ⟨e,he⟩ := card_eq_one.mp form.2.2.1
  have me : e ∈ T.R 2 := he.symm ▸ mem_singleton_self e
  have fresh (i : Fin 4) (ne : i ≠ 2) (r : Rep) (hr : reprOf (T.R i) σ r) :
      mask (e.map σ) ∉ r := by
    intro m
    have hit := List.mem_toFinset.mpr m
    rw [← hr] at hit
    obtain ⟨f,hf,eq⟩ := mem_image.mp hit
    have same : f = e := map_injective σ (mask_injective eq)
    exact disjoint_left.mp (T.apart S ne) (same ▸ hf) me
  refine ⟨t,mt,σ,lab,a,b,mask (e.map σ),?_,?_,card_eq_zero.mp form.2.2.2⟩
  · have table : duo8.all (fun d => gen (d.1 ++ d.2) 9 2 511 ==
        (gen [] 9 2 511).filter (fun x => !(d.1 ++ d.2).contains x)) = true := by
      decide +kernel
    rw [beq_iff_eq.mp (List.all_eq_true.mp table t mt)]
    refine List.mem_filter.mpr ⟨nine_gen ((T.edge S 2).size e me)
      ((T.edge S 2).inside e me) (by rw [lab,firstMask]),?_⟩
    simp only [Bool.not_eq_true',Bool.eq_false_iff]
    intro hm
    exact (List.mem_append.mp (List.contains_iff_mem.mp hm)).elim
      (fresh 0 (by decide) _ a) (fresh 1 (by decide) _ b)
  · simp [reprOf,he]

end EFL13M33Three.QuadNine
