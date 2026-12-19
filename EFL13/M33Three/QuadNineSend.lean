module
public import EFL13.M33Three.QuadNineBand
public import EFL13.M33Three.QuadNineSelect
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
theorem Quad.dispatch (S : Quad F L)
    (lab : Set.InjOn p (↑(outside L) : Set Point))
    (protect : ∀ e : Line, e ⊆ hidden F L → e.card = 2 → middle p e ≠ u)
    (H : Line → Fin 4) :
    ∃ R, PartialRows F L (combined F L p u H) R ∧
      ∀ x ∈ wants F L, ∃ a, (a,x) ∈ E F L ∧ marked R (a,x) := by
  obtain ⟨f,inj,hf⟩ := S.select lab protect
  obtain ⟨a,ok,diff⟩ := S.assign lab (wants F L) f inj (by
    intro x h
    obtain ⟨i,j,k,l,_⟩ := hf x h
    exact ⟨i,j,k,l⟩)
  let b (x : Point) := middle p (f x)
  let R (i : Point) := ((wants F L).filter (fun x => a x = i)).image (fun x => (x,b x))
  have read {i : Point} {z : Cell} (m : z ∈ R i) :
      z.1 ∈ wants F L ∧ a z.1 = i ∧ b z.1 = z.2 := by
    obtain ⟨x,h,rfl⟩ := mem_image.mp m
    exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2,rfl⟩
  have Eok (x) (h : x ∈ wants F L) : (a x,x) ∈ E F L := by
    have d := (hf x h).1
    exact S.spoke (mem_sdiff.mp (ok x h)).1 (mem_filter.mp d).1 (hidden_off d)
  refine ⟨R,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i hi z m
    obtain ⟨x,h,rfl⟩ := mem_image.mp m
    obtain ⟨hx,rfl⟩ := mem_filter.mp h
    obtain ⟨_,xe,_,two,spare,M,hm,sub⟩ := hf x hx
    refine ⟨Eok x hx,?_⟩
    intro hit
    rcases mem_union.mp hit with left|right
    · obtain ⟨N,n,eq⟩ := mem_image.mp left
      obtain ⟨hn,xn⟩ := mem_thru.mp n
      unfold combined at eq
      split at eq
      · exact (by decide +kernel : ∀ i j, high i ≠ low j) _ _ eq
      · have same := low_inj eq
        change _ = middle p (f x) at same
        by_cases nl : N = L
        · simp only [nl,↓reduceIte] at same
          exact spare same.symm
        · simp only [nl,↓reduceIte] at same
          exact (mem_sdiff.mp (ok x hx)).2 (mem_filter.mpr
            ⟨hi,mem_image.mpr ⟨N \ L,hitAnchor hn nl hi xn,same⟩⟩)
    · exact S.missing lab xe two hm sub right
  · intro i _ z m w n eq
    exact Prod.ext eq ((read m).2.2.symm.trans ((congrArg b eq).trans (read n).2.2))
  · intro i _ z m w n eq
    apply Prod.ext _ eq
    exact diff _ (read m).1 _ (read n).1 ((read m).2.1.trans (read n).2.1.symm)
      ((read m).2.2.trans (eq.trans (read n).2.2.symm))
  · intro i _ j _ z m n
    exact (read m).2.1.symm.trans (read n).2.1
  · intro x hx
    exact ⟨a x,Eok x hx,b x,mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩,rfl⟩⟩
end EFL13M33Three.QuadNine
