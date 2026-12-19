module
public import EFL13.M33Three.Quad99Cover
public import StarSignature
@[expose] public section
namespace EFLTwoQuadTypes.Actual
open EFL13Geometry EFL13Completion EFL13M33Stars EFL13RankSixCatalogue
open ClaudeM36 StarIso CodexTwoQuadClasses Finset

theorem cover_without_root_assumptions {Q : Family}
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 4)
    (lin : Linear Q) (cov : Covers Q) (c3 : count Q 3 = 16) (c4 : count Q 4 = 2) :
    ∃ C ⊆ Q, ∃ r, (r ∈ roots0 ∨ r ∈ roots1) ∧ ∃ σ : Equiv.Perm (Fin 13),
      C.image (fun L => L.map σ.toEmbedding) = decoded r :=
  covered sz cap lin cov c3 c4 StarSignature.first0 StarSignature.first1

theorem at_intersection {Q : Family} {A B : Line} {p : Fin 13} (lin : Linear Q)
    (hA : A ∈ Q) (hB : B ∈ Q) (ne : A ≠ B) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (pa : p ∉ A) (pb : p ∉ B) (degree : 4 ≤ tdeg Q p) :
    ∃ r ∈ roots1, ∃ σ : Equiv.Perm (Fin 13),
      (coreOf A B p (starOf Q p)).image (fun L => L.map σ.toEmbedding) = decoded r := by
  have cq := class_exact a b pa pb (lin A hA B hB ne)
  obtain ⟨r, hr, hs⟩ := root_intersecting lin hA hB a b pa pb meet degree
  have tr := StarSignature.first1 r hr
  obtain ⟨σ,hcol,hstar⟩ := conjugate (col := colOf A B p) (col' := colOf (line 15) (line 120) 7) (star_of lin) (MaskStars.stars1 r hr)
    (fun c => by rw [cq c,classes1 c,meet]) (by
      rw [types_eq lin hA hB a b,tr]
      exact congrArg mkM hs.symm)
  refine ⟨r,hr,σ,?_⟩
  exact (transport σ pa pb (by decide) (by decide) hcol hstar).trans (MaskStars.core1 r hr).symm

end EFLTwoQuadTypes.Actual
