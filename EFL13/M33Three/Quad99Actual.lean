module
public import EFL13.M33Three.Quad99MaskBridge
public import ClassSizes
@[expose] public section
namespace EFLTwoQuadTypes.Actual
open EFL13Geometry EFL13M33Stars EFL13RankSixCatalogue ClaudeM36 StarIso CodexTwoQuadClasses Finset

/-- Two remaining equalities about each stored list of masks. -/
def rootEqualities (a b : Nat) (v : Fin 13) (r : List Nat) : Prop :=
  let E := starOf (decoded r) v
  E.val.map (typ (colOf (line a) (line b) v)) = mkM (signature a b v.val r) ∧
  decoded r = coreOf (line a) (line b) v E

private theorem matched {Q : Family} {A B : Line} {p v : Fin 13} {a b : Nat} {r : List Nat}
    (lin : Linear Q) (hA : A ∈ Q) (hB : B ∈ Q) (ha : A.card = 4) (hb : B.card = 4)
    (pa : p ∉ A) (pb : p ∉ B) (va : v ∉ line a) (vb : v ∉ line b)
    (star : StarIso.Star (starOf (decoded r) v)) (root : rootEqualities a b v r)
    (sigEq : signature a b v.val r = counts (colOf A B p) (starOf Q p))
    (classes : ∀ c, (univ.filter (fun x => colOf A B p x = c)).card =
      (univ.filter (fun x => colOf (line a) (line b) v x = c)).card) :
    ∃ σ : Equiv.Perm (Fin 13),
      (coreOf A B p (starOf Q p)).image (fun L => L.map σ.toEmbedding) = decoded r := by
  obtain ⟨types,core⟩ := root
  obtain ⟨σ,hcol,hstar⟩ := conjugate (star_of lin) star classes (by
    rw [types_eq lin hA hB ha hb,types,sigEq])
  exact ⟨σ,(transport σ pa pb va vb hcol hstar).trans core.symm⟩

theorem physical_at {Q : Family} {A B : Line} {p : Fin 13}
    (lin : Linear Q) (hA : A ∈ Q) (hB : B ∈ Q) (ne : A ≠ B)
    (ha : A.card = 4) (hb : B.card = 4) (pa : p ∉ A) (pb : p ∉ B)
    (deg : 4 ≤ tdeg Q p)
    (d0 : ∀ r ∈ roots0, rootEqualities 15 240 8 r)
    (d1 : ∀ r ∈ roots1, rootEqualities 15 120 7 r) :
    ∃ r, (r ∈ roots0 ∨ r ∈ roots1) ∧ ∃ σ : Equiv.Perm (Fin 13),
      (coreOf A B p (starOf Q p)).image (fun L => L.map σ.toEmbedding) = decoded r := by
  have bound := lin A hA B hB ne
  have sizes := class_exact ha hb pa pb bound
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bound with meet | meet
  · obtain ⟨r,hr,hs⟩ := root_disjoint lin hA hB ha hb pa pb meet deg
    refine ⟨r,Or.inl hr,matched lin hA hB ha hb pa pb (by decide) (by decide)
      (MaskStars.stars0 r hr) (d0 r hr) hs ?_⟩
    intro c
    rw [sizes c,classes0 c,meet]
  · obtain ⟨r,hr,hs⟩ := root_intersecting lin hA hB ha hb pa pb meet deg
    refine ⟨r,Or.inr hr,matched lin hA hB ha hb pa pb (by decide) (by decide)
      (MaskStars.stars1 r hr) (d1 r hr) hs ?_⟩
    intro c
    rw [sizes c,classes1 c,meet]
end EFLTwoQuadTypes.Actual
