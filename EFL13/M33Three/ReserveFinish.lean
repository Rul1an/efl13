module
public import EFL13.M33Three.ReserveMatch
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}

theorem merge (first : Six A) (single : One M) (last : Six S)
    (all : ∀ L ∈ Q, L ∈ A ∨ L ∈ M ∨ L ∈ S) : Colorable Q := by
  obtain ⟨f,hf⟩ := first
  obtain ⟨g,hg⟩ := last
  let i := fun T => (⟨(f T).val,by have := (f T).isLt; omega⟩ : Fin 13)
  let j := fun T => (⟨7+(g T).val,by have := (g T).isLt; omega⟩ : Fin 13)
  refine ⟨fun T => if T.val ∈ A then i T.val else if T.val ∈ M then 6 else j T.val,?_⟩
  rintro X Y ne ⟨p,hp,hq⟩ eq
  have diff : X.val ≠ Y.val := fun e => ne (Subtype.ext e)
  have hit : (X.val ∩ Y.val).Nonempty := ⟨p,mem_inter.mpr ⟨hp,hq⟩⟩
  have e := congrArg Fin.val eq
  have x := all _ X.property
  have y := all _ Y.property
  have u := (f X.val).isLt
  have v := (f Y.val).isLt
  have z : (6 : Fin 13).val = 6 := rfl
  dsimp only at e
  split_ifs at e <;> simp -failIfUnchanged only [i,j,z] at e
  all_goals first
    | omega
    | exact hf _ (by assumption) _ (by assumption) diff hit (Fin.ext e)
    | exact single _ (by assumption) _ (by assumption) diff hit
    | exact hg _ (by tauto) _ (by tauto) diff hit (Fin.ext (Nat.add_left_cancel e))

theorem finish (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (ok : Six A) (kept : (tri Q).erase T ⊆ A)
    (room : ∀ p, (atPt (pairs Q \ A) p).card ≤ 6)
    (inside : ∀ p ∈ T, (atPt (pairs Q \ A) p).card ≤ 5) : Colorable Q := by
  obtain ⟨M,tm,one,last⟩ := spare (fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2) room inside
  apply merge ok one last
  intro L hl
  by_cases a : L ∈ A
  · exact .inl a
  by_cases m : L ∈ M
  · exact .inr (.inl m)
  have d : L.card = 2 := by
    have := sz L hl
    have := cap L hl
    by_contra no
    exact a (kept (mem_erase.mpr ⟨fun e => m (e.symm ▸ tm),mem_filter.mpr ⟨hl,by omega⟩⟩))
  exact .inr (.inr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hl,d⟩,a⟩,m⟩))

theorem save (lin : Linear Q) (b : Balanced Q) (p : Fin 13) :
    (atPt (pairs Q \ A) p).card + (atPt (pairs Q ∩ A) p).card ≤ 13 - (2 * degree Q p + 1) := by
  have h := pairs_bound lin p (by have := b.lower p; omega)
  have a : atPt (pairs Q \ A) p = atPt (pairs Q) p \ A := by ext; simp [atPt]; tauto
  have c : atPt (pairs Q ∩ A) p = atPt (pairs Q) p ∩ A := by ext; simp [atPt]; tauto
  rwa [a,c,card_sdiff_add_card_inter]
end EFL13M33Three.Outside.Regular.Reserve
