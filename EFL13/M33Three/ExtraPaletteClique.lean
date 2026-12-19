module
public import EFL13.M33Three.ExtraPaletteFamily
@[expose] public section
namespace EFL13M33Three.Triangle
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Finset

abbrev FamilySol (r : Nat) (core : List Nat) := ∀ D : Family, D.card=r →
  D ⊆ decoded (potential core) → Linear D →
  ∀ P : Family, Linear P → (∀ L ∈ P, 2≤L.card) → decoded core ⊆ P →
    (∀ L ∈ P, 3≤L.card → L ∈ decoded core ∪ D) → Colorable P

/-- Only indices of physical candidates with pairwise linear intersections need to be checked. -/
theorem solve_cliques {r : Nat} {core : List Nat} (xs : Array Nat) (ps : List Plan)
    (cov : potential core=xs.toList) (ok : ∀ p ∈ ps, valid core xs p=true)
    (table : ∀ I : Finset (Fin xs.size), I.card=r →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → (line xs[i.val]! ∩ line xs[j.val]!).card≤1) →
      ∃ ws : List Nat, meetWords ps.length ws ≠ 0 ∧
        (∀ i ∈ I, pack (fun p => decide (chosen p i<13)) ps ∈ ws) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → (line xs[i.val]! ∩ line xs[j.val]!).Nonempty →
          pack (accepts xs i j) ps ∈ ws)) : FamilySol r core := by
  classical
  intro D card sub ld P lin sz inc long
  have pick (X : D) : ∃ i : Fin xs.size, line xs[i.val]! = X.val := by
    obtain ⟨t,tin,eq⟩ := mem_image.mp (sub X.property)
    have ht := List.mem_toFinset.mp tin
    rw [cov] at ht
    obtain ⟨i,hi,et⟩ := List.getElem_of_mem ht
    have bound : i<xs.size := by simpa using hi
    exact ⟨⟨i,bound⟩,by simpa [getElem!_pos xs i bound] using (congrArg line et).trans eq⟩
  choose idx physical using pick
  have inj : Function.Injective idx := by
    intro X Y eq
    exact Subtype.ext ((physical X).symm.trans (eq ▸ physical Y))
  let I := univ.image idx
  have countI : I.card=r := by simpa [I,card_image_of_injective _ inj] using card
  have linearI : ∀ i ∈ I, ∀ j ∈ I, i≠j → (line xs[i.val]! ∩ line xs[j.val]!).card≤1 := by
    intro i hi j hj ne
    obtain ⟨X,_,rfl⟩ := mem_image.mp hi
    obtain ⟨Y,_,rfl⟩ := mem_image.mp hj
    rw [physical X,physical Y]
    exact ld _ X.property _ Y.property (fun e => ne (congrArg idx (Subtype.ext e)))
  obtain ⟨ws,hit,live,edges⟩ := table I countI linearI
  have mem (X : D) : idx X ∈ I := mem_image_of_mem _ (mem_univ X)
  apply colour_of_words ok idx physical ws hit (fun X => live _ (mem X)) _ lin sz inc long
  intro X Y ne non
  apply edges _ (mem X) _ (mem Y) (fun h => ne (inj h))
  simpa only [physical X,physical Y] using non
end EFL13M33Three.Triangle
