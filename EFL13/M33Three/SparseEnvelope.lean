module
public import EFL13.M33Three.DisjointFill
public import EFL13.M33Three.AnyTripleResidual
@[expose] public section
namespace EFL13M33Three.Padding
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Finset

/-- D is a list of allowed additional triples. A checker that requires
D ⊆ P cannot be used here. -/
def Envelope (core : List Nat) (k : ℕ) :=
  ∀ D : Family, D.card = k → D ⊆ decoded (potential core) → Linear D →
    ∀ P : Family, Linear P → (∀ L ∈ P, 2≤L.card) → decoded core ⊆ P →
    (∀ L ∈ P, 3≤L.card → L ∈ decoded core ∪ D) → Colorable P

theorem two {core} (book : TwoSol core) : Envelope core 2 := by
  intro D num sub _ P lin sz fixed all
  obtain ⟨X,Y,_,eq⟩ := card_eq_two.mp num
  rw [eq] at sub all
  obtain ⟨u,hu,eu⟩ := mem_image.mp (sub (mem_insert_self _ _))
  obtain ⟨v,hv,ev⟩ := mem_image.mp (sub (mem_insert_of_mem (mem_singleton_self _)))
  exact book u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) lin sz fixed
    (by rw [eu,ev]; exact all)

def reserve : Family := decoded [44,336,2688]
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem apart : ∀ X ∈ reserve, ∀ Y ∈ reserve, X ≠ Y → Disjoint X Y := by decide +kernel
theorem large : ∀ X ∈ reserve, 2 ≤ X.card := by decide +kernel
theorem num : reserve.card = 3 := by decide +kernel

theorem reduce {core : List Nat} {n k : ℕ} (book : Envelope core k)
    (fits : reserve ⊆ decoded (potential core)) (small : k ≤ 3) (le : n ≤ k) :
    Envelope core n := by
  intro D count sub lin P lp sz fixed all
  obtain ⟨E,de,eu,card,ok⟩ := pad apart large (small.trans num.ge) fits
    (potentialSize core) sub lin (count.le.trans le)
  apply book E card eu ok P lp sz fixed
  intro L l big
  exact union_subset_union (Subset.refl _) de (all L l big)
end EFL13M33Three.Padding
