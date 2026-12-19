module
public import EFL13.Rainbow8.Result
public import EFL13.Outer8.AllBoxes
@[expose] public section
namespace EFLRainbow8
open EFLOuter8 EFL13Completion EFLNextDec10
def space68 : Nat × List Nat := (68,edges)
theorem inAtlas : space68 ∈ allSpaces := by decide +kernel
def overloaded (k : Nat → Fin 6) := ∃ e ∈ crossings k,
  4 < max (BKW.degL (crossings k) e.1) (BKW.degR (crossings k) e.2)
theorem key68 (remaining : ∀ k, Restricted 0 (edges.map k) → LL.Space (keyFamily edges k) →
    PendingAfter36 (keyFamily edges k) → overloaded k → Colorable (keyFamily edges k)) :
    CanonicalOK space68 := by
  intro k valid g pend
  by_cases extra : overloaded k
  · exact remaining k valid g pend extra
  · have own := all_owner inAtlas k g
    apply color_key k
    · exact fun m hm n hn => disjoint_digits (all_bound space68 inAtlas) g own hm hn
    · intro e he
      exact Nat.le_of_not_gt (fun h => extra ⟨e,he,h⟩)
end EFLRainbow8
