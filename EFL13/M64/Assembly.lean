module
public import EFL13.M64.SevenTargets
public import EFL13.M64.SixParent
@[expose] public section

namespace EFL64Geometry
/-- Each numbered target must have an actual literal colour table in the stated point order. -/
def TargetTables : Prop :=
  ∀ i : Fin 1419, ∃ (S : Anchors) (rows : List (Line × Point)),
    kinds S = targets i ∧ EFLLiteral.Valid S rows

theorem transported_of_tables (geometry : ∀ i, ParentCoverage i) (color : TargetTables) :
    EFL64Parents.TransportedSevenCoverage := by
  intro i T ts compat
  obtain ⟨l,surj,h⟩ := geometry i T ts compat
  obtain ⟨S,rows,labels,valid⟩ := color l.1
  let p : Anchor → Anchor := fun j => l.2[j]
  have same : observed (append (EFL66.models i) T) = observed (S ∘ p) := by
    rw [h,linkCode,← labels]
    exact sortedRemap_eq S p
  obtain ⟨e,matched⟩ := point_perm same
  exact ⟨S ∘ p,e,rows,EFLLiteral.reorder S rows p surj valid,fun j x => matched x j⟩

end EFL64Geometry
