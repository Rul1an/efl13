module
public import Mathlib.Tactic.FinCases
public import EFL13.CatalogGeometry
public import EFL13.ThreeDeficit
public import EFL13.Table0
public import EFL13.Table1
public import EFL13.Table2
public import EFL13.Table3
public import EFL13.Table4
public import EFL13.Table5
public import EFL13.Table6
public import EFL13.Table7
public import EFL13.Table8
@[expose] public section

namespace EFLThree.Catalog
open EFLPairs.Exact13

theorem all_realized : ∀ k ∈ allWanted, Realized k := by
  simp only [allWanted, List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨table0,table1⟩,table2⟩,table3⟩,table4⟩,table5⟩,table6⟩,table7⟩,table8⟩

private theorem sig_eq {A B C S T U : Line} (h : key A B C = key S T U) :
    ∀ i, signature A B C i = signature S T U i := by
  intro i
  fin_cases i
  · exact congrArg Key.k0 h
  · exact congrArg Key.k1 h
  · exact congrArg Key.k2 h
  · exact congrArg Key.k3 h
  · exact congrArg Key.k4 h
  · exact congrArg Key.k5 h
  · exact congrArg Key.k6 h
  · exact congrArg Key.k7 h

theorem three_anchor_input : ThreeAnchorInput := by
  intro F A B C size linear hA hB hC ab ac bc bigA bigB bigC others
  have found := geometry_mem A B C bigA bigB bigC
    (linear A hA B hB ab) (linear A hA C hC ac) (linear B hB C hC bc)
  obtain ⟨m, shape, good⟩ := all_realized _ found
  obtain ⟨e,matched⟩ := perm_of_signature A B C m.A m.B m.C (sig_eq shape.symm)
  exact three_coloured F A B C m.A m.B m.C 0 1 m.third e matched good size linear others

theorem color_at_most_three (F : EFLPairs.Family 13) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : EFL13Geometry.Linear F) (few : (longLines F).card ≤ 3) :
    ∃ c, EFLPairs.Proper F c := at_most_three three_anchor_input F size linear few

theorem top_range (F : EFLPairs.Family 13) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : EFL13Geometry.Linear F) (cover : EFL13Geometry.Covers F)
    (count : F.card = 69 ∨ 71 ≤ F.card) : ∃ c, EFLPairs.Proper F c :=
  colour_three_band three_anchor_input F size linear cover count

end EFLThree.Catalog
