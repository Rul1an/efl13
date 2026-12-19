module
public import EFL13.M70Interface
public import EFL13.FourModels
public import EFL13.CatalogResult
@[expose] public section

namespace EFL70.Catalog
open EFLFour
open EFL13Geometry (Linear Covers)

/-- Four distinct named triples in a thirteen-point linear family can be coloured
together with all pair lines that are present. -/
theorem four_triples (F : Family) (A : Fin 4 → EFL70.Line) (inj : Function.Injective A)
    (big : ∀ i, A i ∈ F ∧ (A i).card = 3)
    (size : ∀ L ∈ F, 2 ≤ L.card) (linear : Linear F)
    (others : ∀ L ∈ F, 3 ≤ L.card → ∃ i, A i = L) : ∃ c, EFLPairs.Proper F c := by
  have meet (i j : Fin 4) (ne : i ≠ j) : (A i ∩ A j).card ≤ 1 :=
    linear _ (big i).1 _ (big j).1 (fun eq => ne (inj eq))
  have shape : FourTriples (A 0) (A 1) (A 2) (A 3) :=
    ⟨(big 0).2,(big 1).2,(big 2).2,(big 3).2,
     meet 0 1 (by decide),meet 0 2 (by decide),meet 0 3 (by decide),
     meet 1 2 (by decide),meet 1 3 (by decide),meet 2 3 (by decide)⟩
  have h := feasible_signature _ _ _ _ shape
  obtain ⟨m,eq,good⟩ := realized_all (code_lt h) (valid_code h)
  obtain ⟨ms,mc⟩ := good
  have ref := feasible_signature _ _ _ _ ms
  have allCells := signature_eq_of_code_eq h ref eq.symm
  obtain ⟨e,matched⟩ := perm_of_signature (A 0) (A 1) (A 2) (A 3) m.A m.B m.C m.D allCells
  exact four_coloured F A (four m.A m.B m.C m.D) (four 0 1 m.c m.d) e matched mc size linear others

theorem color_70 (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card) (linear : Linear F)
    (cover : Covers F) (m : F.card = 70) : ∃ c, EFLPairs.Proper F c := by
  obtain ⟨A,inj,big,others⟩ := four_at_70 F size linear cover m
  exact four_triples F A inj big size linear others

theorem color_from_69 (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card) (linear : Linear F)
    (cover : Covers F) (large : 69 ≤ F.card) : ∃ c, EFLPairs.Proper F c := by
  by_cases middle : F.card = 70
  · exact color_70 F size linear cover middle
  exact EFLThree.Catalog.top_range F size linear cover (by omega)

end EFL70.Catalog
