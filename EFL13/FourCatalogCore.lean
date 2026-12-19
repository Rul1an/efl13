module
public import EFL13.FourColours
public import EFL13.FourGeometry
@[expose] public section

namespace EFL70.Catalog
open EFLFour
def four {α : Type} (a b c d : α) : Fin 4 → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

structure Model where
  A : EFLFour.Line
  B : EFLFour.Line
  C : EFLFour.Line
  D : EFLFour.Line
  c : Fin 13
  d : Fin 13
  deriving DecidableEq

def Model.num (m : Model) := code (signature m.A m.B m.C m.D)
def Model.good (m : Model) := FourTriples m.A m.B m.C m.D ∧
  ValidCentres (four m.A m.B m.C m.D) (four 0 1 m.c m.d)
instance (m : Model) : Decidable m.good := by unfold Model.good; infer_instance

def Realized (k : ℕ) := ∃ m : Model, m.num = k ∧ m.good
theorem realized_of_table (rows : List Model)
    (coverage : rows.map Model.num = (List.range 2048).filter valid)
    (colours : ∀ m ∈ rows, m.good) {k : ℕ} (bound : k < 2048) (ok : valid k = true) :
    Realized k := by
  have member : k ∈ rows.map Model.num := by
    rw [coverage]; exact List.mem_filter.mpr ⟨List.mem_range.mpr bound,ok⟩
  obtain ⟨m,hm,eq⟩ := List.mem_map.mp member
  exact ⟨m,eq,colours m hm⟩
end EFL70.Catalog
