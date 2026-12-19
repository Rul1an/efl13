module
public import EFL13.FourGeometry
public import EFL13.FourCatalogCore
@[expose] public section

namespace EFL67
open EFLFour Finset
open EFL70.Catalog (four)

/-- Three ordered triples followed by a four-point line. -/
def Mixed (A B C D : Line) : Prop :=
  A.card = 3 ∧ B.card = 3 ∧ C.card = 3 ∧ D.card = 4 ∧
  (A ∩ B).card ≤ 1 ∧ (A ∩ C).card ≤ 1 ∧ (A ∩ D).card ≤ 1 ∧
  (B ∩ C).card ≤ 1 ∧ (B ∩ D).card ≤ 1 ∧ (C ∩ D).card ≤ 1

instance (A B C D : Line) : Decidable (Mixed A B C D) := by
  unfold Mixed
  infer_instance

/-- Move a private point of the four-point line to the exterior cell. -/
private def trim (s : Fin 16 → ℕ) (i : Fin 16) : ℕ :=
  if i = 0 then s i + 1 else if i = 8 then s i - 1 else s i

private theorem code_trim (s : Fin 16 → ℕ) : code (trim s) = code s := rfl

private theorem flatten (s : Fin 16 → ℕ) (T : Finset (Fin 16)) (xs : List (Fin 16))
    (eq : T = xs.toFinset) (nodup : xs.Nodup) : (xs.map s).sum = ∑ i ∈ T, s i := by
  subst T
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨outside,rest⟩ := List.nodup_cons.mp nodup
    simp [Finset.sum_insert, outside, (ih rest).symm]

set_option maxHeartbeats 1000000 in
private theorem mixed_feasible (A B C D : Line) (h : Mixed A B C D) :
    Feasible (trim (signature A B C D)) ∧ 0 < signature A B C D 8 := by
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd⟩ := h
  let s := signature A B C D
  change Feasible (trim s) ∧ 0 < s 8
  have all := (flatten s univ [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] (by decide +kernel) (by decide +kernel)).trans (total A B C D)
  have sizeA := ((flatten s (univ.filter (fun i => hasBit i 0)) [1,3,5,7,9,11,13,15] (by decide +kernel) (by decide +kernel)).trans (card_line A B C D 0)).trans a
  have sizeB := ((flatten s (univ.filter (fun i => hasBit i 1)) [2,3,6,7,10,11,14,15] (by decide +kernel) (by decide +kernel)).trans (card_line A B C D 1)).trans b
  have sizeC := ((flatten s (univ.filter (fun i => hasBit i 2)) [4,5,6,7,12,13,14,15] (by decide +kernel) (by decide +kernel)).trans (card_line A B C D 2)).trans c
  have sizeD := ((flatten s (univ.filter (fun i => hasBit i 3)) [8,9,10,11,12,13,14,15] (by decide +kernel) (by decide +kernel)).trans (card_line A B C D 3)).trans d
  have limAB := ((flatten s (univ.filter (fun i => hasBit i 0 ∧ hasBit i 1)) [3,7,11,15] (by decide +kernel) (by decide +kernel)).trans (card_pair A B C D 0 1)).trans_le ab
  have limAC := ((flatten s (univ.filter (fun i => hasBit i 0 ∧ hasBit i 2)) [5,7,13,15] (by decide +kernel) (by decide +kernel)).trans (card_pair A B C D 0 2)).trans_le ac
  have limAD := ((flatten s (univ.filter (fun i => hasBit i 0 ∧ hasBit i 3)) [9,11,13,15] (by decide +kernel) (by decide +kernel)).trans (card_pair A B C D 0 3)).trans_le ad
  have limBC := ((flatten s (univ.filter (fun i => hasBit i 1 ∧ hasBit i 2)) [6,7,14,15] (by decide +kernel) (by decide +kernel)).trans (card_pair A B C D 1 2)).trans_le bc
  have limBD := ((flatten s (univ.filter (fun i => hasBit i 1 ∧ hasBit i 3)) [10,11,14,15] (by decide +kernel) (by decide +kernel)).trans (card_pair A B C D 1 3)).trans_le bd
  have limCD := ((flatten s (univ.filter (fun i => hasBit i 2 ∧ hasBit i 3)) [12,13,14,15] (by decide +kernel) (by decide +kernel)).trans (card_pair A B C D 2 3)).trans_le cd
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at all sizeA sizeB sizeC sizeD limAB limAC limAD limBC limBD limCD
  have privateD : 0 < s 8 := by omega
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩, privateD⟩
  · simp [trim, Nat.add_assoc]
    omega
  · simpa [trim, Nat.add_assoc] using sizeA
  · simpa [trim, Nat.add_assoc] using sizeB
  · simpa [trim, Nat.add_assoc] using sizeC
  · simp [trim, Nat.add_assoc]
    omega
  · simpa [trim, Nat.add_assoc] using limAB
  · simpa [trim, Nat.add_assoc] using limAC
  · simpa [trim, Nat.add_assoc] using limAD
  · simpa [trim, Nat.add_assoc] using limBC
  · simpa [trim, Nat.add_assoc] using limBD
  · simpa [trim, Nat.add_assoc] using limCD

theorem mixed_code_valid {A B C D : Line} (h : Mixed A B C D) :
    code (signature A B C D) < 2048 ∧ valid (code (signature A B C D)) = true := by
  obtain ⟨feasible,_⟩ := mixed_feasible A B C D h
  simpa only [code_trim] using And.intro (code_lt feasible) (valid_code feasible)

theorem mixed_signature_eq {A B C D A' B' C' D' : Line}
    (h : Mixed A B C D) (h' : Mixed A' B' C' D')
    (eq : code (signature A B C D) = code (signature A' B' C' D')) :
    ∀ i, signature A B C D i = signature A' B' C' D' i := by
  obtain ⟨feasible,privateD⟩ := mixed_feasible A B C D h
  obtain ⟨feasible',privateD'⟩ := mixed_feasible A' B' C' D' h'
  have all := signature_eq_of_code_eq feasible feasible' (by simpa only [code_trim] using eq)
  intro i
  have hi := all i
  by_cases zero : i = 0
  · subst i
    change signature A B C D 0 + 1 = signature A' B' C' D' 0 + 1 at hi
    omega
  by_cases eight : i = 8
  · subst i
    change signature A B C D 8 - 1 = signature A' B' C' D' 8 - 1 at hi
    omega
  simpa only [trim, zero, eight, ite_false] using hi

structure Model where
  A : Line
  B : Line
  C : Line
  D : Line
  c : Fin 13
  d : Fin 13
  deriving DecidableEq

def Model.num (m : Model) := code (signature m.A m.B m.C m.D)
def Model.good (m : Model) := Mixed m.A m.B m.C m.D ∧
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

end EFL67
