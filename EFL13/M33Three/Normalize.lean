module
public import EFL13.Cells
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL13M33Three
open EFLThree Finset

/-- The five triples of physical quads in the pivot catalogue. -/
def rep : Fin 5 → Fin 3 → Line :=
  ![![{1,2,3,4}, {5,6,7,8}, {9,10,11,12}], ![{2,3,4,5}, {6,7,8,12}, {9,10,11,12}], ![{3,4,5,11}, {6,7,8,12}, {9,10,11,12}], ![{4,5,8,11}, {6,7,8,12}, {9,10,11,12}], ![{3,4,5,12}, {6,7,8,12}, {9,10,11,12}]]

private def key (A B C : Line) :=
  ((A ∩ B).card, (A ∩ C).card, (B ∩ C).card, (A ∩ B ∩ C).card)

/-- One ordering for each of the nine possible ordered intersection patterns. -/
private def ordering : Fin 9 → Fin 5 × Fin 3 × Fin 3 × Fin 3 :=
  ![(0, 0, 1, 2), (1, 0, 1, 2), (1, 1, 0, 2), (2, 0, 1, 2), (1, 1, 2, 0), (2, 0, 2, 1), (2, 2, 0, 1), (3, 0, 1, 2), (4, 0, 1, 2)]

private def entry (i : Fin 9) : Fin 3 → Line :=
  let (r, a, b, c) := ordering i
  ![rep r a, rep r b, rep r c]

private theorem table (a b c d : Fin 2) (hab : d ≤ a) (hac : d ≤ b) (hbc : d ≤ c) :
    ∃ i : Fin 9, key (entry i 0) (entry i 1) (entry i 2) = (a.val,b.val,c.val,d.val) := by
  revert a b c d
  decide

private theorem model (i : Fin 9) :
    (entry i 0).card = 4 ∧ (entry i 1).card = 4 ∧ (entry i 2).card = 4 ∧
    {entry i 0, entry i 1, entry i 2} =
      ({rep (ordering i).1 0, rep (ordering i).1 1, rep (ordering i).1 2} : Finset Line) := by
  revert i
  decide

private theorem sameCells (A B C D E F : Line)
    (a : A.card = D.card) (b : B.card = E.card) (c : C.card = F.card)
    (h : key A B C = key D E F) : ∀ i, signature A B C i = signature D E F i := by
  obtain ⟨ta,aa,ba,ca,aba,aca,bca,abca⟩ := valid_signature A B C
  obtain ⟨td,ad,bd,cd,abd,acd,bcd,abcd⟩ := valid_signature D E F
  simp only [key, Prod.mk.injEq] at h
  obtain ⟨_,_,_,_⟩ := h
  intro i
  have allIndices : ∀ j : Fin 8, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by decide
  rcases allIndices i with h|h|h|h|h|h|h|h <;> rw [h] <;> omega

/-- Every linear triple of quads on thirteen points is carried to an archived pivot skeleton. -/
theorem normalize (A B C : Line) (a : A.card = 4) (b : B.card = 4) (c : C.card = 4)
    (ab : (A ∩ B).card ≤ 1) (ac : (A ∩ C).card ≤ 1) (bc : (B ∩ C).card ≤ 1) :
    ∃ (r : Fin 5) (e : Equiv.Perm Point),
      ({A.map e.toEmbedding, B.map e.toEmbedding, C.map e.toEmbedding} : Finset Line) =
      {rep r 0, rep r 1, rep r 2} := by
  have dab : (A ∩ B ∩ C).card ≤ (A ∩ B).card := card_le_card inter_subset_left
  have dac : (A ∩ B ∩ C).card ≤ (A ∩ C).card := card_le_card (by
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩)
  have dbc : (A ∩ B ∩ C).card ≤ (B ∩ C).card := card_le_card (by
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).2, (mem_inter.mp hx).2⟩)
  obtain ⟨i,hi⟩ := table ⟨(A ∩ B).card,by omega⟩ ⟨(A ∩ C).card,by omega⟩
    ⟨(B ∩ C).card,by omega⟩ ⟨(A ∩ B ∩ C).card,by omega⟩ dab dac dbc
  obtain ⟨ha,hb,hc,hm⟩ := model i
  obtain ⟨e,he⟩ := perm_of_signature _ _ _ _ _ _
    (sameCells A B C _ _ _ (a.trans ha.symm) (b.trans hb.symm) (c.trans hc.symm) hi.symm)
  have hmemb (x : Point) := mem_of_kind_eq _ _ _ _ _ _ x (e x) (he x).symm
  have imageEq (L M : Line) (h : ∀ x, x ∈ L ↔ e x ∈ M) : L.map e.toEmbedding = M := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    simpa using h x
  exact ⟨_, e, by rw [imageEq A _ (fun x => (hmemb x).1),
    imageEq B _ (fun x => (hmemb x).2.1), imageEq C _ (fun x => (hmemb x).2.2), hm]⟩

end EFL13M33Three
