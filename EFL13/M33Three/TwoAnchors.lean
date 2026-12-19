module
public import EFL13.M33Three.CoreOrbit
public import EFL13.Cells
@[expose] public section

namespace EFL13M33Three.TwoAnchors
open EFL13Geometry EFL13RankSixCatalogue Finset

/-- Two sets of points are determined up to a common permutation by the
three cardinalities of the two sets and their intersection. -/
theorem match_pair (A B D E : Line) (a : A.card = D.card) (b : B.card = E.card)
    (ab : (A ∩ B).card = (D ∩ E).card) :
    ∃ σ : Equiv.Perm (Fin 13), A.map σ.toEmbedding = D ∧ B.map σ.toEmbedding = E := by
  obtain ⟨ta,aa,ba,ca,aba,_,_,_⟩ := EFLThree.valid_signature A B ∅
  obtain ⟨td,ad,bd,cd,abd,_,_,_⟩ := EFLThree.valid_signature D E ∅
  simp only [card_empty] at ca cd
  have sig i : EFLThree.signature A B ∅ i = EFLThree.signature D E ∅ i := by
    have eight : ∀ j : Fin 8, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by decide
    rcases eight i with h|h|h|h|h|h|h|h <;> rw [h] <;> omega
  obtain ⟨σ,hσ⟩ := EFLThree.perm_of_signature _ _ _ _ _ _ sig
  have hm (x : Fin 13) := EFLThree.mem_of_kind_eq _ _ _ _ _ _ x (σ x) (hσ x).symm
  have mapped (L M : Line) (h : ∀ x, x ∈ L ↔ σ x ∈ M) : L.map σ.toEmbedding = M := by
    ext y
    obtain ⟨x,rfl⟩ := σ.surjective y
    simpa using h x
  exact ⟨σ,mapped _ _ fun x => (hm x).1,mapped _ _ fun x => (hm x).2.1⟩

theorem single {A D : Line} (a : A.card = D.card) (done : CoreSol {D}) : CoreSol {A} := by
  obtain ⟨σ,eq,_⟩ := match_pair A ∅ D ∅ a rfl (by simp)
  apply core_orbit σ _ done
  simp [permFamily,eq]

theorem pair {A B D E : Line} (a : A.card = D.card) (b : B.card = E.card)
    (ab : (A ∩ B).card = (D ∩ E).card) (done : CoreSol {D,E}) : CoreSol {A,B} := by
  obtain ⟨σ,eq,eq'⟩ := match_pair A B D E a b ab
  apply core_orbit σ _ done
  simp [permFamily,eq,eq']

def four : Line := {0,1,2,3}
def five : Line := {0,1,2,3,4}
def quadAway : Line := {5,6,7,8}
def quadTouch : Line := {0,6,7,8}

def bases : List Family :=
  [∅,{four},{four,quadAway},{four,quadTouch},{five},{five,quadAway},{five,quadTouch}]

theorem seven : bases.length = 7 ∧ bases.Nodup := by decide +kernel

theorem two_quads {A B : Line} (a : A.card = 4) (b : B.card = 4) (ab : (A ∩ B).card ≤ 1)
    (done : ∀ S ∈ bases, CoreSol S) : CoreSol {A,B} := by
  by_cases zero : (A ∩ B).card = 0
  · apply pair (D := four) (E := quadAway) (a.trans (by decide)) (b.trans (by decide))
      (zero.trans (by decide)) (done _ (by decide +kernel))
  · have one : (A ∩ B).card = 1 := by omega
    exact pair (D := four) (E := quadTouch) (a.trans (by decide)) (b.trans (by decide))
      (one.trans (by decide)) (done _ (by decide +kernel))

theorem five_quad {A B : Line} (a : A.card = 5) (b : B.card = 4) (ab : (A ∩ B).card ≤ 1)
    (done : ∀ S ∈ bases, CoreSol S) : CoreSol {A,B} := by
  by_cases zero : (A ∩ B).card = 0
  · exact pair (D := five) (E := quadAway) (a.trans (by decide)) (b.trans (by decide))
      (zero.trans (by decide)) (done _ (by decide +kernel))
  · have one : (A ∩ B).card = 1 := by omega
    exact pair (D := five) (E := quadTouch) (a.trans (by decide)) (b.trans (by decide))
      (one.trans (by decide)) (done _ (by decide +kernel))

end EFL13M33Three.TwoAnchors
