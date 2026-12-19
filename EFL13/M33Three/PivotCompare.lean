module
public import EFL13.M33Three.FourGuardInk
@[expose] public section
namespace EFL13M33Three.RealPivot
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette FourSpare Finset

def zone (T : Line) : Line := {0,1} ∪ (({3,4} : Line) \ T)

private theorem awayHeads : ∀ t ∈ TenTwo.lowMasks, (0 : Fin 13) ∉ line t ∧ 1 ∉ line t :=
  by decide +kernel

/-- Two of three traces on a two-point set are comparable. First find two
that agree at 3 and then choose their order using membership at 4. -/
theorem select {D : Family} {core : List Nat} (lo : 1 ≤ D.card) (hi : D.card ≤ 3)
    (sub : D ⊆ decoded (potential core)) :
    ∃ T ∈ D, ∃ A : Line, Disjoint (zone T) A ∧ ((D.erase T).erase A).card ≤ 1 := by
  by_cases three : D.card = 3
  · have step (T A : Line) (ht : T ∈ D) (ha : A ∈ D) (ne : T ≠ A)
        (eq : (3 : Fin 13) ∈ T ↔ 3 ∈ A) (ord : (4 : Fin 13) ∈ A → 4 ∈ T) :
        Disjoint (zone T) A ∧ ((D.erase T).erase A).card ≤ 1 := by
      obtain ⟨k,hk,h⟩ := mem_image.mp (sub ha)
      have avoid := awayHeads k (List.mem_filter.mp (List.mem_toFinset.mp hk)).1
      rw [h] at avoid
      constructor
      · apply disjoint_left.mpr
        intro x hx ax
        simp only [zone,mem_union,mem_insert,mem_singleton,mem_sdiff] at hx
        rcases hx with (rfl|rfl)|⟨rfl|rfl,out⟩
        · exact avoid.1 ax
        · exact avoid.2 ax
        · exact out (eq.mpr ax)
        · exact out (ord ax)
      · rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,ha⟩ : A ∈ D.erase T),
          card_erase_of_mem ht,three]
    obtain ⟨X,Y,Z,xy,xz,yz,shape⟩ := card_eq_three.mp three
    have pair : ∃ T ∈ D, ∃ A ∈ D, T ≠ A ∧ ((3 : Fin 13) ∈ T ↔ 3 ∈ A) := by
      have xx : X ∈ D := by simp [shape]
      have yy : Y ∈ D := by simp [shape]
      have zz : Z ∈ D := by simp [shape]
      by_cases a : (3 : Fin 13) ∈ X ↔ 3 ∈ Y
      · exact ⟨X,xx,Y,yy,xy,a⟩
      by_cases b : (3 : Fin 13) ∈ X ↔ 3 ∈ Z
      · exact ⟨X,xx,Z,zz,xz,b⟩
      exact ⟨Y,yy,Z,zz,yz,by tauto⟩
    obtain ⟨T,ht,A,ha,ne,eq⟩ := pair
    by_cases h : (4 : Fin 13) ∈ A → 4 ∈ T
    · exact ⟨T,ht,A,step T A ht ha ne eq h⟩
    exact ⟨A,ha,T,step A T ha ht ne.symm eq.symm (by tauto)⟩
  obtain ⟨T,ht⟩ := card_pos.mp lo
  refine ⟨T,ht,∅,by simp,?_⟩
  apply (card_le_card (erase_subset _ _)).trans
  rw [card_erase_of_mem ht]
  omega
end EFL13M33Three.RealPivot
