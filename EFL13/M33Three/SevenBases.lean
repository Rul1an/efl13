module
public import EFL13.M33Three.TwoAnchors
public import EFL13.M33Three.Graph23
@[expose] public section

namespace EFL13M33Three.TwoAnchors
open EFL13Geometry EFL13Completion Finset

private theorem length_bounds : otherProfiles.all (fun r =>
    decide (r.2.2.2.2 ≤ 1 ∧ r.2.2.2.1 + r.2.2.2.2 ≤ 2)) = true := by decide +kernel

theorem of_other_profiles (done : ∀ S ∈ bases, CoreSol S) (Q : Family)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (row : (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ otherProfiles) :
    Colorable Q := by
  let T := Q.filter (fun L => 4 ≤ L.card)
  have bounds := of_decide_eq_true (List.all_eq_true.mp length_bounds _ row)
  change count Q 5 ≤ 1 ∧ count Q 4 + count Q 5 ≤ 2 at bounds
  have split : T = (Q.filter fun L => L.card = 4) ∪ (Q.filter fun L => L.card = 5) := by
    ext L
    simp only [T, mem_filter, mem_union]
    constructor
    · rintro ⟨hl,lower⟩
      have upper := cap L hl
      by_cases eq : L.card = 4
      · exact Or.inl ⟨hl,eq⟩
      · exact Or.inr ⟨hl,by omega⟩
    · rintro (⟨hl,eq⟩|⟨hl,eq⟩) <;> exact ⟨hl,by omega⟩
  have dis : Disjoint (Q.filter fun L => L.card = 4) (Q.filter fun L => L.card = 5) := by
    apply disjoint_left.mpr
    intro L h j
    have := (mem_filter.mp h).2
    have := (mem_filter.mp j).2
    omega
  have card : T.card = count Q 4 + count Q 5 := by rw [split,card_union_of_disjoint dis]; rfl
  have small : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
  have facts {L : Line} (h : L ∈ T) : L ∈ Q ∧ (L.card = 4 ∨ L.card = 5) := by
    obtain ⟨hl,lo⟩ := mem_filter.mp h
    have := cap L hl
    exact ⟨hl,by omega⟩
  suffices sol : CoreSol T from sol Q lin sz (filter_subset _ _) (fun _ hl lo => mem_filter.mpr ⟨hl,lo⟩)
  rcases small with h|h|h
  · rw [card_eq_zero.mp h]
    exact done _ (by decide +kernel : (∅ : Family) ∈ bases)
  · obtain ⟨A,eq⟩ := card_eq_one.mp h
    have ha : A ∈ T := eq ▸ mem_singleton_self _
    rw [eq]
    obtain h4|h5 := (facts ha).2
    · exact single (D := four) (h4.trans (by decide)) (done _ (by decide +kernel))
    · exact single (D := five) (h5.trans (by decide)) (done _ (by decide +kernel))
  · obtain ⟨A,B,ne,eq⟩ := card_eq_two.mp h
    have hA : A ∈ T := by rw [eq]; simp
    have hB : B ∈ T := by rw [eq]; simp
    obtain ⟨a,ha⟩ := facts hA
    obtain ⟨b,hb⟩ := facts hB
    have cross := lin A a B b ne
    rw [eq]
    rcases ha with a4|a5 <;> rcases hb with b4|b5
    · exact two_quads a4 b4 cross done
    · rw [pair_comm]
      exact five_quad b5 a4 (by rwa [inter_comm]) done
    · exact five_quad a5 b4 cross done
    · have sub : ({A,B} : Family) ⊆ Q.filter (fun L => L.card = 5) :=
        insert_subset (mem_filter.mpr ⟨a,a5⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨b,b5⟩))
      have two := card_le_card sub
      rw [card_pair ne] at two
      change 2 ≤ count Q 5 at two
      omega

end EFL13M33Three.TwoAnchors

namespace Erdos19
open EFL13M33Three EFL13M33Stars
theorem thirteen_from_seven_bases
    (shared : ∀ T ∈ pending23, CoreSol (decoded T))
    (bases : ∀ S ∈ TwoAnchors.bases, CoreSol S) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_with_23_three_quad_roots shared
  intro Q sz lin _ cap row _ _ _ _ _
  exact TwoAnchors.of_other_profiles bases Q sz lin cap row
end Erdos19
