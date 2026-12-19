module
public import EFL13.M33Three.StarGeometry
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset
def tri (Q : Family) := Q.filter (fun L => L.card = 3)
def degree (Q : Family) (x : Fin 13) := ((tri Q).filter (x ∈ ·)).card

/-- Each long anchor meets a triple in at most one point. -/
theorem exterior_size {Q A : Family} (lin : Linear Q) (sub : A ⊆ Q)
    (long : ∀ L ∈ A, 4 ≤ L.card) {T : Line} (ht : T ∈ tri Q) :
    3 - A.card ≤ (T \ A.biUnion id).card := by
  obtain ⟨tq,three⟩ := mem_filter.mp ht
  have one (L) (hl : L ∈ A) : (T ∩ L).card ≤ 1 :=
    lin T tq L (sub hl) (by intro eq; have := long L hl; rw [← eq] at this; omega)
  have incl : T ∩ A.biUnion id ⊆ A.biUnion (fun L => T ∩ L) := by
    intro x hx
    obtain ⟨hT,hA⟩ := mem_inter.mp hx
    obtain ⟨L,hl,hx⟩ := mem_biUnion.mp hA
    exact mem_biUnion.mpr ⟨L,hl,mem_inter.mpr ⟨hT,hx⟩⟩
  have le := (card_le_card incl).trans (card_biUnion_le.trans (sum_le_sum one))
  simp only [sum_const,smul_eq_mul,mul_one] at le
  have split := card_sdiff_add_card_inter T (A.biUnion id)
  omega

theorem incidence (Q : Family) (O : Line) :
    ∑ x ∈ O, degree Q x = ∑ T ∈ tri Q, (O ∩ T).card := by
  unfold degree
  simp only [← filter_mem_eq_inter,card_filter]
  exact sum_comm

/-- A strict incidence inequality forces a point with more than k triples. -/
theorem outside_star {Q A : Family} (lin : Linear Q) (sub : A ⊆ Q)
    (long : ∀ L ∈ A, 4 ≤ L.card) (k : ℕ)
    (pressure : ((A.biUnion id)ᶜ).card * k < (tri Q).card * (3 - A.card)) :
    ∃ x ∉ A.biUnion id, k < degree Q x := by
  let O : Line := (A.biUnion id)ᶜ
  have each (T) (ht : T ∈ tri Q) : 3 - A.card ≤ (O ∩ T).card := by
    have eq : O ∩ T = T \ A.biUnion id := by ext x; simp [O,and_comm]
    rw [eq]
    exact exterior_size lin sub long ht
  by_contra! h
  have high := sum_le_sum each
  have low := sum_le_sum (s := O) (f := degree Q) (g := fun _ => k)
    (fun x hx => h x (mem_compl.mp hx))
  rw [← incidence] at high
  simp only [sum_const,smul_eq_mul] at high low
  exact (not_lt_of_ge (high.trans low)) pressure
theorem pure_hub {Q : Family} (lin : Linear Q) (many : 10 ≤ count Q 3) :
    ∃ x, 3 ≤ degree Q x := by
  have h : ((∅ : Family).biUnion id)ᶜ.card * 2 < (tri Q).card * (3 - (∅ : Family).card) := by
    change 10 ≤ (tri Q).card at many
    simp
    omega
  obtain ⟨x,_,hx⟩ := outside_star (A := ∅) lin (empty_subset _) (by simp) 2 h
  exact ⟨x,hx⟩

theorem degree_le_six {Q : Family} (lin : Linear Q) (p : Fin 13) : degree Q p ≤ 6 := by
  let S := (tri Q).filter (p ∈ ·)
  have size (L) (h : L ∈ S) : (L.erase p).card = 2 := by
    obtain ⟨lt,pl⟩ := mem_filter.mp h
    rw [card_erase_of_mem pl, (mem_filter.mp lt).2]
  have dis (L) (h : L ∈ S) (M) (j : M ∈ S) (ne : L ≠ M) : Disjoint (L.erase p) (M.erase p) :=
    EFL13M33Three.punctured_disjoint lin p (mem_filter.mp (mem_filter.mp h).1).1
      (mem_filter.mp (mem_filter.mp j).1).1 (mem_filter.mp h).2 (mem_filter.mp j).2 ne
  have sub : S.biUnion (fun L => L.erase p) ⊆ (univ : Line).erase p := by
    intro x h
    obtain ⟨L,_,xl⟩ := mem_biUnion.mp h
    exact mem_erase.mpr ⟨(mem_erase.mp xl).1,mem_univ _⟩
  have bound := card_le_card sub
  rw [card_biUnion dis, sum_congr rfl size, sum_const, smul_eq_mul,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin] at bound
  change S.card ≤ 6
  omega

end EFL13M33Three.Outside
