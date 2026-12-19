module
public import EFL13.M33Three.LeafSharpBank
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}
variable {X Y : Line} {x z : P}

theorem hinge (A : Family) (six : X.card = 6) (six' : Y.card = 6) (dis : Disjoint X Y)
    (px : p ∉ X) (py : p ∉ Y) (hz : z ∈ Y)
    (hX : ∀ U ∈ H, U ⊆ insert p X) (hY : ∀ U ∈ A, U ⊆ insert p Y)
    (ts : ∀ U ∈ H, U.card = 3) (size : H.card ≤ 7) (many : d H p ≤ 3)
    (sz : ∀ U ∈ A, 2 ≤ U.card) (cap : ∀ U ∈ A, U.card ≤ 3)
    (bound : ∀ i, d A i ≤ 4) (top : ∀ i, degree A i ≤ 3)
    (split : ∀ T ∈ Q, T ∈ H ∪ A ∨ T = {p,z} ∨ ∃ u ∈ X, ∃ v ∈ Y, T = {u,v}) :
    Colorable Q := by
  have meet (U) (u : U ∈ H) (T) (t : T ∈ A) (i) (m : i ∈ U) (n : i ∈ T) : i = p := by
    rcases mem_insert.mp (hX U u m) with a|a
    · exact a
    exact (mem_insert.mp (hY T t n)).resolve_right (disjoint_left.mp dis a)
  have different : Disjoint H A := by
    apply disjoint_left.mpr
    intro U u t
    have small : U ⊆ {p} := fun i m => mem_singleton.mpr (meet U u U t i m m)
    have h := card_le_card small
    rw [ts _ u,card_singleton] at h
    omega
  obtain ⟨b,hb⟩ := seven_colours sz cap bound top
  obtain ⟨c,hc,inj⟩ := bank A p b hb (bound p) size many meet different
  apply reroute six six' dis px py hz c hc _ _ split
  · have sub : atPt (H ∪ A) z ⊆ atPt A z := by
      intro U h
      obtain ⟨q,m⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨(mem_union.mp q).resolve_left ?_,m⟩
      intro u
      have ne : z ≠ p := by rintro rfl; exact py hz
      exact disjoint_left.mp dis ((mem_insert.mp (hX _ u m)).resolve_left ne) hz
    exact lt_of_le_of_lt ((card_le_card sub).trans (bound z)) (by decide)
  intro k
  have inner (x) (hx : x ∈ X) (T) (t : T ∈ atPt (H ∪ A) x) : T ∈ H := by
    obtain ⟨q,m⟩ := mem_filter.mp t
    have ne : x ≠ p := by rintro rfl; exact px hx
    exact (mem_union.mp q).resolve_right (fun a =>
      disjoint_left.mp dis hx ((mem_insert.mp (hY _ a m)).resolve_left ne))
  by_cases has : ∃ T ∈ H, c T = k
  · obtain ⟨T,t,e⟩ := has
    obtain ⟨i,m,n⟩ := exists_mem_notMem_of_card_lt_card
      (show T.card < X.card by rw [ts T t,six]; decide)
    refine ⟨i,m,?_⟩
    intro V v eq
    have h := inj (inner i m V v) t (eq.trans e.symm)
    exact n (h ▸ (mem_filter.mp v).2)
  obtain ⟨i,m⟩ := card_pos.mp (by omega : 0 < X.card)
  exact ⟨i,m,fun T t e => has ⟨T,inner i m T t,e⟩⟩
end Sharp
end EFL13M33Three.Outside.Regular.Leaf
