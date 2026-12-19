module
public import EFL13.M33Three.LeafSharpRelay
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}

theorem relay (lin : Linear Q) (cov : Covers Q)
    (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (one : degree Q p = 1) (low : ∀ x, x ≠ p → 2 ≤ degree Q x)
    (num : 4 ≤ (high Q).card) (out : p ∉ L)
    (s : Plate Q L) (edges : spokes p L ⊆ pairs Q)
    (ok : Valid (tri Q ∪ spokes p L) c) : Colorable Q := by
  let R := pairs Q \ spokes p L
  let H := tri Q ∪ spokes p L
  have pair : Pairs R := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have dis : Disjoint H R := by
    apply disjoint_left.mpr
    intro T ht hr
    have old := (mem_union.mp ht).resolve_right (mem_sdiff.mp hr).2
    have := (mem_filter.mp old).2
    have := pair T hr
    omega
  have tr := transfer lin one out s edges
  obtain ⟨b,hb,_⟩ := walk pair dis (tr.room lin low) (tr.framed lin cov cap low s)
    (tr.many one s num) c ok
  have sub : Q ⊆ H ∪ R := by
    intro T ht
    by_cases has : T ∈ spokes p L
    · exact mem_union_left _ (mem_union_right _ has)
    have := sz T ht
    have := cap T ht
    by_cases three : T.card = 3
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht,three⟩))
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,by omega⟩,has⟩)
  refine ⟨fun T => b T.val,?_⟩
  rintro A B ne ⟨x,hx,hy⟩ e
  exact ne (Subtype.ext (hb x (mem_filter.mpr ⟨sub A.property,hx⟩)
    (mem_filter.mpr ⟨sub B.property,hy⟩) e))

theorem fromSix (lin : Linear Q) (cov : Covers Q)
    (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (one : degree Q p = 1) (low : ∀ x, x ≠ p → 2 ≤ degree Q x)
    (num : 4 ≤ (high Q).card) (u : U ∈ tri Q) (pu : p ∈ U) (s : Supply Q Uᶜ)
    (hi : count Q 3 ≤ 12) (six : Six (tri Q)) : Colorable Q := by
  obtain ⟨b,ok,bound⟩ := balance hi six
  obtain ⟨B,hB,g,wide⟩ := s.pick one bound
  have edges := stockEdges lin cov cap one u pu hB
  obtain ⟨f,valid⟩ := paintSpokes g one wide ok edges
  exact relay lin cov sz cap one low num (fun h => mem_compl.mp (hB h) pu) g edges valid

theorem singleCovered (lin : Linear Q) (cov : Covers Q)
    (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (t : count Q 3 = 11) (top : ∀ x, degree Q x ≤ 4) (sep : apart Q)
    (one : degree Q p = 1) (low : ∀ x, x ≠ p → 2 ≤ degree Q x) : Colorable Q := by
  by_contra no
  have six := limit lin sz cap no t top sep p one low
  obtain ⟨U,hU⟩ := card_pos.mp (show 0 < (atPt (tri Q) p).card by change 0 < degree Q p; omega)
  obtain ⟨u,pu⟩ := mem_filter.mp hU
  have := mass8 one low top t
  have := twoMax sep t
  exact no (fromSix lin cov sz cap one low (by omega) u pu (stock one low top sep t u pu)
    (by omega) six)

end Sharp
end EFL13M33Three.Outside.Regular.Leaf
