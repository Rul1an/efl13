module
public import EFL13.M33Three.QuadNineMatchingGeometry
public import EFL13.M33Three.NineMatchPairings
@[expose] public section

namespace EFL13M33Three.NineMatch
open EFL13Geometry Outside Finset

/-- Each matching endpoint specifies its unique physical line and its opposite endpoint. -/
theorem physical_mates (F : Family) (O : Line) (two : ∀ T ∈ F, (O ∩ T).card = 2)
    (one : ∀ p ∈ O, hits F p = 1) :
    ∃ mate : ↥O → ↥O, (∀ p, mate (mate p) = p) ∧ (∀ p, mate p ≠ p) ∧
      ∀ p, ∃ T ∈ F, O ∩ T = {p.val,(mate p).val} := by
  classical
  have lineAt (p : ↥O) : ∃ T, F.filter (p.val ∈ ·) = {T} :=
    card_eq_one.mp (one p p.property)
  choose lineAtPoint atPoint using lineAt
  have mem (p : ↥O) : lineAtPoint p ∈ F ∧ p.val ∈ lineAtPoint p := by
    have h : lineAtPoint p ∈ F.filter (p.val ∈ ·) := (atPoint p) ▸ mem_singleton_self _
    exact mem_filter.mp h
  have unique (p : ↥O) {T} (h : T ∈ F) (hp : p.val ∈ T) : T = lineAtPoint p := by
    have e : T ∈ F.filter (p.val ∈ ·) := mem_filter.mpr ⟨h,hp⟩
    rw [atPoint] at e
    exact mem_singleton.mp e
  have other (p : ↥O) : ∃ q : ↥O, q ≠ p ∧ O ∩ lineAtPoint p = {p.val,q.val} := by
    let E := O ∩ lineAtPoint p
    have hp : p.val ∈ E := mem_inter.mpr ⟨p.property,(mem p).2⟩
    have sz : E.card = 2 := two _ (mem p).1
    obtain ⟨x,eq⟩ := card_eq_one.mp (show (E.erase p.val).card = 1 by rw [card_erase_of_mem hp,sz])
    have hx : x ∈ E.erase p.val := eq ▸ mem_singleton_self _
    let q : ↥O := ⟨x,(mem_inter.mp (mem_of_mem_erase hx)).1⟩
    refine ⟨q,fun h => (mem_erase.mp hx).1 (congrArg Subtype.val h),?_⟩
    change E = insert p.val {x}
    rw [← eq,insert_erase hp]
  choose mate facts using other
  refine ⟨mate,?_,fun p => (facts p).1,fun p => ⟨_,(mem p).1,(facts p).2⟩⟩
  intro p
  let q := mate p
  have inEdge : q.val ∈ O ∩ lineAtPoint p := (facts p).2 ▸ (by simp [q])
  have same := unique q (mem p).1 (mem_inter.mp inEdge).2
  have target : p.val ∈ O ∩ lineAtPoint q := same ▸ mem_inter.mpr ⟨p.property,(mem p).2⟩
  rw [(facts q).2] at target
  rcases mem_insert.mp target with eq | eq
  · exact False.elim ((facts p).1 (Subtype.ext eq.symm))
  · exact Subtype.ext (mem_singleton.mp eq).symm

end EFL13M33Three.NineMatch
