module
public import EFL13.M33Three.LeafSpread
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve FlatCut
variable {Q S : Family} {T A B : Line} {x y a b p q u v w z : Fin 13}
theorem orient {α : Type} {s : Fin 13 → α} (p u v : Fin 13) :
    ∃ r t, ((r = u ∧ t = v) ∨ (r = v ∧ t = u)) ∧ (s p = s r → s r = s t) := by
  by_cases a : s p = s u
  · exact ⟨v,u,.inr ⟨rfl,rfl⟩,fun h => h.symm.trans a⟩
  exact ⟨u,v,.inl ⟨rfl,rfl⟩,fun h => (a h).elim⟩

theorem no_change {c : Line → Fin 6} {i : Fin 6} (p : Fin 13)
    (pq : p ≠ q) (pv : p ≠ v) :
    (atPt (insert {q,v} S) p).image (changeAt c {q,v} i) = (atPt S p).image c := by
  rw [finite_elsewhere pq pv]
  apply image_congr
  intro L hl
  have ne : L ≠ ({q,v} : Line) := by
    intro eq
    have := (mem_filter.mp hl).2
    rw [eq] at this
    simp [pq,pv] at this
  simp [changeAt,ne]

theorem attach {c : Line → Fin 6} (ok : Paint S c)
    (dc : (atPt S x).card ≤ 1) (dp : (atPt S p).card ≤ 3) (dq : (atPt S q).card ≤ 2)
    (du : (atPt S u).card ≤ 3) (dv : (atPt S v).card ≤ 3)
    (xq : x ≠ q) (xv : x ≠ v) (pq : p ≠ q) (pv : p ≠ v) (uq : u ≠ q) (uv : u ≠ v)
    (pick : (atPt S p).image c = (atPt S u).image c → (atPt S u).image c = (atPt S v).image c) :
    Six (insert {x,u} (insert {x,q} (insert {x,p} (insert {q,v} S)))) := by
  obtain ⟨i,_,miss⟩ := exists_mem_notMem_of_card_lt_card
    (show ((atPt S q ∪ atPt S v).image c).card < (univ : Palette).card by
      rw [card_univ,Fintype.card_fin]
      exact (card_image_le.trans (card_union_le _ _)).trans_lt (by omega))
  apply paint_star (paint_add ok (free_pair miss)) _ _ (plus S q {q,v} 2 dq) _
  · rw [no_change p pq pv,no_change u uq uv]
    intro eq same
    have hit : i ∈ (atPt (insert {q,v} S) q).image (changeAt c {q,v} i) :=
      mem_image.mpr ⟨{q,v},mem_filter.mpr ⟨mem_insert_self _ _,by simp⟩,by simp [changeAt]⟩
    rw [same,pick eq] at hit
    rw [image_union] at miss
    exact miss (mem_union_right _ hit)
  all_goals first | rwa [finite_elsewhere xq xv] | rwa [finite_elsewhere pq pv] | rwa [finite_elsewhere uq uv]
end EFL13M33Three.Outside.Regular.Leaf
