module
public import EFL13.M33Three.LeafDuoEnd
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace One
open EFLF3 EFL13M33Three.Outside.ShortPure Five Duo Sharp
variable {x y z a b e p u v w : P} {J U V : Line}

/-- Distinct degree-three neighbours can be chosen one by one. -/
theorem helper (lin : Linear Q) (cov : Covers Q) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (many : 6 ≤ (high Q).card) (pos : 0 < degree Q p)
    (low : degree Q p ≤ 2) (J : Line) (budget : 2 * degree Q p + J.card < 6) :
    ∃ i : P, degree Q i = 3 ∧ link Q p i ∧ i ∉ J := by
  obtain ⟨T,ht⟩ := card_pos.mp (show 0 < (atPt (tri Q) p).card from pos)
  have m : p ∈ support Q p := mem_biUnion.mpr ⟨T,ht,(mem_filter.mp ht).2⟩
  let S := (support Q p).erase p
  have n : S.card = 2 * degree Q p := by
    unfold S
    rw [card_erase_of_mem m,support_size lin p pos]
    omega
  have lt : (S ∪ J).card < (high Q).card := by
    have := card_union_le S J
    omega
  obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card lt
  have di := (mem_filter.mp hi).2
  have ne : p ≠ i := by rintro rfl; omega
  refine ⟨i,di,?_,fun t => out (mem_union_right _ t)⟩
  by_contra no
  obtain ⟨U,hu,r⟩ := Five.missing lin cov cap ne no
  exact out (mem_union_left _ (mem_erase.mpr ⟨ne.symm,mem_biUnion.mpr ⟨U,hu,r⟩⟩))

theorem leafFour (lin : Linear Q) (sub : H ⊆ pairs Q) (one : degree Q p = 1)
    (uv : u ≠ v) (uw : u ≠ w) (ux : u ≠ x) (vw : v ≠ w) (vx : v ≠ x) (wx : w ≠ x)
    (m : ({p,u} : Line) ∈ H) (n : ({p,v} : Line) ∈ H)
    (o : ({p,w} : Line) ∈ H) (l : ({p,x} : Line) ∈ H) :
    d (pairs Q \ H) p ≤ 6 := by
  have t := decrease lin sub p (by omega)
  have h := Duo.lower (H:=H) p {u,v,w,x} (by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    grind only)
  rw [show ({u,v,w,x} : Line).card = 4 by simp [uv,uw,ux,vw,vx,wx]] at h
  omega

end One
end EFL13M33Three.Outside.Regular.Leaf
