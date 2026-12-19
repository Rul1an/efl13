module
public import EFL13.M33Three.LeafDuoDegree
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Duo
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {x y z a b e p : P} {J U V : Line}

theorem finishBlock (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (sub : block x y z a b e ⊆ pairs Q) (gap : ¬ link Q x y)
    (diff : distinct x y z a b e)
    (dx : degree Q x = 1) (dy : degree Q y = 1) (dz : degree Q z = 2)
    (da : degree Q a = 2) (db : degree Q b = 2) (de : degree Q e = 2)
    (rest : ∀ p ∉ ({x,y,z,a,b,e} : Line), 3 ≤ degree Q p) (six : Six (tri Q)) : Colorable Q := by
  let R := pairs Q \ block x y z a b e
  have pair : Pairs R := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have limit := limits lin sub diff dx dy dz da db de rest
  have star (p q : P) (edge : ({p,q} : Line) ∈ R) (dp : d R p = 7) (dq : d R q = 7) :
      p = z ∨ q = z := by
    have pq : link Q p q := (mem_sdiff.mp edge).1
    have qp := Five.flip pq
    have m := (limit p).2 dp
    have n := (limit q).2 dq
    have ne : p ≠ q := by rintro rfl; exact loop _ pq
    grind
  obtain ⟨c,ok⟩ := six
  obtain ⟨b',hb,_⟩ := put diff dx dy dz da db de ok
  obtain ⟨f,valid,_⟩ := finish pair (fun p => (limit p).1) star hb
  have subQ : Q ⊆ (tri Q ∪ block x y z a b e) ∪ R := by
    intro U h
    by_cases pa : U.card = 2
    · by_cases insideU : U ∈ block x y z a b e
      · exact mem_union_left _ (mem_union_right _ insideU)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨h,pa⟩,insideU⟩)
    have := sz U h
    have := cap U h
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,by omega⟩))
  refine ⟨fun U => f U.val,?_⟩
  rintro X Y ne ⟨p,hp,hq⟩ h
  exact ne (Subtype.ext (valid p (mem_filter.mpr ⟨subQ X.property,hp⟩)
    (mem_filter.mpr ⟨subQ Y.property,hq⟩) h))

end Duo
end EFL13M33Three.Outside.Regular.Leaf
