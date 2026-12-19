module
public import EFL13.M33Three.LeafMatchFree
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace DoubleStar
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {x y z p : P} {U V W T D : Line} {B S : Family} {f : Line → Line}

/-- Two noninteracting stars of four. No assumption on the deficit. -/
theorem six (lin : Linear Q) (t : count Q 3 = 11) (sep : apart Q)
    (xy : x ≠ y) (dx : degree Q x = 4) (dy : degree Q y = 4) :
    Six (tri Q) := by
  let X := atPt (tri Q) x
  let Y := atPt (tri Q) y
  let Z := tri Q \ (X ∪ Y)
  have h : X.card = 4 := dx
  have b : Y.card = 4 := dy
  have dis := apartStars sep xy dx dy
  have sub : X ∪ Y ⊆ tri Q := union_subset (filter_subset _ _) (filter_subset _ _)
  have full : X ∪ Y ∪ Z = tri Q := union_sdiff_of_subset sub
  have side : Disjoint (X ∪ Y) Z := disjoint_left.mpr fun _ m n => (mem_sdiff.mp n).2 m
  have r : Z.card = 3 := by
    change (tri Q).card = 11 at t
    unfold Z
    rw [card_sdiff_of_subset sub,card_union_of_disjoint dis,t,h,b]
  obtain ⟨f,m⟩ := hall h b (fun _ u => many lin dy dis u) (fun _ u => many lin dx dis.symm u)
  have bad (T) (ht : T ∈ X ∪ Y) (all : ∀ V ∈ Z, ¬ Disjoint T V) :
      ∃ I ∈ Z.powersetCard 2, Mark Q T I := by
    rcases mem_union.mp ht with a|a
    · refine mark sep dx a r ?_ all
      exact fun _ v i => (mem_sdiff.mp v).2 (mem_union_left _
        (mem_filter.mpr ⟨(mem_sdiff.mp v).1,i⟩))
    refine mark sep dy a r ?_ all
    exact fun _ v i => (mem_sdiff.mp v).2 (mem_union_right _
      (mem_filter.mpr ⟨(mem_sdiff.mp v).1,i⟩))
  obtain ⟨U,u,D,i,T,j,left,right⟩ := freePair lin h r m dis side full.subset bad
  exact DoubleStar.split m h r full.symm.subset u i j left right

end DoubleStar
end EFL13M33Three.Outside.Regular.Leaf
