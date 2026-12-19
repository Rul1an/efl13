module
public import EFL13.M33Three.LeafFiveJoin
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Five
variable {p x y : P} {B : PairMap} {U : Line}

def tagged (B : PairMap) (L U : Line) (i : C) :=
  ∃ x ∈ L, ∃ y ∈ L, U = {x,y} ∧ B x y = some i
instance (B : PairMap) (L U : Line) (i : C) : Decidable (tagged B L U i) := by
  unfold tagged
  infer_instance

def marked (Q : Family) (L : Line) (B : PairMap) :=
  (pairs Q).filter fun U => ∃ i, tagged B L U i
def leftOver (Q : Family) (L : Line) (B : PairMap) := pairs Q \ marked Q L B

theorem pointTag (symm : ∀ i j, B i j = B j i) (h : tagged B L U i) (m : x ∈ U) :
    x ∈ L ∧ ∃ y ∈ L, U = {x,y} ∧ B x y = some i := by
  obtain ⟨l,hl,r,hr,rfl,e⟩ := h
  rcases mem_insert.mp m with rfl|u
  · exact ⟨hl,r,hr,rfl,e⟩
  have := mem_singleton.mp u
  subst x
  exact ⟨hr,l,hl,pair_comm _ _,(symm _ _).trans e⟩

theorem kept
    (a : x ∈ L) (b : y ∈ L) (m : ({x,y} : Line) ∈ leftOver Q L B) :
    link Q x y ∧ B x y = none := by
  obtain ⟨u,n⟩ := mem_sdiff.mp m
  refine ⟨u,?_⟩
  cases h : B x y with
  | none => rfl
  | some i => exact (n (mem_filter.mpr ⟨u,i,x,a,y,b,rfl,h⟩)).elim

theorem markPaint (ok : Paint (tri Q) c) (s : Internal p L (link Q) (used (tri Q) c) B) :
    ∃ b : Line → C, Valid (tri Q ∪ marked Q L B) b ∧ ∀ T ∈ tri Q, b T = c T := by
  have old : Valid (tri Q) c := by
    intro x U u V v e
    obtain ⟨i,m⟩ := mem_filter.mp u
    obtain ⟨j,n⟩ := mem_filter.mp v
    exact by_contra fun ne => ok U i V j ne ⟨x,mem_inter.mpr ⟨m,n⟩⟩ e
  have dis : Disjoint (tri Q) (marked Q L B) := by
    apply disjoint_left.mpr
    intro U u v
    have := (mem_filter.mp u).2
    have := (mem_filter.mp (mem_filter.mp v).1).2
    omega
  apply attach old dis (tagged B L)
  · exact fun _ u => (mem_filter.mp u).2
  · intro U _ i w x h
    obtain ⟨a,y,_,_,e⟩ := pointTag s.symm w h
    exact s.free x a y i e
  intro U _ V _ i u v x h k
  obtain ⟨_,y,a,rfl,m⟩ := pointTag s.symm u h
  obtain ⟨_,z,b,rfl,n⟩ := pointTag s.symm v k
  rw [s.proper x y a z b (m.trans n.symm) (by simp [m])]
end Five
end EFL13M33Three.Outside.Regular.Leaf
