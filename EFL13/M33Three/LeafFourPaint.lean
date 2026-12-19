module
public import EFL13.M33Three.LeafFourLabels
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}

variable {a b u v : P}

theorem internalFour (g : TwoTwo Q a b u v) (ok : Paint (tri Q) c) :
    ∃ B : Line → C, Valid (tri Q ∪ inside Q (four a b u v)) B ∧ ∀ T ∈ tri Q, B T = c T := by
  let M := inside Q (four a b u v)
  have bound (p) : (used (tri Q) c p).card ≤ degree Q p := card_image_le
  obtain ⟨r,s,i,j,k,l,ab,uv,au,av,bv,bu,diff⟩ := fourPalette _ _ _ _
    ((bound a).trans g.da.le) ((bound b).trans g.db.le)
    ((bound u).trans g.du.le) ((bound v).trans g.dv.le)
  have wit (T) (h : T ∈ M) := layoutExists r s i j k l T h
  choose t ht using wit
  let B := fun T => if h : T ∈ M then t T h else c T
  have old (T) (m : T ∈ tri Q) : B T = c T := by
    have ne : T ∉ M := by
      intro h
      have := (mem_filter.mp (mem_filter.mp h).1).2
      have := (mem_filter.mp m).2
      omega
    exact dite_eq_right ne
  have layout (T) (m : T ∈ M) : Layout a b u v r s i j k l T (B T) := by
    rw [show B T = t T m from dite_eq_left m]
    exact ht T m
  have free (T) (m : T ∈ M) (p : P) (pt : p ∈ T) : B T ∉ used (tri Q) c p := by
    have z := layout T m
    unfold Layout at z
    simp only [mem_union,not_or] at ab uv au av bv bu
    rcases z with ⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩ <;>
      rw [z] <;> simp only [mem_insert,mem_singleton] at pt <;> grind
  refine ⟨B,?_,old⟩
  intro p X hx Y hy e
  obtain ⟨mx,px⟩ := mem_filter.mp hx
  obtain ⟨my,py⟩ := mem_filter.mp hy
  rcases mem_union.mp mx with x|x <;> rcases mem_union.mp my with y|y
  · rw [old X x,old Y y] at e
    by_contra ne
    exact ok X x Y y ne ⟨p,mem_inter.mpr ⟨px,py⟩⟩ e
  · exact (free Y y p py (mem_image.mpr ⟨X,mem_filter.mpr ⟨x,px⟩,(old X x).symm.trans e⟩)).elim
  · exact (free X x p px (mem_image.mpr ⟨Y,mem_filter.mpr ⟨y,py⟩,(old Y y).symm.trans e.symm⟩)).elim
  exact layoutProper g diff X Y (layout X x) (by rw [e]; exact layout Y y) p px py

end EFL13M33Three.Outside.Regular.Leaf
